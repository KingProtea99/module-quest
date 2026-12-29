// Quest module tests: loading and its problems, counting, order, follow-up quests, time limits, saving, hashing, the registered system
// in a composition, the tracker's values, the example table.
#include "quest/sim/Quest.h"
#include "quest/sim/QuestSave.h"
#include "quest/sim/QuestSystem.h"
#include "quest/view/QuestView.h"

#include "mealkit/core/Composition.h"
#include "mealkit/core/Hash.h"
#include "mealkit/data/Tables.h"
#include "mealkit/platform/Paths.h"

#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <map>
#include <type_traits>

static int g_failed = 0;
#define CHECK(x)                                                                                                       \
    do {                                                                                                               \
        if (!(x)) {                                                                                                    \
            std::printf("%s(%d): FAIL %s\n", __FILE__, __LINE__, #x);                                                  \
            ++g_failed;                                                                                                \
        }                                                                                                              \
    } while (0)

using namespace quest;
using mealkit::f32;
namespace sys = mealkit::systems;
using QuestTable = mealkit::sim::Table<QuestRow>;

static_assert(std::is_trivially_copyable_v<Log> && !mealkit::reflect::hasStringField<Log>() && !mealkit::reflect::hasStringField<Saved>());

struct FakeStrings {
    std::map<std::string, std::string, std::less<>> lines;
    bool has(std::string_view k) const { return lines.find(k) != lines.end(); }
    const std::string& get(std::string_view k) const { return lines.find(k)->second; }
};

static QuestRow& add(QuestTable& t, const char* id, std::initializer_list<u32> counts) {
    t.ids.push_back(id);
    t.rows.emplace_back();
    u32 o = 0;
    for (const u32 n : counts) t.rows.back().objective[o++].count = n;
    return t.rows.back();
}

static bool has(const Changes& c, What what, u32 q, u32 objective = kNone) {
    for (const Change& x : c)
        if (x.what == what && x.quest == q && x.objective == objective) return true;
    return false;
}

static bool mentions(const std::vector<std::string>& errors, const char* text) {
    for (const std::string& e : errors)
        if (e.find(text) != std::string::npos) return true;
    return false;
}

static void loading() {
    Book book;
    std::vector<std::string> errors;
    QuestTable ok;
    add(ok, "a", {3, 1});
    add(ok, "b", {1}).after = "a";
    CHECK(compile(ok, book, errors) && errors.empty() && book.count == 2);
    CHECK(book.quest[0].objectiveCount == 2 && book.quest[1].after == 0 && book.quest[0].key != book.quest[1].key);

    QuestTable bad;
    add(bad, "unknown", {1}).after = "nowhere";
    add(bad, "empty", {});
    add(bad, "gap", {1, 0, 1});
    add(bad, "extra_only", {2}).objective[0].optional = true;
    add(bad, "loop_a", {1}).after = "loop_b";
    add(bad, "loop_b", {1}).after = "loop_a";
    CHECK(!compile(bad, book, errors) && book.count == 0);
    CHECK(mentions(errors, "unknown: waits for unknown quest 'nowhere'"));
    CHECK(mentions(errors, "empty: needs an objective") && mentions(errors, "extra_only: needs an objective"));
    CHECK(mentions(errors, "gap: objective 3 comes after an unused one"));
    CHECK(mentions(errors, "loop_a: waits for itself") && mentions(errors, "loop_b: waits for itself"));

    QuestTable many;
    for (u32 i = 0; i <= kMaxQuests; ++i) add(many, ("q" + std::to_string(i)).c_str(), {1});
    errors.clear();
    CHECK(!compile(many, book, errors) && errors.size() == 1);
}

static void rules() {
    QuestTable t;
    QuestRow& wood = add(t, "wood", {5, 1});
    wood.autoStart = true;
    wood.objective[1].optional = true;
    QuestRow& beacon = add(t, "beacon", {1, 2});
    beacon.after = "wood";
    beacon.autoStart = beacon.inOrder = true;
    beacon.timeLimit.value = 100;
    add(t, "side", {2});
    Book book;
    std::vector<std::string> errors;
    CHECK(compile(t, book, errors));

    Log log;
    Changes c = reset(log, book, 10);
    CHECK(status(log, 0) == Status::Active && status(log, 1) == Status::Locked && status(log, 2) == Status::Available);
    CHECK(c.count == 3 && has(c, What::Unlocked, 0) && has(c, What::Started, 0) && has(c, What::Unlocked, 2));

    // Counting stops at the objective's count; objectives of quests that aren't active don't count
    CHECK(has(count(log, book, 0, 0, 2, 11), What::Progress, 0, 0) && log.quests[0].progress[0] == 2);
    CHECK(!count(log, book, 0, 0, 0, 11) && !count(log, book, 1, 0, 1, 11) && !count(log, book, 2, 0, 1, 11));
    CHECK(!count(log, book, 0, 2, 1, 11) && !count(log, book, 99, 0, 1, 11) && !count(log, book, 0, 99, 1, 11));
    CHECK(has(setProgress(log, book, 0, 0, 1, 11), What::Progress, 0, 0) && log.quests[0].progress[0] == 1); // dropped one

    // Completing opens and starts the next one in the same call; the optional objective wasn't needed
    c = count(log, book, 0, 0, 0xFFFFFFFFu, 20);
    CHECK(c.count == 4 && c.change[0].what == What::ObjectiveDone && c.change[1].what == What::Completed);
    CHECK(has(c, What::Unlocked, 1) && has(c, What::Started, 1) && status(log, 0) == Status::Completed);
    CHECK(!count(log, book, 0, 1, 1, 20) && !start(log, book, 0, 20)); // done is done

    // In order: the second objective counts only after the first
    CHECK(!count(log, book, 1, 1, 1, 21) && objectiveOpen(log, book, 1, 0) && !objectiveOpen(log, book, 1, 1));
    CHECK(has(count(log, book, 1, 0, 1, 21), What::ObjectiveDone, 1, 0) && count(log, book, 1, 1, 1, 21));

    // The time limit ends it exactly at its tick, once; starting again begins from nothing with the whole time
    CHECK(remaining(log, book, 1, 21) == 99 && !step(log, book, 119));
    c = step(log, book, 120);
    CHECK(c.count == 1 && has(c, What::Failed, 1) && !step(log, book, 121) && remaining(log, book, 1, 121) == 0);
    CHECK(has(start(log, book, 1, 200), What::Started, 1) && log.quests[1].progress[0] == 0 && remaining(log, book, 1, 200) == 100);

    // Giving up, failing by the game
    CHECK(!abandon(log, book, 2) && start(log, book, 2, 200) && count(log, book, 2, 0, 1, 200));
    CHECK(abandon(log, book, 2) && status(log, 2) == Status::Available && log.quests[2].progress[0] == 0);
    CHECK(start(log, book, 2, 201) && has(fail(log, book, 2), What::Failed, 2) && !fail(log, book, 2));

    // Same calls, same hash; a different count, a different hash
    Log a, b;
    reset(a, book, 0);
    reset(b, book, 0);
    count(a, book, 0, 0, 1, 1);
    count(b, book, 0, 0, 1, 1);
    CHECK(mealkit::reflect::hashOf(a) == mealkit::reflect::hashOf(b));
    count(b, book, 0, 0, 1, 1);
    CHECK(mealkit::reflect::hashOf(a) != mealkit::reflect::hashOf(b));
}

// Every quest waits for the first and starts by itself: the most changes one call can report all fit
static void manyChanges() {
    QuestTable t;
    add(t, "first", {1}).autoStart = true;
    for (u32 i = 1; i < kMaxQuests; ++i) {
        QuestRow& row = add(t, ("q" + std::to_string(i)).c_str(), {1});
        row.after = "first";
        row.autoStart = true;
        row.timeLimit.value = 5;
    }
    Book book;
    std::vector<std::string> errors;
    CHECK(compile(t, book, errors));
    Log log;
    reset(log, book, 0);
    const Changes c = count(log, book, 0, 0, 1, 1);
    CHECK(c.count == 2 + (kMaxQuests - 1) * 2 && has(c, What::Started, kMaxQuests - 1));
    CHECK(step(log, book, 6).count == kMaxQuests - 1);
}

static void saving() {
    QuestTable t;
    add(t, "one", {4}).autoStart = true;
    t.rows[0].timeLimit.value = 100;
    add(t, "two", {1}).after = "one";
    add(t, "three", {3});
    Book book;
    std::vector<std::string> errors;
    CHECK(compile(t, book, errors));
    Log log;
    reset(log, book, 0);
    count(log, book, 0, 0, 3, 5);
    const Saved saved = save(log, book, 40);

    // The next version of the game moved the rows, removed "three", added one and lowered a count
    QuestTable next;
    add(next, "new", {1});
    add(next, "two", {1}).after = "one";
    add(next, "one", {4}).timeLimit.value = 100;
    Book moved;
    CHECK(compile(next, moved, errors));
    Log loaded;
    Changes c = load(loaded, moved, saved, 1000);
    CHECK(status(loaded, 2) == Status::Active && loaded.quests[2].progress[0] == 3 && remaining(loaded, moved, 2, 1000) == 60);
    CHECK(status(loaded, 1) == Status::Locked && status(loaded, 0) == Status::Available && c.count == 1 && has(c, What::Unlocked, 0));

    next.rows[2].objective[0].count = 2; // already there: complete, and what waited for it opens
    CHECK(compile(next, moved, errors));
    c = load(loaded, moved, saved, 1000);
    CHECK(status(loaded, 2) == Status::Completed && has(c, What::Completed, 2) && status(loaded, 1) == Status::Available);

    // An empty save is a new log; a broken one doesn't get in
    Log fresh, empty;
    reset(fresh, book, 7);
    load(empty, book, {}, 7);
    CHECK(mealkit::reflect::hashOf(fresh) == mealkit::reflect::hashOf(empty));
    Saved broken = saved;
    broken.quests[0].status = static_cast<Status>(200);
    load(empty, book, broken, 7);
    CHECK(mealkit::reflect::hashOf(fresh) == mealkit::reflect::hashOf(empty));
}

// The system as a game runs it: quests from files, picked by name; one log per object, or one for everyone under kind Match
static void composed() {
    namespace fs = std::filesystem;
    const fs::path dir = fs::temp_directory_path() / "mealkit_quest_tests";
    fs::remove_all(dir);
    fs::create_directories(dir / "assets/quest");
    const auto write = [&](const char* name, const char* text) { std::ofstream(dir / "assets/quest" / name, std::ios::binary) << text; };
    write("camp.quest", "@format quest 1\n\nquest gather\n  title Gather wood\n  autoStart true\n  objective[0].count 2\n  objective[1].count 1\n  objective[1].optional true\n\n"
                        "quest beacon\n  after gather\n  autoStart true\n  timeLimit 1\n  objective[0].count 1\n");
    write("town.quest", "@format quest 1\nquest errand\n  objective[0].count 1\n");
    const std::string before = mealkit::projectRoot();
    mealkit::setProjectRoot(dir.string());

    const char* text = "@format compose 1\nkind Match\n  use quest\nkind Pawn\n  use quest\norder\n  quest\n  flow\n";
    sys::Composition composition;
    std::vector<std::string> errors;
    CHECK(sys::parseComposition(text, "game.compose", composition, errors));
    sys::Runner runner;
    sys::ComponentStore parts;
    CHECK(runner.setup(composition, {"Pawn"}, parts, errors));
    const Files* files = runner.fileData<Files>("quest");
    CHECK(files && files->book.count == 3 && files->table[0].title == "Gather wood" && files->name(1) == "beacon" && files->name(0, 1) == "gather.2");

    mealkit::sim::Table<sys::FlowRow> flow;
    const auto row = [&](const char* when, const char* from, const char* run, const char* with) {
        flow.ids.push_back("r" + std::to_string(flow.ids.size()));
        flow.rows.emplace_back();
        sys::FlowRow& r = flow.rows.back();
        r.when = when, r.from = from, r.run = run, r.with = with;
    };
    row("quest.failed", "beacon", "quest.start", "errand");
    row("quest.objectiveDone", "gather.1", "quest.count", "gather.2");
    CHECK(runner.setFlow(flow, errors));
    for (const std::string& e : errors) std::printf("%s\n", e.c_str());

    struct Id {
        u32 slot, generation;
    };
    const u32 rate = mealkit::reflect::tickRate();
    const auto act = [&](u32 slot, const char* action, f32 amount, u32 tick, const char* with) {
        return runner.act(parts, "Pawn", Id{slot, 1}, "quest", action, amount, tick, with);
    };
    runner.place(parts, "Pawn", 0, 1);
    runner.place(parts, "Pawn", 1, 1);
    const Quests* all = questsOf(parts);
    const Quests* one = questsOf(parts, "Pawn", 0);
    const Quests* two = questsOf(parts, "Pawn", 1);
    CHECK(all && one && two && active(all->log, 0) && active(one->log, 0) && status(one->log, 1) == Status::Locked && status(one->log, 2) == Status::Available);
    runner.clearEvents();
    CHECK(act(0, "count", 1, 2, "gather") && !act(0, "count", 1, 2, "gather.3") && !act(0, "count", 0, 2, "gather") && !act(0, "count", 1, 2, "errand"));
    CHECK(!act(0, "start", 1, 2, "gather.1") && !act(0, "count", 1, 2, "none") && !act(0, "count", 1, 2, nullptr));
    CHECK(act(0, "count", 5, 2, "gather.1") && status(one->log, 0) == Status::Completed && active(one->log, 1) && active(two->log, 0) && active(all->log, 0));
    CHECK(runner.events().size() == 3 && std::strcmp(runner.events()[0].event.name, "gather.1") == 0 && std::strcmp(runner.events()[2].event.name, "beacon") == 0);
    runner.clearEvents();
    runner.step(parts, 2 + rate); // the time runs out, and the row about the beacon starts the errand on the same object
    CHECK(status(one->log, 1) == Status::Failed && active(one->log, 2) && status(two->log, 2) == Status::Available);
    CHECK(act(0, "abandon", 1, 3 + rate, "errand") && status(one->log, 2) == Status::Available);
    CHECK(act(1, "fail", 1, 3 + rate, "gather") && status(two->log, 0) == Status::Failed);
    CHECK(runner.actMatch(parts, "quest", "count", 2, 3 + rate, "gather") && status(all->log, 0) == Status::Completed);

    // What is wrong is named by file and line, and leaves no quests rather than half of them
    write("town.quest", "@format quest 1\nquest errand\n  objective[0].count 1\n  after nowhere\nquest gather\n  objective[0].count 1\nquest a.b\n  objective[0].count 1\n");
    sys::Runner broken;
    sys::ComponentStore none;
    errors.clear();
    CHECK(!broken.setup(composition, {"Pawn"}, none, errors) && errors.size() == 3);

    mealkit::setProjectRoot(before);
    fs::remove_all(dir);
}

static void tracker(const std::string& moduleFolder) {
    // The example table reads without a warning and works
    mealkit::data::TableText read;
    std::string warnings;
    CHECK(mealkit::data::readTableText(moduleFolder + "/assets/tables/quests.table", read, &warnings));
    QuestTable t;
    t.ids = read.ids;
    t.rows.resize(read.ids.size());
    for (size_t i = 0; i < t.rows.size(); ++i) mealkit::reflect::fromText(mealkit::reflect::typeOf<QuestRow>(), &t.rows[i], read.rows[i], &warnings);
    if (!warnings.empty()) std::printf("quests.table: %s\n", warnings.c_str());
    CHECK(warnings.empty() && t.size() == 2);
    Book book;
    std::vector<std::string> errors;
    CHECK(compile(t, book, errors));

    Log log;
    FakeStrings strings;
    strings.lines["Gather firewood"] = "Translated";
    QuestVm vm;
    fill(vm, log, book, t, tracked(log, book), 0, strings);
    CHECK(!vm.open && vm.objectivesCount == 0);
    reset(log, book, 0);
    count(log, book, 0, 0, 2, 0);
    fill(vm, log, book, t, tracked(log, book, 1), 0, strings);
    CHECK(vm.open && vm.title == "Translated" && !vm.timed && vm.objectivesCount == 2);
    CHECK(vm.objectives[0].text == "Pick up logs" && vm.objectives[0].amount == "2 / 5" && vm.objectives[0].counted);
    CHECK(vm.objectives[1].optional && !vm.objectives[1].counted && !vm.objectives[1].done);
    count(log, book, 0, 0, 3, 0);
    fill(vm, log, book, t, tracked(log, book), 0, strings);
    CHECK(vm.timed && vm.time == "1:30" && vm.objectivesCount == 1); // in order: only the first is shown yet
    count(log, book, 1, 0, 1, 0);
    fill(vm, log, book, t, tracked(log, book), 1, strings);
    CHECK(vm.objectivesCount == 2 && vm.objectives[0].done && !vm.objectives[1].done);
    CHECK(clockText(0, 30) == "0:00" && clockText(1, 30) == "0:01" && clockText(65 * 30, 30) == "1:05" && clockText(5, 0) == "0:00");
}

int main() {
    loading();
    rules();
    manyChanges();
    saving();
    composed();
    tracker(QUEST_MODULE_DIR);
    if (g_failed) {
        std::printf("%d check(s) failed\n", g_failed);
        return 1;
    }
    std::printf("quest tests passed\n");
    return 0;
}
