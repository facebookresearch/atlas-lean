/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundyValues
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-! # Sharp depth and count bounds for distinguishing impartial game positions -/

@[expose] public section

open MetaMathlibExt MetaMathlibExt.SpragueGrundy Finset

namespace MathlibExt.GameTheory.ContextTests

/-- **Heap size of a ranked impartial game position.**
In a normal-play impartial game with a designated start, finitely many options per position,
and a natural rank decreasing on every move, this is the unique size of a contextually
equivalent Nim heap. The whole universe of positions need not be finite.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.5–1.6, p. 32, use equivalence under all disjunctive contexts. The numerical
representative here is chosen using the library's Sprague–Grundy theorem. -/
noncomputable def heapSize (G : ImpartialGame) : ℕ := (sprague_grundy G).choose

private theorem represents (G : ImpartialGame) : SpragueGrundy.Equiv G (nimHeap (heapSize G)) :=
  (sprague_grundy G).choose_spec

private theorem value_eq {G : ImpartialGame} {m : ℕ} (h : SpragueGrundy.Equiv G (nimHeap m)) :
    heapSize G = m := ((equiv_nimHeap_iff_eq_of_equiv_nimHeap (represents G) m).mp h).symm

/-- **The heap representative of a single Nim heap.**
For each natural pile size $m$, the normal-play game allowing a move to any smaller pile
has representative size $m$, including $m=0$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.5–1.6, p. 32, concern contextual equivalence. This evaluation of the chosen
representative follows from the library's uniqueness result. -/
@[simp] theorem heap_value (m : ℕ) : heapSize (nimHeap m) = m := value_eq fun _ => Iff.rfl

private theorem equiv_iff (G H : ImpartialGame) :
    SpragueGrundy.Equiv G H ↔ heapSize G = heapSize H := by
  constructor
  · intro h; exact value_eq (fun K => (h K).trans (represents H K))
  · intro h K; exact (represents G K).trans (h ▸ (represents H K).symm)

/-- **Outcome observed by an impartial sum test.**
For ranked, finitely branching normal-play impartial games $G,K$ with designated starting
positions, the observation is true if their disjunctive sum is losing for the next player.
In each move one component changes, and an inability to move loses.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.5–1.6, p. 32, use these binary outcomes to compare progressively bounded games.
Here an observation is taken at the sum of the two library game starts. -/
noncomputable def loses (G K : ImpartialGame) : Prop := IsP (gameSum G K) (G.start, K.start)

private theorem obs (G K : ImpartialGame) : loses G K ↔ heapSize G = heapSize K :=
  (impartialGame_equiv_iff_isP_gameSum G K).symm.trans (equiv_iff G K)

/-- **Existence of a legal play of a specified length.**
For a ranked, finitely branching normal-play impartial game $G$, a play of length $k$ means
any sequence of $k$ legal moves from its designated start. The sequence need not be optimal
or end at a terminal position; length zero is always possible.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.5–1.6, p. 32, assume progressive boundedness. The explicit play-length predicate
used to measure the cost of a distinguishing context is defined here. -/
def canPlay (G : ImpartialGame) : ℕ → Prop
  | 0 => True
  | k+1 => ∃ q ∈ G.moves G.start, canPlay {G with start := q} k

private theorem play_rank (G : ImpartialGame) (k : ℕ) (h : canPlay G k) : k ≤ G.rank G.start := by
  induction k generalizing G with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨q, hq, rest⟩ := h
    exact (ih {G with start := q} rest).trans_lt (G.rank_lt _ _ hq)

private theorem play_value (k : ℕ) (G : ImpartialGame) (h : heapSize G = k) : canPlay G k := by
  induction k generalizing G with
  | zero => trivial
  | succ k ih =>
    have equiv : SpragueGrundy.Equiv G (nimHeap (k+1)) := by rw [← h]; exact represents G
    obtain ⟨q, move, val⟩ := (spragueGrundyValue_eq_mex_options G _ equiv).2 k
      (Nat.lt_succ_self _)
    exact ⟨q, move, ih _ (value_eq val)⟩

/-- **The least depth needed to tell two impartial positions apart.**
Let $G,H$ be inequivalent finitely branching normal-play impartial games with decreasing
natural ranks, started at the specified positions. A test adds one other such game $K$ to
each input and compares the two losing/winning outcomes. If all plays of $K$ have length
at most $b$, call $b$ a depth budget for that test. The least distinguishing budget is
$\min(g,h)$ for input nimbers $g,h$; the single heap of precisely that size attains it.
The budget counts moves in the context alone, not moves in the sums or an assigned rank.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.5–1.6, p. 32, compare outcomes in all contexts and relate equivalence to a losing
sum. The sharp minimum over depth-bounded distinguishing contexts is derived here. -/
theorem least_separating_depth (G H : ImpartialGame) (hne : ¬ SpragueGrundy.Equiv G H) :
    let m := min (heapSize G) (heapSize H)
    ¬ (loses G (nimHeap m) ↔ loses H (nimHeap m)) ∧
    IsLeast {b : ℕ | ∃ K : ImpartialGame, (∀ k, canPlay K k → k ≤ b) ∧
      ¬ (loses G K ↔ loses H K)} m := by
  intro m
  have diff := mt (equiv_iff G H).mpr hne
  have hit : ¬ (loses G (nimHeap m) ↔ loses H (nimHeap m)) := by
    rw [obs, obs, heap_value]; dsimp [m]; omega
  refine ⟨hit, ⟨nimHeap m, fun k h => play_rank _ k h, hit⟩, ?_⟩
  rintro b ⟨K, budget, sep⟩
  have low := budget _ (play_value (heapSize K) K rfl)
  rw [obs, obs] at sep; dsimp [m]; omega

/-- **What a finite family of impartial sum tests can identify.**
For a finite set $S$ of possible natural nimbers and a list $T$ of ranked, finitely branching
normal-play impartial contexts, identification means that two input positions with nimbers
in $S$ are contextually equivalent whenever their starting sum outcomes agree on every test
in $T$. Repeated tests and contexts with nimbers outside $S$ are allowed.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 1.5, p. 32, defines equivalence using unrestricted tests. The finite candidate set
and fixed list of tests are introduced here. -/
def identifies (S : Finset ℕ) (T : List ImpartialGame) : Prop :=
  ∀ G H : ImpartialGame, heapSize G ∈ S → heapSize H ∈ S →
    (∀ K ∈ T, loses G K ↔ loses H K) → SpragueGrundy.Equiv G H

/-- **A family of sum tests is complete exactly when it misses at most one candidate.**
Take any finite set $S$ of candidate nimbers, and any list $T$ of ranked, finitely branching
normal-play impartial contexts. Comparing the binary sum observations identifies equivalence
of every pair of positions with nimbers in $S$ exactly when at most one number in $S$ fails
to appear as a context nimber. The criterion also covers empty candidate sets and test lists.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.5–1.6, p. 32, quantify over all contexts. The criterion for a specified finite
family on a prescribed set of nimbers is established here. -/
theorem identifies_iff (S : Finset ℕ) (T : List ImpartialGame) :
    identifies S T ↔ (S \ (T.map heapSize).toFinset).card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · intro complete a ha b hb
    obtain ⟨haS, haT⟩ := mem_sdiff.mp ha
    obtain ⟨hbS, hbT⟩ := mem_sdiff.mp hb
    have agree (K : ImpartialGame) (hk : K ∈ T) : loses (nimHeap a) K ↔ loses (nimHeap b) K := by
      rw [obs, obs, heap_value, heap_value]
      have mem : heapSize K ∈ (T.map heapSize).toFinset :=
        List.mem_toFinset.mpr (List.mem_map_of_mem hk)
      exact iff_of_false (fun h => haT (h ▸ mem)) (fun h => hbT (h ▸ mem))
    have eq := (equiv_iff ..).mp (complete (nimHeap a) (nimHeap b)
      ((heap_value a).symm ▸ haS) ((heap_value b).symm ▸ hbS) agree)
    simpa only [heap_value] using eq
  · intro miss G H hg hh agree
    apply (equiv_iff ..).mpr
    by_contra ne
    have absent (J : ImpartialGame) (distinct : heapSize J ≠ heapSize H)
        (same : ∀ K ∈ T, loses J K ↔ loses H K) : heapSize J ∉ (T.map heapSize).toFinset := by
      intro mem; obtain ⟨K, hk, he⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      exact distinct (he.symm.trans (((obs H K).mp ((same K hk).mp ((obs J K).mpr he.symm))).symm))
    have noG := absent G ne agree
    have noH : heapSize H ∉ (T.map heapSize).toFinset := by
      intro mem; obtain ⟨K, hk, he⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      exact ne (((obs G K).mp ((agree K hk).mpr ((obs H K).mpr he.symm))).trans he)
    exact ne (miss _ (mem_sdiff.mpr ⟨hg,noG⟩) _ (mem_sdiff.mpr ⟨hh,noH⟩))

/-- **Exactly $N$ fixed contexts are needed for nimbers zero through $N$.**
For ranked, finitely branching normal-play impartial positions whose nimbers are bounded by
$N$, the least number of contexts in a fixed identifying list is $N$. The heaps of sizes
$0,\ldots,N-1$ form such a list, with the empty list sufficient at $N=0$. The lower bound
applies to lists of arbitrary impartial games, not just heaps.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.5–1.6, p. 32, concern unlimited contextual comparison. The exact test count
and the matching heap family for bounded nimbers are derived here. -/
theorem optimal_test_count (N : ℕ) :
    identifies (range (N+1)) ((List.range N).map nimHeap) ∧
    IsLeast {k : ℕ | ∃ T : List ImpartialGame, T.length = k ∧ identifies (range (N+1)) T} N := by
  let T := (List.range N).map nimHeap
  have values : (T.map heapSize).toFinset = range N := by
    ext k; simp [T, List.map_map, Function.comp_def, heap_value]
  have ok : identifies (range (N+1)) T := by
    rw [identifies_iff, values, Finset.card_le_one]
    intro a ha b hb; simp only [mem_sdiff, mem_range] at ha hb; omega
  refine ⟨ok, ⟨T, by simp [T], ok⟩, ?_⟩
  rintro k ⟨tests, rfl, good⟩
  have cap := (identifies_iff _ _).mp good
  have size := card_sdiff_add_card_inter (range (N+1)) (tests.map heapSize).toFinset
  have bound := card_le_card (inter_subset_right (s₁ := range (N+1))
    (s₂ := (tests.map heapSize).toFinset))
  have cnt := (tests.map heapSize).toFinset_card_le
  rw [List.length_map] at cnt; rw [card_range] at size; omega

/-- **Transcript of an adaptive sum test.**
Fix a ranked, finitely branching normal-play impartial input $G$. A deterministic policy
chooses an impartial context from the binary responses already received, newest first.
After $k$ tests the transcript contains $k$ bits in that order; a true bit means that the
next player loses the sum of the input and the selected context at their starting positions.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.5–1.6, p. 32, compare impartial positions using outcomes of sums. The adaptive
observation protocol is defined here, not proposed by those exercises. -/
noncomputable def transcript (policy : List Bool → ImpartialGame) (G : ImpartialGame) :
    ℕ → List Bool
  | 0 => []
  | k+1 => by
    classical
    let hist := transcript policy G k
    exact decide (loses G (policy hist)) :: hist

private theorem missed_answers (policy : List Bool → ImpartialGame) (n k : ℕ)
    (miss : ∀ j < k, heapSize (policy (List.replicate j false)) ≠ n) :
    transcript policy (nimHeap n) k = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih fun j hj => miss j (by omega)
    have no : ¬ loses (nimHeap n) (policy (List.replicate k false)) := by
      rw [obs, heap_value]; exact Ne.symm (miss k (by omega))
    simp [transcript, prev, no, List.replicate_succ]

/-- **Adaptive choices cannot beat the worst-case count of impartial sum tests.**
Let $S$ be a finite set of possible nimbers. Suppose a deterministic policy chooses a ranked,
finitely branching normal-play impartial context after each binary response history. If equal
$k$-response transcripts always imply contextual equivalence for inputs with nimbers in $S$,
then $|S|\le k+1$. In particular adapting the contexts cannot improve the fixed-list optimum
of $N$ tests for nimbers from zero through $N$. The bound concerns the worst case, not the
mean number of tests under a prior on inputs.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 1.5–1.6, p. 32, concern equivalence under sums. The bound with history-dependent
context choices is a separate deduction here. -/
theorem adaptive_count_bound (S : Finset ℕ) (k : ℕ) (policy : List Bool → ImpartialGame)
    (good : ∀ G H : ImpartialGame, heapSize G ∈ S → heapSize H ∈ S →
      transcript policy G k = transcript policy H k → SpragueGrundy.Equiv G H) : S.card ≤ k+1 := by
  let pick j := heapSize (policy (List.replicate j false))
  let asked := (range k).image pick
  have emptyHist (n : ℕ) (hn : n ∉ asked) := missed_answers policy n k (by
    intro j hj eq; exact hn (mem_image.mpr ⟨j, mem_range.mpr hj, eq⟩))
  have miss : (S \ asked).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    obtain ⟨haS, haT⟩ := mem_sdiff.mp ha
    obtain ⟨hbS, hbT⟩ := mem_sdiff.mp hb
    have eq := good (nimHeap a) (nimHeap b) (by simpa using haS) (by simpa using hbS)
      ((emptyHist a haT).trans (emptyHist b hbT).symm)
    simpa only [heap_value] using (equiv_iff ..).mp eq
  have sizes := card_sdiff_add_card_inter S asked
  have bound : (S ∩ asked).card ≤ k := (card_le_card inter_subset_right).trans
    ((card_image_le (s := range k) (f := pick)).trans_eq (card_range k))
  omega

end MathlibExt.GameTheory.ContextTests
