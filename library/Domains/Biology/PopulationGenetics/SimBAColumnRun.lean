/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SimBAHillClimbing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Running time of a signed hill climb for one column

A scan visits ordered pattern pairs until it finds a signed edge whose two source stacks
are nonempty. A unit move pops both heads and pushes each into the stack for its new bit.
The output column and the running changes in scaled linkage disequilibrium are updated
in place. Counts and the progress measure used in the proof are never recomputed by a scan.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SimBA

open Finset

variable {n k : ℕ}

namespace ColumnRun

abbrev Pattern (k : ℕ) := Fin k → Fin 2

-- Direct tables, with the pattern and the bit together indexing a stack of row indices.
structure State (n k : ℕ) where
  col : Fin n → Fin 2
  rows : Pattern k × Fin 2 → List (Fin n)
  delta : Fin k → ℤ

-- Process each row once, pushing its index on the appropriate stack.
def load (M : Fin n → Pattern k) (y : Fin n → Fin 2) (xs : List (Fin n)) :
    Pattern k × Fin 2 → List (Fin n) :=
  xs.foldr (fun i t => Function.update t (M i, y i) (i :: t (M i, y i))) (fun _ => [])

def initial (M : Fin n → Pattern k) (y : Fin n → Fin 2) : State n k :=
  ⟨y, load M y (List.finRange n), 0⟩

-- The caller has just read the stack at (a, u) as i :: tail.
def transfer (s : State n k) (a : Pattern k) (u v : Fin 2) (i : Fin n) (tail : List (Fin n)) :
    State n k where
  col := Function.update s.col i v
  rows := Function.update (Function.update s.rows (a, u) tail) (a, v) (i :: s.rows (a, v))
  delta := s.delta

def exchange (s : State n k) (a b : Pattern k) (i j : Fin n) (xs ys : List (Fin n)) :
    State n k :=
  { transfer (transfer s a 0 1 i xs) b 1 0 j ys with
    delta := fun l => s.delta l + cost (a l) (b l) }

-- The ordering of this fixed finite table is immaterial. It is shared by all scans.
noncomputable def pairs (k : ℕ) : List (Pattern k × Pattern k) := univ.toList

def enabled (G : Fin k → ℤ) (s : State n k) (p : Pattern k × Pattern k) : Bool :=
  decide ((signedCostGraph G).Adj p.1 p.2 ∧ s.rows (p.1, 0) ≠ [] ∧ s.rows (p.2, 1) ≠ [])

noncomputable def scan (G : Fin k → ℤ) (s : State n k) : Option (Pattern k × Pattern k) :=
  (pairs k).find? (enabled G s)

-- Word operation charges for direct addressing. Build the pair table and stack headers,
-- clear the counters, and read, copy and bucket the rows. Only the signs of G are needed.
noncomputable def startTicks (n k : ℕ) : ℕ :=
  (pairs k).length * (2 * k + 1) + 2 * 2 ^ k + 2 * k + n * (k + 4)

-- One visit for each failed test and one for the successful test or end sentinel.
-- The prefix length records work done by find? and need not be computed separately.
noncomputable def scanTicks (G : Fin k → ℤ) (s : State n k) : ℕ :=
  ((pairs k).takeWhile fun p => !(enabled G s p)).length * (4 * k + 5) + (4 * k + 5)

-- Two pops, two pushes, two column writes, and k signed counter updates.
def moveTicks (k : ℕ) : ℕ := 6 + 4 * k

-- Each step pays for the search that enabled it. The last rule includes a failed search
-- and copying out n column entries and k counter values.
inductive Steps (G : Fin k → ℤ) : State n k → State n k → ℕ → ℕ → Prop
  | done {s} (h : scan G s = none) : Steps G s s 0 (scanTicks G s + n + k)
  | step {s out a b i j xs ys moves ticks}
      (h : scan G s = some (a, b)) (ha : s.rows (a, 0) = i :: xs)
      (hb : s.rows (b, 1) = j :: ys)
      (tail : Steps G (exchange s a b i j xs ys) out moves ticks) :
      Steps G s out (moves + 1) (scanTicks G s + moveTicks k + ticks)

end ColumnRun

open ColumnRun

-- A run starts with the bucket pass, performs the indicated scans and exchanges,
-- and returns the final column and counters. The work bound is proved separately.
def ColumnRun (M : Fin n → Fin k → Fin 2) (G : Fin k → ℤ) (y₀ y : Fin n → Fin 2)
    (moves ticks : ℕ) (delta : Fin k → ℤ) : Prop :=
  ∃ out t, Steps G (initial M y₀) out moves t ∧ ticks = startTicks n k + t ∧
    y = out.col ∧ delta = out.delta

namespace ColumnRun

-- A row occurs exactly once, under the key given by its pattern and current bit.
private def Valid (M : Fin n → Pattern k) (s : State n k) : Prop :=
  ∀ p i, (s.rows p).count i = if p = (M i, s.col i) then 1 else 0

private theorem initial_valid (M : Fin n → Pattern k) (y : Fin n → Fin 2) :
    Valid M (initial M y) := by
  intro p i
  have h (xs : List (Fin n)) :
      (load M y xs p).count i = if p = (M i, y i) then xs.count i else 0 := by
    induction xs with
    | nil => simp [load]
    | cons j xs ih =>
      change (Function.update (load M y xs) (M j, y j) (j :: load M y xs (M j, y j)) p).count i = _
      by_cases hp : p = (M j, y j)
      · subst p
        by_cases hj : j = i
        · subst j
          simp [ih]
        · simp [ih, hj]
      · rw [Function.update_of_ne hp, ih]
        by_cases hj : j = i
        · subst j
          simp [hp]
        · simp [hj]
  change (load M y (List.finRange n) p).count i = if p = (M i, y i) then 1 else 0
  rw [h, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)]

private theorem Valid.mem_iff {M : Fin n → Pattern k} {s : State n k} (h : Valid M s)
    (p : Pattern k × Fin 2) (i : Fin n) : i ∈ s.rows p ↔ p = (M i, s.col i) := by
  rw [← List.count_pos_iff, h]
  split <;> simp_all

private theorem Valid.transfer {M : Fin n → Pattern k} {s : State n k} (h : Valid M s)
    {a : Pattern k} {u v : Fin 2} (hne : u ≠ v) {i : Fin n} {xs : List (Fin n)}
    (ht : s.rows (a, u) = i :: xs) :
    Valid M (transfer s a u v i xs) := by
  obtain ⟨hai, hui⟩ := Prod.mk.inj ((h.mem_iff (a, u) i).mp (by simp [ht]))
  intro p j
  change
    (Function.update (Function.update s.rows (a, u) xs) (a, v) (i :: s.rows (a, v)) p).count j =
      if p = (M j, Function.update s.col i v j) then 1 else 0
  have hh := h (a, u) j
  rw [ht, List.count_cons] at hh
  by_cases hij : i = j
  · subst j
    simp only [← hai, ← hui, ↓reduceIte, beq_self_eq_true] at hh
    by_cases hp : p = (a, v)
    · subst p
      simp [h (a, v) i, ← hai, ← hui, hne.symm]
    rw [Function.update_of_ne hp, Function.update_self, ← hai, ite_eq_right hp]
    by_cases hq : p = (a, u)
    · subst p
      rw [Function.update_self]
      omega
    rw [Function.update_of_ne hq, h, ← hai, ← hui, ite_eq_right hq]
  rw [Function.update_of_ne (Ne.symm hij)]
  simp only [beq_iff_eq, ite_eq_right hij, add_zero] at hh
  by_cases hp : p = (a, v)
  · subst p
    simp [h (a, v) j, hij]
  rw [Function.update_of_ne hp]
  by_cases hq : p = (a, u)
  · subst p
    rw [Function.update_self, hh]
  rw [Function.update_of_ne hq, h]

private theorem exchange_spec {M : Fin n → Pattern k} {s : State n k} (h : Valid M s)
    {a b : Pattern k} (hne : a ≠ b) {i j : Fin n} {xs ys : List (Fin n)}
    (ha : s.rows (a, 0) = i :: xs) (hb : s.rows (b, 1) = j :: ys) :
    Valid M (exchange s a b i j xs ys) ∧ IsMove M a b 1 s.col (exchange s a b i j xs ys).col := by
  obtain ⟨hai, hi⟩ := Prod.mk.inj ((h.mem_iff (a, 0) i).mp (by simp [ha]))
  obtain ⟨hbj, hj⟩ := Prod.mk.inj ((h.mem_iff (b, 1) j).mp (by simp [hb]))
  have hij : i ≠ j := fun e => hne (hai.trans ((congrArg M e).trans hbj.symm))
  have ht : (transfer s a 0 1 i xs).rows (b, 1) = j :: ys := by
    simp [transfer, Function.update_of_ne, hne.symm, hb]
  refine ⟨(h.transfer (by decide : (0 : Fin 2) ≠ 1) ha).transfer
    (by decide : (1 : Fin 2) ≠ 0) ht, {i}, {j}, by simp, by simp, ?_, ?_, ?_⟩
  · simpa using And.intro hai.symm hi.symm
  · simpa using And.intro hbj.symm hj.symm
  · intro r
    by_cases hri : r = i
    · subst r
      simp [exchange, transfer, hij]
    simp [exchange, transfer, Function.update_apply, hri]

-- Count agreements with nonzero target signs. Unlike the signed sum for a single
-- pattern, this rank is nonnegative and bounded by k.
private def matchesSign (G : Fin k → ℤ) (z : Pattern k) : Finset (Fin k) :=
  univ.filter fun l => (0 < G l ∧ z l = 1) ∨ (G l < 0 ∧ z l = 0)

private theorem matchesSign_ssubset {G : Fin k → ℤ} {a b : Pattern k}
    (h : (signedCostGraph G).Adj a b) :
    matchesSign G b ⊂ matchesSign G a := by
  obtain ⟨hall, i, hi⟩ := h
  have changed (l : Fin k) (hl : b l ≠ a l) :
      l ∈ matchesSign G a ∧ l ∉ matchesSign G b := by
    have he := hall l
    unfold cost at he
    have ha := (a l).isLt
    have hb := (b l).isLt
    simp only [matchesSign, mem_filter, mem_univ, true_and]
    rcases lt_trichotomy (G l) 0 with hneg | hz | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg] at he
      omega
    · simp [hz] at he
      omega
    · rw [Int.sign_eq_one_of_pos hpos] at he
      omega
  constructor
  · intro l hl
    by_cases he : b l = a l
    · simpa [matchesSign, he] using hl
    · exact (changed l he).1
  · have hne : b i ≠ a i := fun e => hi (by simp [cost, e])
    exact fun hs => (changed i hne).2 (hs (changed i hne).1)

private def score (G : Fin k → ℤ) (M : Fin n → Pattern k) (y : Fin n → Fin 2) : ℤ :=
  ∑ z, (oneCount M y z : ℤ) * (matchesSign G z).card

private theorem score_increases {G : Fin k → ℤ} {M : Fin n → Pattern k} {a b : Pattern k}
    {y y' : Fin n → Fin 2} (h : (signedCostGraph G).Adj a b) (mv : IsMove M a b 1 y y') :
    score G M y + 1 ≤ score G M y' := by
  have hw : ((matchesSign G b).card : ℤ) < (matchesSign G a).card := by
    exact_mod_cast card_lt_card (matchesSign_ssubset h)
  simp only [score, mv.oneCount_eq, Nat.cast_one, one_mul, sub_mul, add_mul, sum_sub_distrib,
    sum_add_distrib, ite_mul, zero_mul]
  simp
  omega

private theorem score_le (G : Fin k → ℤ) (M : Fin n → Pattern k) (y : Fin n → Fin 2) :
    score G M y ≤ (n : ℤ) * k := by
  calc
    _ ≤ ∑ z, (oneCount M y z : ℤ) * k := by
      apply sum_le_sum
      intro z _
      have h : (matchesSign G z).card ≤ k := by
        unfold matchesSign
        exact (card_filter_le ..).trans (by simp)
      gcongr
    _ ≤ _ := by
      rw [← sum_mul, ← Nat.cast_sum, sum_oneCount]
      have hu : onesCount y ≤ n := by
        unfold onesCount
        exact (card_filter_le ..).trans (by simp)
      gcongr

private def Blocked (M : Fin n → Pattern k) (G : Fin k → ℤ) (y : Fin n → Fin 2) : Prop :=
  ∀ a b, (signedCostGraph G).Adj a b → zeroCount M y a = 0 ∨ oneCount M y b = 0

private theorem blocked_of_none {M : Fin n → Pattern k} {G : Fin k → ℤ} {s : State n k}
    (h : Valid M s) (hscan : scan G s = none) : Blocked M G s.col := by
  intro a b hab
  by_contra! hn
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn.1)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn.2)
  have hi' : i ∈ s.rows (a, 0) := by
    obtain ⟨_, hia, hi0⟩ := mem_filter.mp hi
    exact (h.mem_iff _ _).mpr (by rw [hia, hi0])
  have hj' : j ∈ s.rows (b, 1) := by
    obtain ⟨_, hjb, hj1⟩ := mem_filter.mp hj
    exact (h.mem_iff _ _).mpr (by rw [hjb, hj1])
  apply List.find?_eq_none.mp hscan (a, b) (by simp [pairs])
  exact decide_eq_true ⟨hab, List.ne_nil_of_mem hi', List.ne_nil_of_mem hj'⟩

-- One full scan including the sentinel and at most one exchange.
private noncomputable def roundTicks (k : ℕ) : ℕ :=
  (pairs k).length * (4 * k + 5) + (4 * k + 5) + moveTicks k

-- The unused score is fuel for the inductive proof, independent of the execution rules.
private theorem finish (G : Fin k → ℤ) (M : Fin n → Pattern k) (fuel : ℕ) (s : State n k)
    (hs : Valid M s) (hf : (n : ℤ) * k ≤ score G M s.col + fuel) :
    ∃ out m t, Steps G s out m t ∧ m ≤ fuel ∧ t ≤ (m + 1) * roundTicks k + n + k ∧
      Blocked M G out.col ∧ onesCount out.col = onesCount s.col ∧
      (0 < n → ∀ l, n * observedLD M out.col l =
        n * observedLD M s.col l + (out.delta l : ℝ) - (s.delta l : ℝ)) := by
  induction fuel using Nat.strong_induction_on generalizing s with
  | ind fuel ih =>
    have hscan : scanTicks G s + moveTicks k ≤ roundTicks k := by
      unfold scanTicks roundTicks
      gcongr
      exact (List.takeWhile_prefix _).length_le
    cases he : scan G s with
    | none =>
      refine ⟨s, 0, _, .done he, Nat.zero_le _, ?_, blocked_of_none hs he, rfl, ?_⟩
      · simp only [zero_add, one_mul]
        omega
      · intro _ l
        rw [add_sub_cancel_right]
    | some p =>
      obtain ⟨a, b⟩ := p
      have hen := List.find?_some he
      obtain ⟨hab, ha, hb⟩ := of_decide_eq_true hen
      obtain ⟨i, xs, hi⟩ := List.exists_cons_of_ne_nil ha
      obtain ⟨j, ys, hj⟩ := List.exists_cons_of_ne_nil hb
      have hne : a ≠ b := by
        intro e
        obtain ⟨l, hl⟩ := hab.2
        exact hl (by simp [cost, e])
      let s' := exchange s a b i j xs ys
      obtain ⟨hv, hm⟩ := exchange_spec hs hne hi hj
      have hjump : score G M s.col + 1 ≤ score G M s'.col := score_increases hab hm
      have hcap := score_le G M s'.col
      obtain ⟨out, m, t, run, hlen, ht, halt, hones, hld⟩ :=
        ih (fuel - 1) (by omega) s' hv (by omega)
      refine ⟨out, m + 1, _, .step he hi hj run, by omega, ?_, halt,
        hones.trans hm.onesCount_eq, ?_⟩
      · rw [Nat.add_mul (m + 1), one_mul]
        omega
      · intro hn l
        have hmove : n * observedLD M s'.col l =
            n * observedLD M s.col l + (cost (a l) (b l) : ℝ) := by
          simpa using hm.mul_observedLD_eq l hn
        have hd : s'.delta l = s.delta l + cost (a l) (b l) := rfl
        rw [hld hn l, hmove, hd, Int.cast_add]
        ring

end ColumnRun

/-- **Linear time for one signed hill climb at fixed width.** Fix the number `k` of
assigned binary columns. There is a constant `C` depending only on `k` such that for
every row count `n`, binary matrix `M`, integer target vector `G` and initial binary column
`y₀`, a run of the unit-move signed hill climb finishes in at most `n * k` moves and
`C * (n + 1)` ticks. At its output `y` each signed edge lacks either an available zero
at its source or an available one at its destination. The allele frequency is unchanged.
For positive `n` the change in `n` times each observed linkage disequilibrium equals the
corresponding accumulated signed cost.

The word model takes target signs as input and charges direct table access, stack operations,
and arithmetic on row indices and signed counters at unit cost. The counters start at zero
and each move adds at most one in absolute value. Initialization, failed pair tests, the
terminal scan, and extraction of the column and counters are included. The pair table may
have `4^k` entries. The stopping criterion is local to the signed graph. -/
public theorem signedHillClimb_linear (k : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (M : Fin n → Fin k → Fin 2) (G : Fin k → ℤ) (y₀ : Fin n → Fin 2),
      ∃ (y : Fin n → Fin 2) (moves ticks : ℕ) (delta : Fin k → ℤ),
        ColumnRun M G y₀ y moves ticks delta ∧ moves ≤ n * k ∧ ticks ≤ C * (n + 1) ∧
        (∀ a b, (signedCostGraph G).Adj a b → zeroCount M y a = 0 ∨ oneCount M y b = 0) ∧
        alleleFreq y = alleleFreq y₀ ∧ (0 < n → ∀ l,
          n * observedLD M y l = n * observedLD M y₀ l + (delta l : ℝ)) := by
  refine ⟨startTicks 0 k + (k + 1) * roundTicks k + 2 * k + 5, ?_⟩
  intro n M G y₀
  have hpos : 0 ≤ score G M (initial M y₀).col := by
    unfold score
    exact sum_nonneg fun _ _ => by positivity
  obtain ⟨out, m, t, run, hm, ht, halt, hones, hld⟩ :=
    finish G M (n * k) (initial M y₀) (initial_valid M y₀) (by rw [Nat.cast_mul]; omega)
  refine ⟨out.col, m, startTicks n k + t, out.delta, ⟨out, t, run, rfl, rfl, rfl⟩,
    hm, ?_, halt, ?_, ?_⟩
  · have hstart : startTicks n k = startTicks 0 k + n * (k + 4) := by simp [startTicks]
    rw [hstart]
    calc
      _ ≤ startTicks 0 k + n * (k + 4) + ((n * k + 1) * roundTicks k + n + k) := by
        apply Nat.add_le_add_left
        apply ht.trans
        gcongr
      _ ≤ _ := by
        nlinarith [Nat.zero_le (n * startTicks 0 k), Nat.zero_le (n * roundTicks k),
          Nat.zero_le (k * roundTicks k), Nat.zero_le (k * n)]
  · rw [alleleFreq, alleleFreq, hones]
    rfl
  · intro hn l
    simpa [initial] using hld hn l

end Domains.Biology.PopulationGenetics.SimBA
