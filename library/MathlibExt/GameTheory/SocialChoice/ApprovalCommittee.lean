/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.MinMax
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Approval-based committee elections and justified representation

An approval-based committee election has a finite set of voters, a finite set `C` of
candidates, an approval ballot `A i ⊆ C` for each voter `i`, and a committee size `k`; a
committee is a set of `k` candidates. This file defines the rules AV, SAV, PAV, MAV and GreedyAV
and the axiom of justified representation (JR), and proves the JR results of Aziz et al. for
GreedyAV, AV, SAV and MAV.

## Main definitions

* `ProvidesJR A k W`: the committee `W` provides justified representation for `(A, k)`
  (Definition 1).
* `IsAVCommittee`, `IsSAVCommittee`, `IsPAVCommittee`, `IsMAVCommittee`: `W` is a winning
  committee of AV, SAV, PAV or MAV before tie-breaking (Section 2.1).
* `IsGreedyAVRun A j W`: some run of GreedyAV reaches `W` after `j` rounds (Section 2.1);
  `greedyAV` is GreedyAV with ties broken toward the least candidate.
* `uncoveredSupport A W c` and `checkJR`: the number `s(c)` and the JR check from the paragraph
  before Theorem 2.

## Main results

* `providesJR_iff_forall_mul_uncoveredSupport_lt` and `checkJR_eq_true_iff`: the criterion
  `k * s(c) < n` for JR (the source's `s(c) < n / k`, for positive `k`) and the correctness
  of the check.
* `IsGreedyAVRun.providesJR`: with at least one voter, GreedyAV satisfies JR (Theorem 1).
* `exists_isAVCommittee_two_providesJR`, `isAVCommittee_avTieProfile_not_providesJR` and
  `isAVCommittee_avProfile_iff_and_not_providesJR`: with at least one voter and `k = 2`, AV
  satisfies JR when ties are
  broken in favor of committees that provide JR and can fail it otherwise; for every `k ≥ 3`,
  AV fails JR (Theorem 3).
* `isSAVCommittee_savProfile_iff_and_not_providesJR` and
  `mavProfile_isMAVCommittee_not_providesJR`: SAV and MAV fail JR for every `k ≥ 2`
  (Theorem 4).

## Conventions

Voters form a finite type `V`, so `n = Fintype.card V`. A ballot is any `Finset` of candidates,
possibly empty; a committee is a `Finset C`, and the rule predicates require cardinality `k`.
The JR threshold is the product form `n ≤ k * |N|`, which for positive `k` is the source's
rational comparison `|N| ≥ n / k`; natural-number division would make Theorem 1 false.
Where the source's formulas are undefined,
an empty ballot contributes `0` to the SAV score, and the MAV score with no voters is `0`.

## References

* H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh, *Justified representation
  in approval-based committee voting*, Social Choice and Welfare 48 (2017); arXiv:1407.8269.
  Section 2.1, Definition 1, Theorems 1, 3 and 4, and the paragraph before Theorem 2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

variable {V C : Type*} [Fintype V]

/-! ### Justified representation (Definition 1) -/

/-- `W` provides justified representation for `(A, k)` (Definition 1): there is no group `N` of
voters with `n ≤ k * |N|` (the source's `|N| ≥ n / k`, for positive `k`) whose ballots have a
common candidate while no
member of `N` approves a member of `W`. Definition 1 is stated for voters `N = {1, …, n}` and a
committee with `|W| = k ≥ 1`, where this predicate agrees with it; the predicate is defined for
every `W` and `k`. The empty group is not excluded: it violates the condition exactly when there
are no voters and at least one candidate. -/
def ProvidesJR (A : V → Finset C) (k : ℕ) (W : Finset C) : Prop :=
  ¬ ∃ N : Finset V, Fintype.card V ≤ k * N.card ∧ (∃ c, ∀ i ∈ N, c ∈ A i) ∧
      ∀ i ∈ N, Disjoint (A i) W

section Rules

variable [DecidableEq C]

/-! ### Approval-based rules (Section 2.1) -/

/-- The approval score `|{i ∈ N | c ∈ A i}|` of the candidate `c`. -/
def approvalScore (A : V → Finset C) (c : C) : ℕ :=
  (Finset.univ.filter fun i => c ∈ A i).card

/-- The AV score `∑_{c ∈ W} |{i ∈ N | c ∈ A i}|` of the candidate set `W`. -/
def avScore (A : V → Finset C) (W : Finset C) : ℕ :=
  ∑ c ∈ W, approvalScore A c

/-- The AV score counts approvals voter by voter: it is `∑_i |A i ∩ W|`. -/
theorem avScore_eq_sum_card_inter (A : V → Finset C) (W : Finset C) :
    avScore A W = ∑ i, (A i ∩ W).card := by
  unfold avScore approvalScore
  simp only [Finset.card_filter]
  conv_rhs => arg 2; ext i; rw [Finset.inter_comm (A i) W, ← Finset.filter_mem_eq_inter,
    Finset.card_filter]
  exact Finset.sum_comm

/-- `W` is an AV committee for `(A, k)`: `|W| = k` and no `k`-subset of the candidates has a
larger AV score. Ties are not broken: a tie-breaking rule chooses one of the AV committees. -/
def IsAVCommittee (A : V → Finset C) (k : ℕ) (W : Finset C) : Prop :=
  W.card = k ∧ ∀ W' : Finset C, W'.card = k → avScore A W' ≤ avScore A W

/-- The SAV score `∑_i |W ∩ A i| / |A i|` of `W`. Because `x / 0 = 0` in `ℚ`, a voter with an
empty ballot contributes `0`; the source's formula is undefined for such a voter. -/
def savScore (A : V → Finset C) (W : Finset C) : ℚ :=
  ∑ i, ((W ∩ A i).card : ℚ) / (A i).card

/-- `W` is an SAV committee for `(A, k)`: `|W| = k` and no `k`-subset has a larger SAV score. -/
def IsSAVCommittee (A : V → Finset C) (k : ℕ) (W : Finset C) : Prop :=
  W.card = k ∧ ∀ W' : Finset C, W'.card = k → savScore A W' ≤ savScore A W

/-- The PAV score `∑_i r(|W ∩ A i|)` of `W`, where `r(p) = 1 + 1/2 + ⋯ + 1/p` is the harmonic
number `harmonic p`. -/
def pavScore (A : V → Finset C) (W : Finset C) : ℚ :=
  ∑ i, harmonic (W ∩ A i).card

/-- `W` is a PAV committee for `(A, k)`: `|W| = k` and no `k`-subset has a larger PAV score. -/
def IsPAVCommittee (A : V → Finset C) (k : ℕ) (W : Finset C) : Prop :=
  W.card = k ∧ ∀ W' : Finset C, W'.card = k → pavScore A W' ≤ pavScore A W

/-- The MAV score of `W`: the largest Hamming distance `d(W, A i) = |W \ A i| + |A i \ W|` from
`W` to a ballot. It is `0` when there are no voters. -/
def mavScore (A : V → Finset C) (W : Finset C) : ℕ :=
  Finset.univ.sup fun i => (W \ A i).card + (A i \ W).card

/-- `W` is an MAV committee for `(A, k)`: `|W| = k` and no `k`-subset has a smaller MAV
score. -/
def IsMAVCommittee (A : V → Finset C) (k : ℕ) (W : Finset C) : Prop :=
  W.card = k ∧ ∀ W' : Finset C, W'.card = k → mavScore A W ≤ mavScore A W'

/-! ### Checking justified representation (the paragraph before Theorem 2) -/

/-- `s_W(c) = |{i ∈ N | c ∈ A i, A i ∩ W = ∅}|`: the number of voters who approve `c` and
approve no member of `W`. -/
def uncoveredSupport (A : V → Finset C) (W : Finset C) (c : C) : ℕ :=
  (Finset.univ.filter fun i => c ∈ A i ∧ Disjoint (A i) W).card

/-- The JR check: accept `W` iff `k * s_W(c) < n` for every candidate `c`, where `n` is the
number of voters and `s_W(c)` the number of voters approving `c` but no member of `W`. For
positive `k` this is the source's `s_W(c) < n / k`. -/
def checkJR [Fintype C] (A : V → Finset C) (k : ℕ) (W : Finset C) : Bool :=
  decide (∀ c, k * uncoveredSupport A W c < Fintype.card V)

/-- **The JR criterion.** For every natural `k`, `W` provides justified representation for
`(A, k)` if and only if `k * s_W(c) < n` for every candidate `c`, where `n` is the number of
voters and `s_W(c)` is the number of voters who approve `c` but no member of `W`. For
positive `k` this is the source's `s_W(c) < n / k`. -/
theorem providesJR_iff_forall_mul_uncoveredSupport_lt (A : V → Finset C) (k : ℕ)
    (W : Finset C) :
    ProvidesJR A k W ↔ ∀ c, k * uncoveredSupport A W c < Fintype.card V := by
  constructor
  · intro h c
    apply Nat.lt_of_not_ge
    intro hle
    apply h
    refine ⟨Finset.univ.filter (fun i => c ∈ A i ∧ Disjoint (A i) W), hle,
      ⟨c, fun i hi => (Finset.mem_filter.mp hi).2.1⟩, fun i hi => (Finset.mem_filter.mp hi).2.2⟩
  · intro h ⟨N, hNcard, ⟨c, hc⟩, hdisj⟩
    have hle : N.card ≤ uncoveredSupport A W c :=
      Finset.card_le_card fun i hi => (Finset.mem_filter_univ i).mpr ⟨hc i hi, hdisj i hi⟩
    exact (h c).not_ge (hNcard.trans (Nat.mul_le_mul_left k hle))

/-- **Correctness of the JR check.** For a finite electorate and candidate set,
`checkJR A k W` returns `true` if and only if `W` provides justified representation
for `(A, k)`. -/
theorem checkJR_eq_true_iff [Fintype C] (A : V → Finset C) (k : ℕ) (W : Finset C) :
    checkJR A k W = true ↔ ProvidesJR A k W := by
  unfold checkJR
  rw [decide_eq_true_iff]
  exact (providesJR_iff_forall_mul_uncoveredSupport_lt A k W).symm

/-! ### GreedyAV (Section 2.1) and Theorem 1 -/

/-- One GreedyAV round from the committee `W`: the chosen candidate `c ∉ W` maximizes `s_W` over
the candidates outside `W`. The ballots still in the source's `A'` are those disjoint from `W`,
so a candidate's approval score with respect to `A'` is `s_W`. Once no remaining ballot approves
a candidate outside `W`, every such candidate has `s_W = 0`, so this round also covers the
source's arbitrary completion. -/
def IsGreedyAVStep (A : V → Finset C) (W : Finset C) (c : C) : Prop :=
  c ∉ W ∧ ∀ d, d ∉ W → uncoveredSupport A W d ≤ uncoveredSupport A W c

/-- `IsGreedyAVRun A j W`: some run of GreedyAV reaches the committee `W` after `j` rounds.
Every tie-breaking procedure is allowed, history-dependent ones included. -/
inductive IsGreedyAVRun (A : V → Finset C) : ℕ → Finset C → Prop
  /-- GreedyAV starts from the empty committee. -/
  | nil : IsGreedyAVRun A 0 ∅
  /-- A round adds a candidate allowed by `IsGreedyAVStep`. -/
  | step {j : ℕ} {W : Finset C} {c : C} :
      IsGreedyAVRun A j W → IsGreedyAVStep A W c → IsGreedyAVRun A (j + 1) (insert c W)

/-- A GreedyAV run of `k` rounds outputs a committee of size `k`. -/
theorem IsGreedyAVRun.card_eq {A : V → Finset C} {k : ℕ} {W : Finset C}
    (h : IsGreedyAVRun A k W) : W.card = k := by
  induction h with
  | nil => simp
  | step _ hstep ih =>
    unfold IsGreedyAVStep at hstep
    rw [Finset.card_insert_of_notMem hstep.1, ih]

/-- GreedyAV can run `k` rounds whenever `k ≤ |C|`. -/
theorem exists_isGreedyAVRun [Fintype C] (A : V → Finset C) {k : ℕ}
    (hk : k ≤ Fintype.card C) : ∃ W, IsGreedyAVRun A k W := by
  induction k with
  | zero => exact ⟨∅, .nil⟩
  | succ k ih =>
    have hk' : k ≤ Fintype.card C := Nat.le_of_succ_le hk
    obtain ⟨W, hW⟩ := ih hk'
    have hcard : W.card = k := hW.card_eq
    have hlt : W.card < (Finset.univ : Finset C).card := by
      rw [Finset.card_univ, hcard]
      omega
    obtain ⟨c, -, hcW⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hne : (Finset.univ \ W).Nonempty :=
      ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcW⟩⟩
    obtain ⟨c', hc'mem, hc'max⟩ :=
      Finset.exists_max_image (Finset.univ \ W) (uncoveredSupport A W) hne
    have hc'nmem : c' ∉ W := (Finset.mem_sdiff.mp hc'mem).2
    refine ⟨insert c' W, .step hW ⟨hc'nmem, fun d hdW => ?_⟩⟩
    have hdmem : d ∈ Finset.univ \ W :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hdW⟩
    exact hc'max d hdmem

private theorem coveredFilter_insert_card (A : V → Finset C) (W : Finset C) (c : C) :
    (Finset.univ.filter fun i => ¬ Disjoint (A i) (insert c W)).card =
    (Finset.univ.filter fun i => ¬ Disjoint (A i) W).card +
    (Finset.univ.filter fun i => c ∈ A i ∧ Disjoint (A i) W).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.disjoint_insert_right]
  by_cases hD : Disjoint (A i) W <;> by_cases hc : c ∈ A i <;> simp [hD, hc]

private theorem mul_card_le_coveredFilter_card_of_run {A : V → Finset C} {j : ℕ} {W : Finset C}
    (h : IsGreedyAVRun A j W) :
    ∀ (N : Finset V) (c₀ : C), (∀ i ∈ N, c₀ ∈ A i) → (∀ i ∈ N, Disjoint (A i) W) →
    j * N.card ≤ (Finset.univ.filter fun i => ¬ Disjoint (A i) W).card := by
  induction h with
  | nil =>
    intro N c₀ _ _
    simp
  | @step j W c _ hstep ih =>
    intro N c₀ hcommon hdisj
    unfold IsGreedyAVStep at hstep
    obtain ⟨_, hmax⟩ := hstep
    have hdisjW : ∀ i ∈ N, Disjoint (A i) W :=
      fun i hi => (Finset.disjoint_insert_right.mp (hdisj i hi)).2
    have ih' := ih N c₀ hcommon hdisjW
    by_cases hNe : N.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hNe
      have hc₀W : c₀ ∉ W :=
        Finset.disjoint_left.mp (hdisjW i₀ hi₀) (hcommon i₀ hi₀)
      have hNle : N.card ≤ uncoveredSupport A W c₀ :=
        Finset.card_le_card fun i hi => (Finset.mem_filter_univ i).mpr ⟨hcommon i hi, hdisjW i hi⟩
      rw [Nat.succ_mul, coveredFilter_insert_card]
      exact Nat.add_le_add ih' (hNle.trans (hmax c₀ hc₀W))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hNe]

/-- **GreedyAV satisfies justified representation** (Theorem 1 of Aziz et al.): with at least
one voter, every committee that GreedyAV outputs, under every tie-breaking, provides justified
representation. -/
theorem IsGreedyAVRun.providesJR [Nonempty V] {A : V → Finset C} {k : ℕ} {W : Finset C}
    (h : IsGreedyAVRun A k W) : ProvidesJR A k W := by
  rintro ⟨N, hNcard, ⟨c₀, hcommon⟩, hdisj⟩
  have hinv := mul_card_le_coveredFilter_card_of_run h N c₀ hcommon hdisj
  have hNle : N.card ≤ (Finset.univ.filter fun i => Disjoint (A i) W).card :=
    Finset.card_le_card fun i hi => (Finset.mem_filter_univ i).mpr (hdisj i hi)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i => Disjoint (A i) W)
  rw [Finset.card_univ] at hsplit
  have hN0 : N.card = 0 := by omega
  rw [hN0, mul_zero] at hNcard
  exact Fintype.card_pos.not_ge hNcard

/-! ### AV (Theorem 3) -/

private theorem exists_avTwo_of_not_providesJR [Nonempty V] {A : V → Finset C}
    {W : Finset C} (hW : IsAVCommittee A 2 W) (hJR : ¬ ProvidesJR A 2 W) :
    ∃ a c, a ∈ W ∧ c ∉ W ∧ IsAVCommittee A 2 {a, c} ∧ ProvidesJR A 2 {a, c} := by
  classical
  unfold IsAVCommittee at hW
  obtain ⟨hWcard, hWopt⟩ := hW
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hWcard
  unfold ProvidesJR at hJR
  obtain ⟨N, hNcard, ⟨c, hcommon⟩, hdisj⟩ := Classical.byContradiction hJR
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
  have hcW : c ∉ ({a, b} : Finset C) :=
    Finset.disjoint_left.mp (hdisj i₀ hi₀) (hcommon i₀ hi₀)
  obtain ⟨hca, hcb⟩ : a ≠ c ∧ b ≠ c := by simpa [eq_comm] using hcW
  -- Only voters outside N can approve a or b, whereas every voter in N approves c.
  have hsub (x : C) (hx : x ∈ ({a, b} : Finset C)) :
      (Finset.univ.filter fun i => x ∈ A i) ⊆ Nᶜ :=
    fun i hi => Finset.mem_compl.mpr fun hiN =>
      Finset.disjoint_right.mp (hdisj i hiN) hx (Finset.mem_filter.mp hi).2
  have hle_b : approvalScore A b ≤ Nᶜ.card := Finset.card_le_card (hsub b (by simp))
  have hle_c : Nᶜ.card ≤ approvalScore A c := by
    have hout : Nᶜ.card ≤ N.card := by
      rw [Finset.card_compl]
      omega
    apply hout.trans
    exact Finset.card_le_card fun i hi => (Finset.mem_filter_univ i).mpr (hcommon i hi)
  have hpair (x y : C) (hxy : x ≠ y) :
      avScore A {x, y} = approvalScore A x + approvalScore A y := by
    unfold avScore
    rw [Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
  -- Replacing b by c cannot lower the score.
  have hAVac : IsAVCommittee A 2 {a, c} := by
    refine ⟨Finset.card_pair hca, fun W' hW' => (hWopt W' hW').trans ?_⟩
    rw [hpair a b hab, hpair a c hca]
    exact Nat.add_le_add_left (hle_b.trans hle_c) _
  -- Replacing a by c cannot raise it, so every voter outside N must approve a.
  have hle_a : approvalScore A c ≤ approvalScore A a := by
    have hbc := hWopt {b, c} (Finset.card_pair hcb)
    rw [hpair b c hcb, hpair a b hab, add_comm (approvalScore A a)] at hbc
    exact Nat.le_of_add_le_add_left hbc
  have heq : (Finset.univ.filter fun i => a ∈ A i) = Nᶜ :=
    Finset.eq_of_subset_of_card_le (hsub a (by simp)) (hle_c.trans hle_a)
  refine ⟨a, c, by simp, hcW, hAVac, ?_⟩
  rw [providesJR_iff_forall_mul_uncoveredSupport_lt]
  intro d
  have hs : uncoveredSupport A {a, c} d = 0 := by
    apply Finset.card_filter_eq_zero_iff.mpr
    rintro i _ ⟨-, hd⟩
    rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right] at hd
    by_cases hi : i ∈ N
    · exact hd.2 (hcommon i hi)
    · have hmem := Finset.mem_compl.mpr hi
      rw [← heq] at hmem
      exact hd.1 (Finset.mem_filter.mp hmem).2
  rwa [hs, mul_zero]

/-- **Theorem 3, `k = 2`.** With at least one voter and at least two candidates, some AV
committee of size `2` provides justified representation: AV satisfies JR for `k = 2` when ties
are broken in favor of committees that provide it. -/
theorem exists_isAVCommittee_two_providesJR [Fintype C] [Nonempty V] (A : V → Finset C)
    (hC : 2 ≤ Fintype.card C) : ∃ W, IsAVCommittee A 2 W ∧ ProvidesJR A 2 W := by
  have hne : (Finset.powersetCard 2 (Finset.univ : Finset C)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by rwa [Finset.card_univ])
  obtain ⟨W, hWmem, hWmax⟩ :=
    Finset.exists_max_image (Finset.powersetCard 2 (Finset.univ : Finset C)) (avScore A) hne
  have hWcard : W.card = 2 := (Finset.mem_powersetCard.mp hWmem).2
  have hAV : IsAVCommittee A 2 W :=
    ⟨hWcard, fun W' hW' => hWmax W' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ W', hW'⟩)⟩
  by_cases hJR : ProvidesJR A 2 W
  · exact ⟨W, hAV, hJR⟩
  · obtain ⟨a, c, -, -, hAVac, hJRac⟩ := exists_avTwo_of_not_providesJR hAV hJR
    exact ⟨{a, c}, hAVac, hJRac⟩

/-- With at least one voter, a unique two-seat AV winner provides JR: for `k = 2` a
failure of AV needs a tie. -/
theorem providesJR_of_isAVCommittee_two_unique [Nonempty V] {A : V → Finset C} {W : Finset C}
    (hW : IsAVCommittee A 2 W) (huniq : ∀ W', IsAVCommittee A 2 W' → W' = W) :
    ProvidesJR A 2 W := by
  by_contra hJR
  obtain ⟨a, c, _, hcW, hAVac, -⟩ := exists_avTwo_of_not_providesJR hW hJR
  have heq := huniq {a, c} hAVac
  have hcmem : c ∈ ({a, c} : Finset C) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
  rw [heq] at hcmem
  exact hcW hcmem

/-- The tie in the proof of Theorem 3, with `n' = 1`: voter `0` approves `{0, 2}` and voter `1`
approves `{1}`. -/
def avTieProfile : Fin 2 → Finset (Fin 3) := ![{0, 2}, {1}]

/-- **Theorem 3 needs its tie rule.** `{0, 2}` is an AV committee for `(avTieProfile, 2)` and
does not provide justified representation: voter `1` alone is a group of size
`1 ≥ n / k = 1`. -/
theorem isAVCommittee_avTieProfile_not_providesJR :
    IsAVCommittee avTieProfile 2 {0, 2} ∧ ¬ ProvidesJR avTieProfile 2 {0, 2} := by
  unfold IsAVCommittee ProvidesJR avTieProfile
  decide

/-- The profile in the proof of Theorem 3 for `k ≥ 3`: `n = k` voters and the candidates
`0, …, k`; voter `0` approves `{0}` and every other voter approves `{1, …, k}`. -/
def avProfile (k : ℕ) : Fin k → Finset (Fin (k + 1)) :=
  fun i => if (i : ℕ) = 0 then {0} else Finset.univ.erase 0

/-- **Theorem 3, `k ≥ 3`.** The unique AV committee for `(avProfile k, k)` is `{1, …, k}`, and
it does not provide justified representation. -/
theorem isAVCommittee_avProfile_iff_and_not_providesJR {k : ℕ} (hk : 3 ≤ k) :
    (∀ W, IsAVCommittee (avProfile k) k W ↔ W = Finset.univ.erase 0) ∧
      ¬ ProvidesJR (avProfile k) k (Finset.univ.erase 0) := by
  have hkpos : 0 < k := by omega
  have hfilter (j : Fin (k + 1)) : (Finset.univ.filter fun i => j ∈ avProfile k i) =
      if j = 0 then {⟨0, hkpos⟩} else Finset.univ.erase ⟨0, hkpos⟩ := by
    unfold avProfile
    grind
  have h0 : approvalScore (avProfile k) 0 = 1 := by
    unfold approvalScore
    rw [hfilter, ite_eq_left rfl, Finset.card_singleton]
  have hj (j : Fin (k + 1)) (hj0 : j ≠ 0) : approvalScore (avProfile k) j = k - 1 := by
    unfold approvalScore
    rw [hfilter, ite_eq_right hj0, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hcard : (Finset.univ.erase (0 : Fin (k + 1))).card = k := by
    simp [Finset.card_erase_of_mem]
  have hWerase (W : Finset (Fin (k + 1))) (hW : W.card = k) : ∃ j, W = Finset.univ.erase j := by
    have hcompl : Wᶜ.card = 1 := by simp [Finset.card_compl, hW]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl
    exact ⟨j, by rw [← Finset.compl_singleton, ← hj, compl_compl]⟩
  -- Omitting any nonzero candidate costs more approvals than omitting 0.
  have hlt (j : Fin (k + 1)) (hj0 : j ≠ 0) :
      avScore (avProfile k) (Finset.univ.erase j) <
        avScore (avProfile k) (Finset.univ.erase 0) := by
    have hsum (x : Fin (k + 1)) :=
      Finset.add_sum_erase Finset.univ (approvalScore (avProfile k)) (Finset.mem_univ x)
    have e0 := hsum 0
    have ej := hsum j
    rw [h0] at e0
    rw [hj j hj0] at ej
    unfold avScore
    omega
  constructor
  · intro W
    constructor
    · rintro ⟨hWcard, hWopt⟩
      obtain ⟨j, rfl⟩ := hWerase W hWcard
      by_cases hj0 : j = 0
      · rw [hj0]
      · exact ((hlt j hj0).not_ge (hWopt _ hcard)).elim
    · rintro rfl
      refine ⟨hcard, fun W' hW' => ?_⟩
      obtain ⟨j, rfl⟩ := hWerase W' hW'
      by_cases hj0 : j = 0
      · rw [hj0]
      · exact (hlt j hj0).le
  · intro hJR
    apply hJR
    refine ⟨{⟨0, hkpos⟩}, by simp, ⟨0, ?_⟩, ?_⟩ <;> unfold avProfile <;> simp

/-! ### SAV and MAV (Theorem 4) -/

/-- The SAV profile in the proof of Theorem 4: candidates `X = Fin (k + 1)` (left) and
`Y = Fin k` (right) and `n = k` voters. In the construction for `k ≥ 2`, voter `0` approves
`X`, voter `1` approves `{y₀, y₁}` and voter `i ≥ 2` approves `{yᵢ}`. -/
def savProfile (k : ℕ) : Fin k → Finset (Fin (k + 1) ⊕ Fin k) := fun i =>
  if (i : ℕ) = 0 then Finset.univ.map Function.Embedding.inl
  else (Finset.univ.filter fun j : Fin k =>
      ((i : ℕ) = 1 ∧ (j : ℕ) ≤ 1) ∨ (2 ≤ (i : ℕ) ∧ j = i)).map Function.Embedding.inr

private def savX (k : ℕ) : Finset (Fin (k + 1) ⊕ Fin k) :=
  Finset.univ.map Function.Embedding.inl
private def savY (k : ℕ) : Finset (Fin (k + 1) ⊕ Fin k) :=
  Finset.univ.map Function.Embedding.inr

private theorem savX_card {k : ℕ} : (savX k).card = k + 1 := by
  unfold savX
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem savY_card {k : ℕ} : (savY k).card = k := by
  unfold savY
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem savXY_disj {k : ℕ} : Disjoint (savX k) (savY k) := by
  rw [Finset.disjoint_left]
  intro c hc
  simp only [savX, savY, Finset.mem_map, Finset.mem_univ, true_and] at hc ⊢
  obtain ⟨x, hex⟩ := hc
  subst hex
  rintro ⟨j, heq⟩
  have hcontra : (Sum.inl x : Fin (k+1) ⊕ Fin k) = Sum.inr j := heq.symm
  exact absurd hcontra Sum.inl_ne_inr

private theorem savX_union_Y {k : ℕ} : savX k ∪ savY k = Finset.univ := by
  ext c
  simp only [savX, savY, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
    Finset.mem_univ, iff_true]
  cases c with
  | inl x => exact Or.inl ⟨x, rfl⟩
  | inr j => exact Or.inr ⟨j, rfl⟩

private theorem savW_split {k : ℕ} (W : Finset (Fin (k + 1) ⊕ Fin k)) :
    (W ∩ savX k).card + (W ∩ savY k).card = W.card := by
  have hunion : (W ∩ savX k) ∪ (W ∩ savY k) = W := by
    rw [← Finset.inter_union_distrib_left, savX_union_Y, Finset.inter_univ]
  have hdisj : Disjoint (W ∩ savX k) (W ∩ savY k) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right savXY_disj
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  exact hcard.symm

private theorem savA0 {k : ℕ} (hkpos : 0 < k) :
    savProfile k ⟨0, hkpos⟩ = savX k := rfl

private theorem savA1_eq {k : ℕ} (hkpos : 0 < k) (hk1 : 1 < k) :
    savProfile k ⟨1, hk1⟩ =
      {Sum.inr (⟨0, hkpos⟩ : Fin k), Sum.inr (⟨1, hk1⟩ : Fin k)} := by
  have hfilter : (Finset.univ.filter fun j : Fin k => (j : ℕ) ≤ 1) =
      {⟨0, hkpos⟩, ⟨1, hk1⟩} := by grind
  unfold savProfile
  simp [hfilter]

private theorem savA1_card {k : ℕ} (hkpos : 0 < k) (hk1 : 1 < k) :
    (savProfile k ⟨1, hk1⟩).card = 2 := by
  rw [savA1_eq hkpos hk1, Finset.card_pair (by simp [Fin.ext_iff])]

private theorem savA1_sub_Y {k : ℕ} (hkpos : 0 < k) (hk1 : 1 < k) :
    savProfile k ⟨1, hk1⟩ ⊆ savY k := by
  simp [savA1_eq hkpos hk1, savY, Finset.insert_subset_iff, Finset.mem_map]

private theorem savAi {k : ℕ} (i : Fin k) (hi2 : 2 ≤ (i : ℕ)) :
    savProfile k i = {Sum.inr i} := by
  have hi0 : (i : ℕ) ≠ 0 := by omega
  have hi1 : (i : ℕ) ≠ 1 := by omega
  unfold savProfile
  simp [hi0, hi1, hi2, Finset.filter_eq']

private theorem mem_erase_erase_ge_two {k : ℕ} (hkpos : 0 < k) (hk1 : 1 < k)
    (i : Fin k) (hi : i ∈ (Finset.univ.erase (⟨0, hkpos⟩ : Fin k)).erase (⟨1, hk1⟩ : Fin k)) :
    2 ≤ (i : ℕ) := by
  grind

private theorem savScore_split {k : ℕ} (hkpos : 0 < k) (hk1 : 1 < k)
    (W : Finset (Fin (k + 1) ⊕ Fin k)) :
    savScore (savProfile k) W =
      ((W ∩ savX k).card : ℚ) / (k + 1) + ((W ∩ savProfile k ⟨1, hk1⟩).card : ℚ) / 2 +
      ((((Finset.univ.erase (⟨0, hkpos⟩ : Fin k)).erase (⟨1, hk1⟩ : Fin k)).filter
        (fun i => Sum.inr i ∈ W)).card : ℚ) := by
  have h1mem : (⟨1, hk1⟩ : Fin k) ∈ Finset.univ.erase (⟨0, hkpos⟩ : Fin k) := by
    simp [Fin.ext_iff]
  unfold savScore
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hkpos⟩ : Fin k)),
    ← Finset.add_sum_erase _ _ h1mem, savA0 hkpos, savX_card, savA1_card hkpos hk1, ← add_assoc]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  congr 1
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [savAi i (mem_erase_erase_ge_two hkpos hk1 i hi), Finset.inter_singleton]
  split <;> simp

private theorem filter_card_eq {k : ℕ} (hkpos : 0 < k) (hk1 : 1 < k)
    (W : Finset (Fin (k + 1) ⊕ Fin k)) :
    (((Finset.univ.erase (⟨0, hkpos⟩ : Fin k)).erase (⟨1, hk1⟩ : Fin k)).filter
      (fun i => Sum.inr i ∈ W)).card =
    (W ∩ savY k).card - (W ∩ savProfile k (⟨1, hk1⟩ : Fin k)).card := by
  have hmap : (W ∩ savY k) \ savProfile k ⟨1, hk1⟩ =
      (((Finset.univ.erase (⟨0, hkpos⟩ : Fin k)).erase (⟨1, hk1⟩ : Fin k)).filter
        (fun i => Sum.inr i ∈ W)).map Function.Embedding.inr := by
    ext c
    cases c <;> simp [savY, Finset.mem_map, savA1_eq hkpos hk1]
    grind
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, Finset.card_sdiff, Finset.inter_left_comm,
    Finset.inter_eq_left.mpr (savA1_sub_Y hkpos hk1)] at hcard
  exact hcard.symm

private theorem savA_le_U {k : ℕ} (hkpos : 0 < k) (hk1 : 1 < k)
    (W : Finset (Fin (k + 1) ⊕ Fin k)) :
    (W ∩ savProfile k (⟨1, hk1⟩ : Fin k)).card ≤ (W ∩ savY k).card := by
  apply Finset.card_le_card
  exact Finset.inter_subset_inter le_rfl (savA1_sub_Y hkpos hk1)

private theorem savErase_card {k : ℕ} (hkpos : 0 < k) (hk1 : 1 < k) :
    (((Finset.univ.erase (⟨0, hkpos⟩ : Fin k)).erase (⟨1, hk1⟩ : Fin k))).card = k - 2 := by
  simp [Fin.ext_iff, Nat.sub_sub]

private theorem savScore_eq_form {k : ℕ} (hkpos : 0 < k) (hk1 : 1 < k)
    (W : Finset (Fin (k + 1) ⊕ Fin k)) :
    savScore (savProfile k) W =
      (((W ∩ savX k).card : ℚ) / (k + 1) + ((W ∩ savProfile k (⟨1, hk1⟩ : Fin k)).card : ℚ) / 2 +
      ((((W ∩ savY k).card - (W ∩ savProfile k (⟨1, hk1⟩ : Fin k)).card : ℕ)) : ℚ)) := by
  rw [savScore_split hkpos hk1 W, filter_card_eq hkpos hk1 W]

private theorem savScore_Y {k : ℕ} (hk : 2 ≤ k) :
    savScore (savProfile k) (savY k) = (k : ℚ) - 1 := by
  have hkpos : 0 < k := by omega
  have hk1 : 1 < k := by omega
  have hform := savScore_eq_form hkpos hk1 (savY k)
  have ht0 : (savY k ∩ savX k).card = 0 := by
    have hempty : savY k ∩ savX k = ∅ := by
      rw [Finset.inter_comm]
      exact Finset.disjoint_iff_inter_eq_empty.mp savXY_disj
    rw [hempty, Finset.card_empty]
  have haY : (savY k ∩ savProfile k (⟨1, hk1⟩ : Fin k)).card = 2 := by
    have heq : savY k ∩ savProfile k (⟨1, hk1⟩ : Fin k) =
        savProfile k (⟨1, hk1⟩ : Fin k) :=
      Finset.inter_eq_right.mpr (savA1_sub_Y hkpos hk1)
    rw [heq, savA1_card hkpos hk1]
  have huY : (savY k ∩ savY k).card = k := by
    rw [Finset.inter_eq_left.mpr le_rfl, savY_card]
  rw [ht0, haY, huY, Nat.cast_sub hk] at hform
  norm_num at hform
  linarith

private theorem savScore_lt {k : ℕ} (hk : 2 ≤ k)
    (W : Finset (Fin (k + 1) ⊕ Fin k)) (hWcard : W.card = k) (hne : W ≠ savY k) :
    savScore (savProfile k) W < (k : ℚ) - 1 := by
  have hkpos : 0 < k := by omega
  have hk1 : 1 < k := by omega
  have hform := savScore_eq_form hkpos hk1 W
  have htu : (W ∩ savX k).card + (W ∩ savY k).card = k := by
    have h := savW_split W
    omega
  have haU := savA_le_U hkpos hk1 W
  have hTU : ((W ∩ savX k).card : ℚ) + ((W ∩ savY k).card : ℚ) = (k : ℚ) := by
    exact_mod_cast htu
  have hA0 : (0 : ℚ) ≤ ((W ∩ savProfile k (⟨1, hk1⟩ : Fin k)).card : ℚ) :=
    Nat.cast_nonneg _
  have hsub : ((((W ∩ savY k).card - (W ∩ savProfile k (⟨1, hk1⟩ : Fin k)).card : ℕ)) : ℚ) =
      ((W ∩ savY k).card : ℚ) - ((W ∩ savProfile k (⟨1, hk1⟩ : Fin k)).card : ℚ) :=
    Nat.cast_sub haU
  rw [hsub] at hform
  by_cases h0 : (W ∩ savX k).card = 0
  · have hempty : W ∩ savX k = ∅ := Finset.card_eq_zero.mp h0
    have hWYsub : W ⊆ savY k := by
      intro c hcW
      have huniv : c ∈ savX k ∪ savY k := by
        rw [savX_union_Y]
        exact Finset.mem_univ c
      rw [Finset.mem_union] at huniv
      rcases huniv with hcX | hcY
      · exfalso
        have hmem : c ∈ W ∩ savX k := Finset.mem_inter.mpr ⟨hcW, hcX⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty c hmem
      · exact hcY
    have hYc : (savY k).card = k := savY_card
    have hWeq : W = savY k := Finset.eq_of_subset_of_card_le hWYsub (by omega)
    exact (hne hWeq).elim
  · have ht1 : 1 ≤ (W ∩ savX k).card := by omega
    by_cases h1 : (W ∩ savX k).card = 1
    · have ha1 : 1 ≤ (W ∩ savProfile k (⟨1, hk1⟩ : Fin k)).card := by
        have hflt := filter_card_eq hkpos hk1 W
        have hle : ((((Finset.univ.erase (⟨0, hkpos⟩ : Fin k)).erase (⟨1, hk1⟩ : Fin k)).filter
            (fun i => Sum.inr i ∈ W))).card ≤ k - 2 := by
          have hsub2 : ((((Finset.univ.erase (⟨0, hkpos⟩ : Fin k)).erase (⟨1, hk1⟩ : Fin k)).filter
              (fun i => Sum.inr i ∈ W))) ⊆
              ((Finset.univ.erase (⟨0, hkpos⟩ : Fin k)).erase (⟨1, hk1⟩ : Fin k)) :=
            Finset.filter_subset _ _
          have hcc := Finset.card_le_card hsub2
          rw [savErase_card hkpos hk1] at hcc
          exact hcc
        omega
      have ha1Q : (1 : ℚ) ≤ ((W ∩ savProfile k (⟨1, hk1⟩ : Fin k)).card : ℚ) := by
        exact_mod_cast ha1
      have hK2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have hposK : (0 : ℚ) < (k : ℚ) + 1 := by
        have hnn := Nat.cast_nonneg (α := ℚ) k
        linarith
      have hdiv1 : (1 : ℚ) / ((k : ℚ) + 1) < 1 / 2 := by
        rw [div_lt_iff₀ hposK]
        linarith
      rw [h1, Nat.cast_one] at hform hTU
      linarith [hform, hTU, hdiv1, ha1Q]
    · have ht2 : 2 ≤ (W ∩ savX k).card := by omega
      have hprod : ((W ∩ savX k).card - 1) * 2 ≤ ((W ∩ savX k).card - 1) * k :=
        Nat.mul_le_mul_left _ hk
      have hexpand : ((W ∩ savX k).card - 1) * (k + 1) =
          ((W ∩ savX k).card - 1) * k + ((W ∩ savX k).card - 1) := by
        rw [mul_add, mul_one]
      have hNat : (W ∩ savX k).card < ((W ∩ savX k).card - 1) * (k + 1) := by omega
      have hQ : (((W ∩ savX k).card - 1) * (k + 1) : ℚ) >
          ((W ∩ savX k).card : ℚ) := by
        exact_mod_cast hNat
      have hposK : (0 : ℚ) < (k : ℚ) + 1 := by
        have hnn := Nat.cast_nonneg (α := ℚ) k
        linarith
      have hdiv : ((W ∩ savX k).card : ℚ) / ((k : ℚ) + 1) <
          ((W ∩ savX k).card : ℚ) - 1 := by
        rw [div_lt_iff₀ hposK]
        linarith [hQ]
      linarith [hform, hdiv, hTU, hA0]

/-- **Theorem 4, SAV.** For `k ≥ 2` the unique SAV committee for `(savProfile k, k)` is `Y`,
and it does not provide justified representation: voter `0` is unrepresented. -/
theorem isSAVCommittee_savProfile_iff_and_not_providesJR {k : ℕ} (hk : 2 ≤ k) :
    (∀ W, IsSAVCommittee (savProfile k) k W ↔ W = Finset.univ.map Function.Embedding.inr) ∧
      ¬ ProvidesJR (savProfile k) k (Finset.univ.map Function.Embedding.inr) := by
  change (∀ W, IsSAVCommittee (savProfile k) k W ↔ W = savY k) ∧
    ¬ ProvidesJR (savProfile k) k (savY k)
  constructor
  · intro W
    constructor
    · intro hWc
      obtain ⟨hWcard, hWopt⟩ := hWc
      by_cases hWY : W = savY k
      · exact hWY
      · exfalso
        have hlt := savScore_lt hk W hWcard hWY
        have hY : savScore (savProfile k) (savY k) = (k : ℚ) - 1 := savScore_Y hk
        have hle := hWopt (savY k) savY_card
        linarith
    · intro hWeq
      rw [hWeq]
      refine ⟨savY_card, fun W' hW' => ?_⟩
      by_cases hWY : W' = savY k
      · subst hWY
        exact le_rfl
      · have hlt := savScore_lt hk W' hW' hWY
        have hY : savScore (savProfile k) (savY k) = (k : ℚ) - 1 := savScore_Y hk
        linarith
  · have hkpos : 0 < k := by omega
    have hk1pos : 0 < k + 1 := by omega
    intro hJR
    unfold ProvidesJR at hJR
    apply hJR
    refine ⟨{⟨0, hkpos⟩}, by simp [Fintype.card_fin],
      ⟨Sum.inl (⟨0, hk1pos⟩ : Fin (k + 1)), ?_⟩, ?_⟩
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      rw [savA0 hkpos]
      unfold savX
      rw [Finset.mem_map]
      exact ⟨⟨0, hk1pos⟩, Finset.mem_univ _, rfl⟩
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      rw [savA0 hkpos]
      exact savXY_disj

/-- The MAV profile in the proof of Theorem 4: candidates `some (inl i) = xᵢ`,
`some (inr i) = yᵢ` and `none = z`; voter `inl i` approves `{xᵢ, yᵢ}` and voter `inr i`
approves `{z}`, so `n = 2k`. -/
def mavProfile (k : ℕ) : Fin k ⊕ Fin k → Finset (Option (Fin k ⊕ Fin k))
  | .inl i => {some (.inl i), some (.inr i)}
  | .inr _ => {none}

private def inlSomeEmb (k : ℕ) : Fin k ↪ Option (Fin k ⊕ Fin k) :=
  ⟨fun i => some (.inl i), fun i j h => by simpa using h⟩

private def mavX (k : ℕ) : Finset (Option (Fin k ⊕ Fin k)) :=
  Finset.univ.map (inlSomeEmb k)

private theorem mavX_card {k : ℕ} : (mavX k).card = k := by
  unfold mavX
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem mavX_notMem_none {k : ℕ} : (none : Option (Fin k ⊕ Fin k)) ∉ mavX k := by
  intro hcon
  rw [mavX, Finset.mem_map] at hcon
  obtain ⟨i, -, hcon⟩ := hcon
  have h2 : (some (Sum.inl i) : Option (Fin k ⊕ Fin k)) = none := hcon
  exact absurd h2 (Option.some_ne_none _)

private theorem mavX_mem_inl {k : ℕ} (i : Fin k) :
    (some (.inl i) : Option (Fin k ⊕ Fin k)) ∈ mavX k := by
  rw [mavX, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem mavX_notMem_inr {k : ℕ} (j : Fin k) :
    (some (.inr j) : Option (Fin k ⊕ Fin k)) ∉ mavX k := by
  intro hcon
  rw [mavX, Finset.mem_map] at hcon
  obtain ⟨i, -, hcon⟩ := hcon
  have h2 : (some (Sum.inl i) : Option (Fin k ⊕ Fin k)) = some (Sum.inr j) := hcon
  have h3 : (Sum.inl i : Fin k ⊕ Fin k) = Sum.inr j := Option.some_inj.mp h2
  exact absurd h3 Sum.inl_ne_inr

private theorem mavX_dist_inl {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    ((mavX k \ mavProfile k (.inl i)).card + (mavProfile k (.inl i) \ mavX k).card) = k := by
  have haX := mavX_mem_inl i
  have hd := Finset.disjoint_singleton_right.mpr (mavX_notMem_inr i)
  have hA : mavProfile k (.inl i) = {some (.inl i), some (.inr i)} := rfl
  rw [hA, Finset.sdiff_insert, Finset.insert_sdiff_of_mem _ haX,
    Finset.sdiff_eq_self_of_disjoint hd, Finset.sdiff_eq_self_of_disjoint hd.symm,
    Finset.card_erase_of_mem haX, mavX_card, Finset.card_singleton]
  omega

private theorem mavX_dist_inr {k : ℕ} (j : Fin k) :
    ((mavX k \ mavProfile k (.inr j)).card + (mavProfile k (.inr j) \ mavX k).card) = k + 1 := by
  have hd : Disjoint (mavX k) {none} := Finset.disjoint_singleton_right.mpr mavX_notMem_none
  have hA : mavProfile k (.inr j) = {none} := rfl
  rw [hA, Finset.sdiff_eq_self_of_disjoint hd, Finset.sdiff_eq_self_of_disjoint hd.symm,
    mavX_card, Finset.card_singleton]

private theorem mavScore_X {k : ℕ} (hk : 2 ≤ k) :
    mavScore (mavProfile k) (mavX k) = k + 1 := by
  have hkpos : 0 < k := by omega
  unfold mavScore
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    cases v with
    | inl i =>
      rw [mavX_dist_inl hk i]
      omega
    | inr j =>
      rw [mavX_dist_inr j]
  · have hle := Finset.le_sup (s := (Finset.univ : Finset (Fin k ⊕ Fin k)))
      (f := fun i => ((mavX k \ mavProfile k i).card + (mavProfile k i \ mavX k).card))
      (Finset.mem_univ (.inr (⟨0, hkpos⟩ : Fin k)))
    rw [mavX_dist_inr] at hle
    exact hle

private def mavPairIdx {k : ℕ} (hkpos : 0 < k) : Option (Fin k ⊕ Fin k) → Fin k
  | some (.inl i) => i
  | some (.inr i) => i
  | none => ⟨0, hkpos⟩

private theorem exists_dist_ge_of_mem_none {k : ℕ} (hk : 2 ≤ k)
    (W : Finset (Option (Fin k ⊕ Fin k)))
    (hWcard : W.card = k) (hnone : (none : Option (Fin k ⊕ Fin k)) ∈ W) :
    ∃ i : Fin k, ((W \ mavProfile k (.inl i)).card + (mavProfile k (.inl i) \ W).card) = k + 2 := by
  have hkpos : 0 < k := by omega
  have hlt : ((W.erase none).image (mavPairIdx hkpos)).card <
      (Finset.univ : Finset (Fin k)).card := by
    apply lt_of_le_of_lt Finset.card_image_le
    rw [Finset.card_erase_of_mem hnone, hWcard, Finset.card_fin]
    omega
  obtain ⟨i₀, _, hi₀S⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hA : mavProfile k (.inl i₀) = {some (.inl i₀), some (.inr i₀)} := rfl
  have hdisj : Disjoint W (mavProfile k (.inl i₀)) := by
    rw [hA, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    constructor <;> intro hmem <;> apply hi₀S <;>
      exact Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨Option.some_ne_none _, hmem⟩, rfl⟩
  refine ⟨i₀, ?_⟩
  rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
    hWcard, hA, Finset.card_pair (by simp)]

/-- **Theorem 4, MAV.** For `k ≥ 2` there is an MAV committee for `(mavProfile k, k)`, and no
MAV committee provides justified representation. -/
theorem mavProfile_isMAVCommittee_not_providesJR {k : ℕ} (hk : 2 ≤ k) :
    (∃ W, IsMAVCommittee (mavProfile k) k W) ∧
      ∀ W, IsMAVCommittee (mavProfile k) k W → ¬ ProvidesJR (mavProfile k) k W := by
  have hkpos : 0 < k := by omega
  have hC : k ≤ Fintype.card (Option (Fin k ⊕ Fin k)) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  have hne : (Finset.powersetCard k
      (Finset.univ : Finset (Option (Fin k ⊕ Fin k)))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by rwa [Finset.card_univ])
  obtain ⟨W0, hW0mem, hW0min⟩ :=
    Finset.exists_min_image (Finset.powersetCard k
      (Finset.univ : Finset (Option (Fin k ⊕ Fin k))))
      (mavScore (mavProfile k)) hne
  have hW0card : W0.card = k := (Finset.mem_powersetCard.mp hW0mem).2
  have hMAV0 : IsMAVCommittee (mavProfile k) k W0 :=
    ⟨hW0card, fun W' hW' => hW0min W' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ W', hW'⟩)⟩
  refine ⟨⟨W0, hMAV0⟩, fun W hW => ?_⟩
  obtain ⟨hWcard, hWopt⟩ := hW
  have hWle : mavScore (mavProfile k) W ≤ k + 1 :=
    (hWopt (mavX k) mavX_card).trans_eq (mavScore_X hk)
  have hnone_nmem : (none : Option (Fin k ⊕ Fin k)) ∉ W := by
    intro hcon
    obtain ⟨i₀, hi₀⟩ := exists_dist_ge_of_mem_none hk W hWcard hcon
    have hle := Finset.le_sup (s := (Finset.univ : Finset (Fin k ⊕ Fin k)))
      (f := fun i => ((W \ mavProfile k i).card + (mavProfile k i \ W).card))
      (Finset.mem_univ (.inl i₀))
    unfold mavScore at hWle hle
    omega
  have hn : Fintype.card (Fin k ⊕ Fin k) = k + k := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hNcard : (Finset.univ.map Function.Embedding.inr :
      Finset (Fin k ⊕ Fin k)).card = k := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hthresh : Fintype.card (Fin k ⊕ Fin k) ≤
      k * (Finset.univ.map Function.Embedding.inr : Finset (Fin k ⊕ Fin k)).card := by
    rw [hn, hNcard]
    have h : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
    omega
  intro hJR
  unfold ProvidesJR at hJR
  apply hJR
  refine ⟨Finset.univ.map Function.Embedding.inr, hthresh, ⟨none, ?_⟩, ?_⟩
  · intro i hi
    rw [Finset.mem_map] at hi
    obtain ⟨j, -, rfl⟩ := hi
    exact Finset.mem_singleton_self none
  · intro i hi
    rw [Finset.mem_map] at hi
    obtain ⟨j, -, rfl⟩ := hi
    change Disjoint ({none} : Finset (Option (Fin k ⊕ Fin k))) W
    rw [Finset.disjoint_singleton_left]
    exact hnone_nmem

end Rules

/-! ### GreedyAV with ties broken toward the least candidate -/

section Deterministic

variable [Fintype C] [LinearOrder C]

/-- One GreedyAV round from `W`, breaking ties toward the least candidate: the first maximizer
of `s_W` in the increasing list of the candidates outside `W`, or `none` iff `W` contains every
candidate. -/
def greedyAVPick (A : V → Finset C) (W : Finset C) : Option C :=
  ((Finset.univ \ W).sort (· ≤ ·)).argmax (uncoveredSupport A W)

/-- GreedyAV with ties broken toward the least candidate, run for `j` iterations; once
every candidate is seated, further iterations leave the committee unchanged. -/
def greedyAV (A : V → Finset C) : ℕ → Finset C
  | 0 => ∅
  | j + 1 =>
    match greedyAVPick A (greedyAV A j) with
    | some c => insert c (greedyAV A j)
    | none => greedyAV A j

/-- For `k ≤ |C|`, least-candidate GreedyAV yields a `k`-round GreedyAV run. With
`IsGreedyAVRun.card_eq` and `IsGreedyAVRun.providesJR`, it outputs a committee of size `k`
that provides justified representation whenever there is at least one voter. -/
theorem isGreedyAVRun_greedyAV (A : V → Finset C) {k : ℕ} (hk : k ≤ Fintype.card C) :
    IsGreedyAVRun A k (greedyAV A k) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have hrun := ih (Nat.le_of_succ_le hk)
    have hlt : (greedyAV A k).card < (Finset.univ : Finset C).card := by
      rw [hrun.card_eq, Finset.card_univ]
      exact hk
    obtain ⟨c₀, hc₀⟩ := Finset.sdiff_nonempty_of_card_lt_card hlt
    have harg_ne : greedyAVPick A (greedyAV A k) ≠ none := by
      unfold greedyAVPick
      exact List.argmax_eq_none.not.mpr (List.ne_nil_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hc₀))
    obtain ⟨c, hceq⟩ := Option.ne_none_iff_exists.mp harg_ne
    rw [greedyAV, ← hceq]
    unfold greedyAVPick at hceq
    obtain ⟨hc, hmax, -⟩ := List.argmax_eq_some_iff.mp hceq.symm
    rw [Finset.mem_sort, Finset.mem_sdiff] at hc
    refine .step hrun ⟨hc.2, fun d hd => hmax d ?_⟩
    exact (Finset.mem_sort _).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hd⟩)

end Deterministic

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

end
