/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SortingByTranspositionsDefs
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Sorting by transpositions: the odd-cycle lower bound

A permutation `π` of `1, …, n` is framed by `π_0 = 0` and `π_{n+1} = n + 1` and written as the
list `[π_0, π_1, …, π_{n+1}]` (`WellFormed`). For `0 < i < j < k ≤ n + 1`, the transposition
`ρ(i, j, k)` exchanges the blocks `π_i … π_{j-1}` and `π_j … π_{k-1}` (`transposition`).
Leaving black edge `i` of the cycle graph through the gray edge at `π_{i-1}` leads to the black
edge at position `f(i) = pos(π_{i-1} + 1)` (`cycleSucc`). The alternating cycles are the cycles of
the permutation `f` of `{1, …, n + 1}` (`cycleOf`), and `c_odd(π)` counts those with an odd number
of black edges (`oddCycles`).

## Main result

* `add_one_le_two_mul_add_oddCycles`: if at most `m` transpositions sort `π`, then
  `n + 1 ≤ 2m + c_odd(π)` (Bafna–Pevzner 1998, Theorem 2.4).

## Proof

On the positions `0, …, n + 1`, with `0` fixed, `f` is `π⁻¹ ∘ r ∘ π ∘ r⁻¹`, where `r` is the
rotation `x ↦ x + 1` modulo `n + 2` and `π` maps positions to entries. The transposition
`ρ(i, j, k)` replaces `π` by `π ∘ s`, for `s` the map of positions that exchanges the two blocks,
and `r ∘ s = τ ∘ s ∘ r` for the three-cycle `τ` sending `i ↦ k ↦ j ↦ i`. So the new successor
permutation is conjugate to `f ∘ τ` and has as many odd cycles.

The cycles of `f ∘ τ` are those of its inverse `τ⁻¹ ∘ f⁻¹`, and `τ⁻¹` is a product of two swaps.
A swap joins two cycles or splits one (`MetaMathlibExt.sameCycle_setoid_swap_mul_of_not_sameCycle`,
`MetaMathlibExt.sameCycle_setoid_eq_swap_mul_sup`), so it adds two odd cycles only by splitting a
cycle into two odd ones. After the first swap has done so, the cycle through `j` is odd, and the
second swap would have to split an even cycle through `j`. Each transposition therefore adds at
most two odd cycles. The identity has `n + 1` odd cycles, its fixed points, and induction over the
sorting sequence gives the bound. Odd cycles are counted as a sum over elements, each element of
an odd cycle of length `ℓ` contributing `1 / ℓ`.

The definitions `cycleSucc`, `cycleOf` and `oddCycles` and the theorem keep the names they had in
`WantedExt.Biology.ComputationalBiology.TranspositionWanted`.

Sources: V. Bafna and P. A. Pevzner, "Sorting by transpositions", SIAM J. Discrete Math.
11(2):224-240, 1998, doi:10.1137/S089548019528280X, Theorem 2.4; A. Labarre, *Combinatorial
aspects of genome rearrangements and haplotype networks*, PhD thesis, Université libre de
Bruxelles, 2008, Theorem 3.1, <https://theses.hal.science/tel-00482196v1>.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

/-- The successor of black edge `i` in its alternating cycle: the position of `p_{i-1} + 1`. -/
def cycleSucc (p : List ℕ) (i : ℕ) : ℕ :=
  p.idxOf (p.getD (i - 1) 0 + 1)

open Classical in
/-- The black edges in the alternating cycle of black edge `i`, a subset of `{1, …, n + 1}`. -/
noncomputable def cycleOf (n : ℕ) (p : List ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n + 1)).filter fun j => ∃ t, (cycleSucc p)^[t] i = j

open Classical in
/-- `c_odd(p)`: the number of alternating cycles with an odd number of black edges, each counted
once at its least black edge. -/
noncomputable def oddCycles (n : ℕ) (p : List ℕ) : ℕ :=
  ((Finset.Icc 1 (n + 1)).filter fun i =>
    (∀ j ∈ cycleOf n p i, i ≤ j) ∧ Odd (cycleOf n p i).card).card

namespace CycleGraph

/-! ### Odd classes of a partition, as a sum over elements -/

section Weights

/-- Contribution of one member of a cycle to the odd-cycle count. -/
noncomputable def oddWeight (k : ℕ) : ℚ := if Odd k then 1 / (k : ℚ) else 0

/-- Indicator of odd cardinality, valued in the rationals. -/
def oddInd (k : ℕ) : ℚ := if Odd k then 1 else 0

private theorem mul_oddWeight (k : ℕ) : (k : ℚ) * oddWeight k = oddInd k := by
  unfold oddWeight oddInd
  split_ifs with h
  · have hk : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by rintro rfl; exact absurd h (by decide)
      exact_mod_cast this
    field_simp
  · simp

private theorem oddInd_nonneg (k : ℕ) : 0 ≤ oddInd k := by
  unfold oddInd; split_ifs <;> norm_num

private theorem oddInd_le_one (k : ℕ) : oddInd k ≤ 1 := by
  unfold oddInd; split_ifs <;> norm_num

/-- Joining two odd classes is the only way a join loses two odd cycles. -/
theorem oddInd_add (a b : ℕ) :
    oddInd a + oddInd b - oddInd (a + b) = if Odd a ∧ Odd b then 2 else 0 := by
  unfold oddInd
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · have h₁ : ¬ Odd a := Nat.not_odd_iff_even.2 ha
    have h₂ : ¬ Odd b := Nat.not_odd_iff_even.2 hb
    have h₃ : ¬ Odd (a + b) := Nat.not_odd_iff_even.2 (ha.add hb)
    simp only [h₁, h₂, h₃, false_and, ↓reduceIte]; norm_num
  · have h₁ : ¬ Odd a := Nat.not_odd_iff_even.2 ha
    have h₃ : Odd (a + b) := ha.add_odd hb
    simp only [h₁, hb, h₃, false_and, ↓reduceIte]; norm_num
  · have h₂ : ¬ Odd b := Nat.not_odd_iff_even.2 hb
    have h₃ : Odd (a + b) := ha.add_even hb
    simp only [ha, h₂, h₃, and_false, ↓reduceIte]; norm_num
  · have h₃ : ¬ Odd (a + b) := Nat.not_odd_iff_even.2 (ha.add_odd hb)
    simp only [ha, hb, h₃, and_self, ↓reduceIte]; norm_num

end Weights

section Classes

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α]

open Classical in
/-- The equivalence class of a point in a finite partition. -/
noncomputable def cls (s : Setoid α) (a : α) : Finset α := Finset.univ.filter (s a ·)

/-- The sum of the odd-cycle weights of all points. -/
noncomputable def oddMass (s : Setoid α) : ℚ := ∑ a, oddWeight (cls s a).card

/-- Membership in a point’s class is the defining equivalence relation. -/
theorem mem_cls {s : Setoid α} {a b : α} : b ∈ cls s a ↔ s a b := by
  classical
  simp [cls]

/-- Related points belong to the same class. -/
theorem cls_eq_of_rel {s : Setoid α} {a b : α} (h : s a b) : cls s b = cls s a := by
  ext c
  rw [mem_cls, mem_cls]
  exact ⟨fun hbc => s.trans' h hbc, fun hac => s.trans' (s.symm' h) hac⟩

-- The weights over one class add up to `1` for an odd class and to `0` for an even one.
private theorem sum_cls_oddWeight (s : Setoid α) (a : α) :
    ∑ b ∈ cls s a, oddWeight (cls s b).card = oddInd (cls s a).card := by
  rw [Finset.sum_congr rfl fun b hb => by rw [cls_eq_of_rel (mem_cls.1 hb)], Finset.sum_const,
    nsmul_eq_mul, mul_oddWeight]

variable [DecidableEq α]

/-- Joining two distinct classes replaces each by their union. -/
theorem cls_sup_swap_of_rel {s : Setoid α} {x y a : α} (h : ¬ s x y)
    (ha : s x a ∨ s y a) :
    cls (s ⊔ SameCycle.setoid (swap x y)) a = cls s x ∪ cls s y := by
  ext b
  rw [mem_cls, MetaMathlibExt.sup_sameCycle_setoid_swap_iff, Finset.mem_union, mem_cls, mem_cls]
  rcases ha with ha | ha
  · have hay : ¬ s a y := fun hay => h (s.trans' ha hay)
    constructor
    · rintro (hab | ⟨-, hyb⟩ | ⟨hay', -⟩)
      · exact Or.inl (s.trans' ha hab)
      · exact Or.inr hyb
      · exact absurd hay' hay
    · rintro (hxb | hyb)
      · exact Or.inl (s.trans' (s.symm' ha) hxb)
      · exact Or.inr (Or.inl ⟨s.symm' ha, hyb⟩)
  · have hax : ¬ s a x := fun hax => h (s.symm' (s.trans' ha hax))
    constructor
    · rintro (hab | ⟨hax', -⟩ | ⟨-, hxb⟩)
      · exact Or.inr (s.trans' ha hab)
      · exact absurd hax' hax
      · exact Or.inl hxb
    · rintro (hxb | hyb)
      · exact Or.inr (Or.inr ⟨s.symm' ha, hxb⟩)
      · exact Or.inl (s.trans' (s.symm' ha) hyb)

/-- Joining two classes leaves every other class unchanged. -/
theorem cls_sup_swap_of_not_rel {s : Setoid α} {x y a : α} (ha : ¬ (s x a ∨ s y a)) :
    cls (s ⊔ SameCycle.setoid (swap x y)) a = cls s a := by
  ext b
  rw [mem_cls, MetaMathlibExt.sup_sameCycle_setoid_swap_iff, mem_cls]
  constructor
  · rintro (hab | ⟨hax, -⟩ | ⟨hay, -⟩)
    · exact hab
    · exact absurd (Or.inl (s.symm' hax)) ha
    · exact absurd (Or.inr (s.symm' hay)) ha
  · exact Or.inl

/-- Balance the old and new odd-cycle weights across a join. -/
theorem oddMass_sup_swap {s : Setoid α} {x y : α} (h : ¬ s x y) :
    oddMass (s ⊔ SameCycle.setoid (swap x y)) + oddInd (cls s x).card +
        oddInd (cls s y).card =
      oddMass s + oddInd ((cls s x).card + (cls s y).card) := by
  classical
  set t := s ⊔ SameCycle.setoid (swap x y)
  set U := cls s x ∪ cls s y with hU
  have hdisj : Disjoint (cls s x) (cls s y) := by
    rw [Finset.disjoint_left]
    intro b hbx hby
    exact h (s.trans' (mem_cls.1 hbx) (s.symm' (mem_cls.1 hby)))
  have hcard : U.card = (cls s x).card + (cls s y).card := Finset.card_union_of_disjoint hdisj
  have hmemU : ∀ a, a ∈ U ↔ s x a ∨ s y a := fun a => by
    rw [hU, Finset.mem_union, mem_cls, mem_cls]
  unfold oddMass
  rw [← Finset.sum_add_sum_compl U,
    ← Finset.sum_add_sum_compl U (fun a => oddWeight (cls s a).card)]
  have hout : ∑ a ∈ Uᶜ, oddWeight (cls t a).card = ∑ a ∈ Uᶜ, oddWeight (cls s a).card := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_compl, hmemU] at ha
    rw [cls_sup_swap_of_not_rel ha]
  have hin : ∑ a ∈ U, oddWeight (cls t a).card = oddInd ((cls s x).card + (cls s y).card) := by
    rw [Finset.sum_congr rfl fun a ha => by rw [cls_sup_swap_of_rel h ((hmemU a).1 ha)],
      Finset.sum_const, nsmul_eq_mul, ← hU, hcard]
    push_cast
    rw [← Nat.cast_add, mul_oddWeight]
  have hin' : ∑ a ∈ U, oddWeight (cls s a).card =
      oddInd (cls s x).card + oddInd (cls s y).card := by
    rw [hU, Finset.sum_union hdisj, sum_cls_oddWeight, sum_cls_oddWeight]
  rw [hout, hin, hin']
  ring

end Classes

/-! ### Odd cycles after a swap and after a three-cycle -/

section Swaps

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

-- A join, `x` and `y` in different cycles: no odd cycle is added.
private theorem oddMass_swap_mul_of_not_sameCycle {σ : Perm α} {x y : α}
    (h : ¬ σ.SameCycle x y) :
    oddMass (SameCycle.setoid (swap x y * σ)) ≤ oddMass (SameCycle.setoid σ) := by
  have hm := oddMass_sup_swap (s := SameCycle.setoid σ) h
  rw [← MetaMathlibExt.sameCycle_setoid_swap_mul_of_not_sameCycle h] at hm
  have h2 := oddInd_add (cls (SameCycle.setoid σ) x).card (cls (SameCycle.setoid σ) y).card
  have h3 : (0 : ℚ) ≤ if Odd (cls (SameCycle.setoid σ) x).card ∧
      Odd (cls (SameCycle.setoid σ) y).card then 2 else 0 := by split_ifs <;> norm_num
  linarith

/-- A swap within one cycle cuts it into two disjoint cycles, gaining two odd cycles when both
pieces are odd. -/
theorem oddMass_swap_mul_of_sameCycle {σ : Perm α} {x y : α} (hxy : x ≠ y)
    (h : σ.SameCycle x y) :
    oddMass (SameCycle.setoid (swap x y * σ)) = oddMass (SameCycle.setoid σ) +
        (if Odd (cls (SameCycle.setoid (swap x y * σ)) x).card ∧
          Odd (cls (SameCycle.setoid (swap x y * σ)) y).card then 2 else 0) ∧
      cls (SameCycle.setoid σ) y =
        cls (SameCycle.setoid (swap x y * σ)) x ∪ cls (SameCycle.setoid (swap x y * σ)) y ∧
      Disjoint (cls (SameCycle.setoid (swap x y * σ)) x)
        (cls (SameCycle.setoid (swap x y * σ)) y) := by
  set τ := swap x y * σ
  have hτ : ¬ τ.SameCycle x y := fun hτ => (MetaMathlibExt.sameCycle_swap_mul_iff hxy).1 hτ h
  have hm := oddMass_sup_swap (s := SameCycle.setoid τ) hτ
  have hσ := MetaMathlibExt.sameCycle_setoid_eq_swap_mul_sup h
  rw [← hσ] at hm
  have h2 := oddInd_add (cls (SameCycle.setoid τ) x).card (cls (SameCycle.setoid τ) y).card
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hσ]
    exact cls_sup_swap_of_rel hτ (Or.inr (SameCycle.refl τ y))
  · rw [Finset.disjoint_left]
    intro b hbx hby
    exact hτ ((mem_cls.1 hbx).trans (mem_cls.1 hby).symm)

-- A swap adds at most two odd cycles, and only when the new cycle of `x` is odd.
private theorem oddMass_swap_mul_le_new {σ : Perm α} {x y : α} (hxy : x ≠ y) :
    oddMass (SameCycle.setoid (swap x y * σ)) ≤ oddMass (SameCycle.setoid σ) +
      2 * oddInd (cls (SameCycle.setoid (swap x y * σ)) x).card := by
  have h0 := oddInd_nonneg (cls (SameCycle.setoid (swap x y * σ)) x).card
  by_cases h : σ.SameCycle x y
  · obtain ⟨h1, -, -⟩ := oddMass_swap_mul_of_sameCycle hxy h
    rw [h1]
    split_ifs with h2
    · unfold oddInd; simp only [h2.1, ↓reduceIte]; norm_num
    · linarith
  · have := oddMass_swap_mul_of_not_sameCycle h
    linarith

-- A swap adds at most two odd cycles, and only when the old cycle of `y` is even.
private theorem oddMass_swap_mul_le_old {σ : Perm α} {x y : α} (hxy : x ≠ y) :
    oddMass (SameCycle.setoid (swap x y * σ)) ≤ oddMass (SameCycle.setoid σ) +
      2 * (1 - oddInd (cls (SameCycle.setoid σ) y).card) := by
  have h0 := oddInd_le_one (cls (SameCycle.setoid σ) y).card
  by_cases h : σ.SameCycle x y
  · obtain ⟨h1, h2, h3⟩ := oddMass_swap_mul_of_sameCycle hxy h
    rw [h1]
    split_ifs with h4
    · rw [h2, Finset.card_union_of_disjoint h3]
      have : ¬ Odd ((cls (SameCycle.setoid (swap x y * σ)) x).card +
          (cls (SameCycle.setoid (swap x y * σ)) y).card) :=
        Nat.not_odd_iff_even.2 (h4.1.add_odd h4.2)
      unfold oddInd; simp only [this, ↓reduceIte]; norm_num
    · linarith
  · have := oddMass_swap_mul_of_not_sameCycle h
    linarith

-- A three-cycle, as a product of two swaps, adds at most two odd cycles.
private theorem oddMass_swap_mul_swap_mul_le (σ : Perm α) {u v w : α} (huv : u ≠ v)
    (hvw : v ≠ w) :
    oddMass (SameCycle.setoid (swap u v * (swap v w * σ))) ≤
      oddMass (SameCycle.setoid σ) + 2 := by
  have h1 := oddMass_swap_mul_le_new (σ := σ) hvw
  have h2 := oddMass_swap_mul_le_old (σ := swap v w * σ) huv
  linarith

omit [DecidableEq α] in
/-- Reversing every cycle preserves the odd mass. -/
theorem oddMass_inv (σ : Perm α) :
    oddMass (SameCycle.setoid σ⁻¹) = oddMass (SameCycle.setoid σ) := by
  rw [MetaMathlibExt.sameCycle_setoid_inv]

omit [DecidableEq α] in
/-- Relabeling a permutation preserves its odd mass. -/
theorem oddMass_conj (h s : Perm α) :
    oddMass (SameCycle.setoid (s⁻¹ * h * s)) = oddMass (SameCycle.setoid h) := by
  classical
  have hcls : ∀ a, (cls (SameCycle.setoid (s⁻¹ * h * s)) a).card =
      (cls (SameCycle.setoid h) (s a)).card := by
    intro a
    refine Finset.card_bij (fun b _ => s b) ?_ ?_ ?_
    · intro b hb
      rw [mem_cls] at hb ⊢
      change (s⁻¹ * h * s).SameCycle a b at hb
      change h.SameCycle (s a) (s b)
      have := (sameCycle_conj (g := s⁻¹) (f := h) (x := a) (y := b)).1 (by simpa using hb)
      simpa using this
    · intro b₁ _ b₂ _ he
      exact s.injective he
    · intro c hc
      refine ⟨s⁻¹ c, ?_, by simp⟩
      rw [mem_cls] at hc ⊢
      change h.SameCycle (s a) c at hc
      change (s⁻¹ * h * s).SameCycle a (s⁻¹ c)
      have : SameCycle (s⁻¹ * h * s⁻¹⁻¹) a (s⁻¹ c) :=
        (sameCycle_conj (g := s⁻¹) (f := h)).2 (by simpa using hc)
      simpa using this
  unfold oddMass
  simp only [hcls]
  exact Equiv.sum_comp s (fun c => oddWeight (cls (SameCycle.setoid h) c).card)

omit [DecidableEq α] in
/-- Every point of the identity is an odd cycle. -/
theorem oddMass_one : oddMass (SameCycle.setoid (1 : Perm α)) = Fintype.card α := by
  classical
  have : ∀ a : α, (cls (SameCycle.setoid (1 : Perm α)) a).card = 1 := by
    intro a
    rw [Finset.card_eq_one]
    exact ⟨a, Finset.ext fun b => by
      rw [mem_cls, Finset.mem_singleton]
      exact (sameCycle_one.trans eq_comm)⟩
  unfold oddMass
  simp [this, oddWeight]

end Swaps

/-! ### Counting at the least element -/

/-- Summing cycle weights equals counting odd classes at their least representatives. -/
theorem sum_oddWeight_eq {S : Finset ℕ} {O : ℕ → Finset ℕ} (h1 : ∀ i ∈ S, i ∈ O i)
    (h2 : ∀ i ∈ S, O i ⊆ S) (h3 : ∀ i ∈ S, ∀ j ∈ O i, O j = O i) :
    ∑ i ∈ S, oddWeight (O i).card =
      ((S.filter fun i => (∀ j ∈ O i, i ≤ j) ∧ Odd (O i).card).card : ℚ) := by
  classical
  set R := S.filter fun i => ∀ j ∈ O i, i ≤ j with hR
  -- Each class meets `R` exactly at its least element.
  have hone : ∀ i (hi : i ∈ S), R.filter (· ∈ O i) = {(O i).min' ⟨i, h1 i hi⟩} := by
    intro i hi
    set m := (O i).min' ⟨i, h1 i hi⟩
    have hm : m ∈ O i := Finset.min'_mem _ _
    ext j
    simp only [Finset.mem_filter, hR, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hjmin⟩, hj⟩
      have hOj : O j = O i := h3 i hi j hj
      have h₁ : j ≤ m := hjmin m (hOj ▸ hm)
      have h₂ : m ≤ j := Finset.min'_le _ _ hj
      omega
    · rintro rfl
      refine ⟨⟨h2 i hi hm, fun k hk => ?_⟩, hm⟩
      rw [h3 i hi m hm] at hk
      exact Finset.min'_le _ _ hk
  have hsymm : ∀ i ∈ S, ∀ j ∈ S, j ∈ O i ↔ i ∈ O j := by
    intro i hi j hj
    constructor
    · intro hji; rw [h3 i hi j hji]; exact h1 i hi
    · intro hij; rw [h3 j hj i hij]; exact h1 j hj
  calc ∑ i ∈ S, oddWeight (O i).card
      = ∑ i ∈ S, ∑ j ∈ R, if j ∈ O i then oddWeight (O i).card else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_filter, hone i hi, Finset.sum_singleton]
    _ = ∑ j ∈ R, ∑ i ∈ S, if j ∈ O i then oddWeight (O i).card else 0 := Finset.sum_comm
    _ = ∑ j ∈ R, ∑ i ∈ O j, oddWeight (O j).card := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjS : j ∈ S := (Finset.mem_filter.1 hj).1
        rw [← Finset.sum_filter]
        have hfil : S.filter (fun i => j ∈ O i) = O j := by
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hiS, hji⟩; exact (hsymm i hiS j hjS).1 hji
          · intro hij; exact ⟨h2 j hjS hij, (hsymm i (h2 j hjS hij) j hjS).2 hij⟩
        rw [hfil]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h3 j hjS i hi]
    _ = ∑ j ∈ R, oddInd (O j).card := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_oddWeight]
    _ = ((S.filter fun i => (∀ j ∈ O i, i ≤ j) ∧ Odd (O i).card).card : ℚ) := by
        rw [← Finset.filter_filter, ← hR, Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold oddInd
        split_ifs <;> simp

/-! ### The successor permutation of a framed permutation -/

section Framed

open Equiv

/-- A permutation of the specified length with both framing entries fixed. -/
structure Framed (n : ℕ) (q : List ℕ) : Prop where
  /-- Length including both framing entries. -/
  length_eq : q.length = n + 2
  /-- The list is a permutation of the consecutive values. -/
  perm : q.Perm (List.range (n + 2))
  /-- The left framing entry is fixed. -/
  head : q.getD 0 0 = 0
  /-- The right framing entry is fixed. -/
  last : q.getD (n + 1) 0 = n + 1

variable {n : ℕ} {q : List ℕ}

/-- Extract the framed list invariants from a well-formed decision instance. -/
theorem Framed.of_wellFormed {m : ℕ} (hlen : q.length = n + 2)
    (hq : WellFormed (q, m)) : Framed n q := by
  obtain ⟨-, hperm, h0, hlast⟩ := hq
  refine ⟨hlen, ?_, h0, ?_⟩
  · simpa [hlen] using hperm
  · simpa [hlen] using hlast

/-- No entry occurs twice in a framed permutation. -/
theorem Framed.nodup (h : Framed n q) : q.Nodup := h.perm.nodup_iff.2 List.nodup_range

/-- Each entry is a value in the framed interval. -/
theorem Framed.getElem_lt (h : Framed n q) {i : ℕ} (hi : i < q.length) : q[i] < n + 2 :=
  List.mem_range.1 (h.perm.subset (List.getElem_mem hi))

/-- The left framing entry is zero. -/
theorem Framed.getElem_zero (h : Framed n q) :
    q[0]'(by rw [h.length_eq]; omega) = 0 := by
  have := h.head
  rwa [List.getD_eq_getElem _ _ (by rw [h.length_eq]; omega)] at this

/-- The right framing entry is the largest value. -/
theorem Framed.getElem_last (h : Framed n q) :
    q[n + 1]'(by rw [h.length_eq]; omega) = n + 1 := by
  have := h.last
  rwa [List.getD_eq_getElem _ _ (by rw [h.length_eq]; omega)] at this

/-- The bijection from positions to entries of a framed list. -/
noncomputable def Framed.toPerm (h : Framed n q) : Perm (Fin (n + 2)) :=
  Equiv.ofBijective (fun i => ⟨q[i.1]'(by rw [h.length_eq]; exact i.2), h.getElem_lt _⟩)
    (Finite.injective_iff_bijective.1 fun i j hij => Fin.ext
      ((h.nodup.getElem_inj_iff).1 (congrArg Fin.val hij)))

/-- Evaluating the position permutation reads the corresponding list entry. -/
theorem Framed.toPerm_apply_val (h : Framed n q) (i : Fin (n + 2)) :
    (h.toPerm i).1 = q[i.1]'(by rw [h.length_eq]; exact i.2) := rfl

private theorem Framed.toPerm_inv_val (h : Framed n q) (v : Fin (n + 2)) :
    (h.toPerm⁻¹ v).1 = q.idxOf v.1 := by
  have hlt : q.idxOf v.1 < n + 2 := by
    have := List.idxOf_lt_length_iff.2 (h.perm.mem_iff.2 (List.mem_range.2 v.2))
    rwa [h.length_eq] at this
  have : h.toPerm⁻¹ v = ⟨q.idxOf v.1, hlt⟩ := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    ext
    rw [h.toPerm_apply_val]
    exact (List.getElem_idxOf (by rw [h.length_eq]; exact hlt)).symm
  rw [this]

private theorem finRotate_val (i : Fin (n + 2)) :
    (finRotate (n + 2) i).1 = if i.1 = n + 1 then 0 else i.1 + 1 := by
  change ((finRotate (n + 1).succ) i).1 = _
  rw [coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last]

/-- The permutation of black edges, extended by a fixed point at zero. -/
noncomputable def Framed.cyc (h : Framed n q) : Perm (Fin (n + 2)) :=
  h.toPerm⁻¹ * finRotate (n + 2) * h.toPerm * (finRotate (n + 2))⁻¹

/-- The extended alternating successor fixes the auxiliary position zero. -/
theorem Framed.cyc_apply_zero (h : Framed n q) : h.cyc 0 = 0 := by
  have h1 : (finRotate (n + 2))⁻¹ 0 = Fin.last (n + 1) := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (finRotate_last (n := n + 1)).symm
  have h2 : h.toPerm (Fin.last (n + 1)) = Fin.last (n + 1) :=
    Fin.ext (by rw [h.toPerm_apply_val]; exact h.getElem_last)
  have h3 : h.toPerm⁻¹ 0 = 0 := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact Fin.ext (by rw [h.toPerm_apply_val]; exact h.getElem_zero.symm)
  simp only [Framed.cyc, Perm.mul_apply, h1, h2]
  rw [show finRotate (n + 2) (Fin.last (n + 1)) = 0 from finRotate_last (n := n + 1), h3]

/-- On nonzero positions the permutation computes the black-edge successor. -/
theorem Framed.cyc_apply_val (h : Framed n q) {k : Fin (n + 2)} (hk : k ≠ 0) :
    (h.cyc k).1 = cycleSucc q k.1 := by
  have hk1 : 1 ≤ k.1 := by
    rcases Nat.eq_zero_or_pos k.1 with h0 | h0
    · exact absurd (Fin.ext h0) hk
    · exact h0
  have hk2 := k.2
  set j : Fin (n + 2) := ⟨k.1 - 1, by omega⟩ with hj
  have h1 : (finRotate (n + 2))⁻¹ k = j := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    ext
    rw [finRotate_val]
    simp only [hj]
    split_ifs <;> omega
  have hne : q[k.1 - 1]'(by rw [h.length_eq]; omega) ≠ n + 1 := by
    intro he
    rw [← h.getElem_last] at he
    have := (h.nodup.getElem_inj_iff).1 he
    omega
  simp only [Framed.cyc, Perm.mul_apply, h1]
  rw [h.toPerm_inv_val, finRotate_val, h.toPerm_apply_val]
  simp only [hj, hne, ↓reduceIte]
  rw [cycleSucc, List.getD_eq_getElem _ _ (by rw [h.length_eq]; omega)]

private theorem Framed.cyc_pow_apply (h : Framed n q) {k : Fin (n + 2)} (hk : k ≠ 0) (t : ℕ) :
    (h.cyc ^ t) k ≠ 0 ∧ ((h.cyc ^ t) k).1 = (cycleSucc q)^[t] k.1 := by
  induction t with
  | zero => exact ⟨hk, rfl⟩
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', ← ih.2]
    exact ⟨fun h0 => ih.1 (h.cyc.injective (h0.trans h.cyc_apply_zero.symm)),
      h.cyc_apply_val ih.1⟩

/-- An alternating cycle is the image of a successor orbit under the natural-number indexing. -/
theorem Framed.cycleOf_eq_map (h : Framed n q) {k : Fin (n + 2)} (hk : k ≠ 0) :
    cycleOf n q k.1 = (cls (Perm.SameCycle.setoid h.cyc) k).map Fin.valEmbedding := by
  classical
  ext j
  simp only [cycleOf, Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Fin.valEmbedding_apply,
    mem_cls]
  constructor
  · rintro ⟨-, t, rfl⟩
    exact ⟨(h.cyc ^ t) k, ⟨t, by simp⟩, (h.cyc_pow_apply hk t).2⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨t, ht⟩ := Perm.SameCycle.exists_nat_pow_eq (show h.cyc.SameCycle k b from hb)
    have := h.cyc_pow_apply hk t
    rw [ht] at this
    have hb0 : b.1 ≠ 0 := fun h0 => this.1 (Fin.ext h0)
    have hb2 := b.2
    exact ⟨⟨by omega, by omega⟩, t, this.2.symm⟩

private theorem cycleOf_self {i : ℕ} (hi : i ∈ Finset.Icc 1 (n + 1)) : i ∈ cycleOf n q i := by
  classical
  simp only [cycleOf, Finset.mem_filter]
  exact ⟨hi, 0, rfl⟩

private theorem cycleOf_subset (i : ℕ) : cycleOf n q i ⊆ Finset.Icc 1 (n + 1) := by
  classical
  exact Finset.filter_subset _ _

private theorem Framed.cycleOf_eq_of_mem (h : Framed n q) {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 (n + 1)) (hj : j ∈ cycleOf n q i) :
    cycleOf n q j = cycleOf n q i := by
  have hi' := Finset.mem_Icc.1 hi
  have hjS := Finset.mem_Icc.1 (cycleOf_subset i hj)
  have e1 := h.cycleOf_eq_map (k := ⟨i, by omega⟩) (fun h0 => by
    have := congrArg Fin.val h0; simp at this; omega)
  have e2 := h.cycleOf_eq_map (k := ⟨j, by omega⟩) (fun h0 => by
    have := congrArg Fin.val h0; simp at this; omega)
  rw [e1] at hj
  obtain ⟨b, hb, hbj⟩ := Finset.mem_map.1 hj
  have hbkj : b = ⟨j, by omega⟩ := Fin.ext hbj
  rw [hbkj] at hb
  rw [e2, e1, cls_eq_of_rel (mem_cls.1 hb)]

/-- The extended successor adds exactly one fixed point to the odd-cycle count. -/
theorem Framed.oddCycles_add_one (h : Framed n q) :
    (oddCycles n q : ℚ) + 1 = oddMass (Perm.SameCycle.setoid h.cyc) := by
  classical
  have hcls0 : (cls (Perm.SameCycle.setoid h.cyc) 0).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext b
    rw [mem_cls, Finset.mem_singleton]
    constructor
    · intro hb
      exact (Perm.SameCycle.eq_of_left (show h.cyc.SameCycle 0 b from hb)
        h.cyc_apply_zero).symm
    · rintro rfl
      exact Perm.SameCycle.refl _ _
  have hcount : ∑ i ∈ Finset.Icc 1 (n + 1), oddWeight (cycleOf n q i).card =
      (oddCycles n q : ℚ) := by
    rw [sum_oddWeight_eq (fun i hi => cycleOf_self hi) (fun i _ => cycleOf_subset i)
      (fun i hi j hj => h.cycleOf_eq_of_mem hi hj)]
    unfold oddCycles
    rfl
  have hset : (Finset.univ.erase (0 : Fin (n + 2))).map Fin.valEmbedding =
      Finset.Icc 1 (n + 1) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Fin.valEmbedding_apply, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha0 : a.1 ≠ 0 := fun h0 => ha (Fin.ext h0)
      have := a.2
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨i, by omega⟩, fun h0 => by have := congrArg Fin.val h0; simp at this; omega, rfl⟩
  have hsum : ∑ a ∈ Finset.univ.erase (0 : Fin (n + 2)),
      oddWeight (cls (Perm.SameCycle.setoid h.cyc) a).card =
      ∑ i ∈ Finset.Icc 1 (n + 1), oddWeight (cycleOf n q i).card := by
    rw [← hset, Finset.sum_map]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Fin.valEmbedding_apply, h.cycleOf_eq_map (Finset.ne_of_mem_erase ha), Finset.card_map]
  unfold oddMass
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hcls0, hsum, hcount]
  simp [oddWeight]
  ring

private theorem framed_range (n : ℕ) : Framed n (List.range (n + 2)) :=
  ⟨List.length_range, List.Perm.refl _, by simp, by simp⟩

-- The identity has `n + 1` odd cycles.
private theorem oddCycles_range (n : ℕ) : oddCycles n (List.range (n + 2)) = n + 1 := by
  have hperm : (framed_range n).toPerm = 1 := by
    ext i
    rw [Framed.toPerm_apply_val]
    simp
  have hcyc : (framed_range n).cyc = 1 := by simp [Framed.cyc, hperm]
  have h := (framed_range n).oddCycles_add_one
  rw [hcyc, oddMass_one, Fintype.card_fin] at h
  have : (oddCycles n (List.range (n + 2)) : ℚ) = n + 1 := by push_cast at h; linarith
  exact_mod_cast this

end Framed

/-! ### One transposition -/

section Transposition

open Equiv

variable {n a b c : ℕ} {q : List ℕ}

/-- Old position of the entry at a given position after a block exchange. -/
def shiftPos (a b c i : ℕ) : ℕ :=
  if i < a then i else if i < a + (c - b) then i + b - a else if i < c then i + b - c else i

/-- New position of the entry originally at the given position. -/
def shiftPosInv (a b c j : ℕ) : ℕ :=
  if j < a then j else if j < b then j + (c - b) else if j < c then j + a - b else j

/-- Exchanging adjacent blocks preserves the length of a list. -/
theorem length_transposition {l : List ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ l.length) : (transposition l a b c).length = l.length := by
  simp only [transposition, List.length_append, List.length_take, List.length_drop]
  omega

/-- Read an entry of the exchanged list at its old position. -/
theorem getElem_transposition {l : List ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ l.length) {i : ℕ} (hi : i < (transposition l a b c).length) :
    (transposition l a b c)[i] = l[shiftPos a b c i]'(by
      rw [length_transposition hab hbc hc] at hi; unfold shiftPos; split_ifs <;> omega) := by
  have hi' := hi
  rw [length_transposition hab hbc hc] at hi'
  simp only [transposition, List.getElem_append, List.length_append, List.length_take,
    List.length_drop, List.getElem_take, List.getElem_drop]
  unfold shiftPos
  split_ifs <;> first | omega | (congr 1; omega)

/-- Exchanging two adjacent blocks permutes the entries. -/
theorem perm_transposition {l : List ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (transposition l a b c).Perm l := by
  have hl : l = l.take a ++
      ((l.drop a).take (b - a) ++ ((l.drop b).take (c - b) ++ l.drop c)) := by
    conv_lhs => rw [← List.take_append_drop a l]
    congr 1
    conv_lhs => rw [← List.take_append_drop (b - a) (l.drop a)]
    congr 1
    rw [List.drop_drop, show a + (b - a) = b by omega]
    conv_lhs => rw [← List.take_append_drop (c - b) (l.drop b)]
    rw [List.drop_drop, show b + (c - b) = c by omega]
  conv_rhs => rw [hl]
  simp only [transposition, List.append_assoc]
  refine List.Perm.append_left _ ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

/-- The permutation of positions induced by exchanging two adjacent blocks. -/
def shiftPerm (n a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c ≤ n + 1) :
    Perm (Fin (n + 2)) where
  toFun i := ⟨shiftPos a b c i.1, by have := i.2; unfold shiftPos; split_ifs <;> omega⟩
  invFun j := ⟨shiftPosInv a b c j.1, by have := j.2; unfold shiftPosInv; split_ifs <;> omega⟩
  left_inv i := Fin.ext (by simp only; unfold shiftPos shiftPosInv; split_ifs <;> omega)
  right_inv j := Fin.ext (by simp only; unfold shiftPos shiftPosInv; split_ifs <;> omega)

private theorem shiftPerm_val (hab : a < b) (hbc : b < c) (hc : c ≤ n + 1) (i : Fin (n + 2)) :
    (shiftPerm n a b c hab hbc hc i).1 = shiftPos a b c i.1 := rfl

-- The three-cycle `b ↦ a ↦ c ↦ b` of positions.
private theorem swap_swap_val (hab : a < b) (hbc : b < c) (hc : c ≤ n + 1) (x : Fin (n + 2)) :
    (swap (⟨b, by omega⟩ : Fin (n + 2)) ⟨c, by omega⟩
      (swap (⟨a, by omega⟩ : Fin (n + 2)) ⟨b, by omega⟩ x)).1 =
      if x.1 = a then c else if x.1 = b then a else if x.1 = c then b else x.1 := by
  simp only [swap_apply_def, Fin.ext_iff]
  split_ifs <;> dsimp only at * <;> omega

-- The entry after position `i - 1` of the new list, on numbers.
private theorem shiftPos_succ (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c ≤ n + 1)
    {i : ℕ} (hi : i < n + 2) :
    (if shiftPos a b c i = n + 1 then 0 else shiftPos a b c i + 1) =
      let v := shiftPos a b c (if i = n + 1 then 0 else i + 1)
      if v = a then c else if v = b then a else if v = c then b else v := by
  by_cases hi1 : i = n + 1
  · subst hi1
    simp only [shiftPos, ↓reduceIte]
    split_ifs <;> omega
  · simp only [hi1, ↓reduceIte]
    unfold shiftPos
    by_cases h1 : i + 1 < a
    · simp only [show i < a by omega, h1, ↓reduceIte]; split_ifs <;> omega
    by_cases h2 : i + 1 = a
    · simp only [show i < a by omega, show ¬ i + 1 < a by omega, ↓reduceIte]
      split_ifs <;> omega
    by_cases h3 : i + 1 < a + (c - b)
    · simp only [show ¬ i < a by omega, show i < a + (c - b) by omega,
        show ¬ i + 1 < a by omega, h3, ↓reduceIte]
      split_ifs <;> omega
    by_cases h4 : i + 1 = a + (c - b)
    · simp only [show ¬ i < a by omega, show i < a + (c - b) by omega,
        show ¬ i + 1 < a by omega, h3, ↓reduceIte]
      split_ifs <;> omega
    by_cases h5 : i + 1 < c
    · simp only [show ¬ i < a by omega, show ¬ i < a + (c - b) by omega, show i < c by omega,
        show ¬ i + 1 < a by omega, h3, h5, ↓reduceIte]
      split_ifs <;> omega
    by_cases h6 : i + 1 = c
    · simp only [show ¬ i < a by omega, show ¬ i < a + (c - b) by omega, show i < c by omega,
        show ¬ i + 1 < a by omega, h3, h5, ↓reduceIte]
      split_ifs <;> omega
    · simp only [show ¬ i < a by omega, show ¬ i < a + (c - b) by omega,
        show ¬ i < c by omega, show ¬ i + 1 < a by omega, h3, h5, ↓reduceIte]
      split_ifs <;> omega

-- `r ∘ s = τ ∘ s ∘ r`: the rotation moves the exchange map to the three-cycle.
private theorem finRotate_mul_shiftPerm (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : c ≤ n + 1) :
    finRotate (n + 2) * shiftPerm n a b c hab hbc hc =
      swap (⟨b, by omega⟩ : Fin (n + 2)) ⟨c, by omega⟩ *
        swap (⟨a, by omega⟩ : Fin (n + 2)) ⟨b, by omega⟩ *
        shiftPerm n a b c hab hbc hc * finRotate (n + 2) := by
  refine Equiv.ext fun i => Fin.ext ?_
  have key := shiftPos_succ ha hab hbc hc i.2
  simp only [Perm.mul_apply]
  rw [finRotate_val, shiftPerm_val, swap_swap_val hab hbc hc, shiftPerm_val, finRotate_val]
  exact key

/-- A legal cut preserves the framing and permutation invariants. -/
theorem Framed.after (h : Framed n q) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : c ≤ n + 1) : Framed n (transposition q a b c) := by
  have hc' : c ≤ q.length := by rw [h.length_eq]; omega
  have hlen := length_transposition hab.le hbc.le hc'
  refine ⟨hlen.trans h.length_eq, (perm_transposition hab.le hbc.le).trans h.perm, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by rw [hlen, h.length_eq]; omega),
      getElem_transposition hab.le hbc.le hc']
    simp only [shiftPos, show 0 < a from ha, ↓reduceIte]
    exact h.getElem_zero
  · rw [List.getD_eq_getElem _ _ (by rw [hlen, h.length_eq]; omega),
      getElem_transposition hab.le hbc.le hc']
    simp only [shiftPos, show ¬ n + 1 < a by omega, show ¬ n + 1 < a + (c - b) by omega,
      show ¬ n + 1 < c by omega, ↓reduceIte]
    exact h.getElem_last

/-- After a legal cut the alternating successor is a three-cycle update conjugated by the position
permutation. -/
theorem Framed.cyc_transposition (h : Framed n q) (h' : Framed n (transposition q a b c))
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c ≤ n + 1) :
    h'.cyc = (shiftPerm n a b c hab hbc hc)⁻¹ * (h.cyc *
      (swap (⟨b, by omega⟩ : Fin (n + 2)) ⟨c, by omega⟩ *
        swap (⟨a, by omega⟩ : Fin (n + 2)) ⟨b, by omega⟩)) * shiftPerm n a b c hab hbc hc := by
  have hc' : c ≤ q.length := by rw [h.length_eq]; omega
  set s := shiftPerm n a b c hab hbc hc
  set τ := swap (⟨b, by omega⟩ : Fin (n + 2)) ⟨c, by omega⟩ *
    swap (⟨a, by omega⟩ : Fin (n + 2)) ⟨b, by omega⟩
  set r := finRotate (n + 2)
  have hperm : h'.toPerm = h.toPerm * s := by
    refine Equiv.ext fun i => Fin.ext ?_
    rw [Perm.mul_apply, h'.toPerm_apply_val, h.toPerm_apply_val,
      getElem_transposition hab.le hbc.le hc']
    rfl
  have hrot : r * s = τ * s * r := finRotate_mul_shiftPerm ha hab hbc hc
  have key : s * r⁻¹ = r⁻¹ * τ * s := by
    calc s * r⁻¹ = r⁻¹ * (r * s) * r⁻¹ := by group
      _ = r⁻¹ * (τ * s * r) * r⁻¹ := by rw [hrot]
      _ = r⁻¹ * τ * s := by group
  unfold Framed.cyc
  rw [hperm]
  calc (h.toPerm * s)⁻¹ * r * (h.toPerm * s) * r⁻¹
      = s⁻¹ * h.toPerm⁻¹ * r * h.toPerm * (s * r⁻¹) := by group
    _ = s⁻¹ * h.toPerm⁻¹ * r * h.toPerm * (r⁻¹ * τ * s) := by rw [key]
    _ = s⁻¹ * (h.toPerm⁻¹ * r * h.toPerm * r⁻¹ * τ) * s := by group

-- **A transposition adds at most two odd cycles.**
private theorem oddCycles_transposition_le (h : Framed n q) (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hc : c ≤ n + 1) :
    oddCycles n (transposition q a b c) ≤ oddCycles n q + 2 := by
  have h' := h.after ha hab hbc hc
  have e1 := h'.oddCycles_add_one
  have e2 := h.oddCycles_add_one
  rw [h.cyc_transposition h' ha hab hbc hc, oddMass_conj, ← oddMass_inv, mul_inv_rev,
    mul_inv_rev, swap_inv, swap_inv, mul_assoc] at e1
  have hle := oddMass_swap_mul_swap_mul_le h.cyc⁻¹
    (u := (⟨a, by omega⟩ : Fin (n + 2))) (v := ⟨b, by omega⟩) (w := ⟨c, by omega⟩)
    (fun he => by have := congrArg Fin.val he; simp at this; omega)
    (fun he => by have := congrArg Fin.val he; simp at this; omega)
  rw [oddMass_inv] at hle
  have : (oddCycles n (transposition q a b c) : ℚ) ≤ oddCycles n q + 2 := by linarith
  exact_mod_cast this

-- Induction over the sorting sequence.
private theorem add_one_le_of_foldl (n : ℕ) : ∀ (ops : List (ℕ × ℕ × ℕ)) (q : List ℕ),
    Framed n q → (∀ o ∈ ops, 0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤ n + 1) →
    ops.foldl (fun l o => transposition l o.1 o.2.1 o.2.2) q = List.range (n + 2) →
    n + 1 ≤ 2 * ops.length + oddCycles n q
  | [], q, _, _, hfold => by
    simp only [List.foldl_nil] at hfold
    subst hfold
    rw [oddCycles_range]
    simp
  | o :: ops, q, h, hops, hfold => by
    obtain ⟨ha, hab, hbc, hc⟩ := hops o List.mem_cons_self
    have ih := add_one_le_of_foldl n ops _ (h.after ha hab hbc hc)
      (fun o' ho' => hops o' (List.mem_cons_of_mem _ ho'))
      (by simpa only [List.foldl_cons] using hfold)
    have := oddCycles_transposition_le h ha hab hbc hc
    simp only [List.length_cons]
    omega

end Transposition

end CycleGraph

open CycleGraph

/-- **Odd-cycle lower bound** (Bafna–Pevzner 1998, Theorem 2.4). Let `p` be a framed
permutation of `1, …, n`: a list of length `n + 2` that `WellFormed (p, m)` makes a permutation
of `[0, 1, …, n + 1]` with first entry `0` and last entry `n + 1`. If at most `m`
transpositions sort `p` (`SortingByTranspositionsFeasible (p, m)`), then
`n + 1 ≤ 2m + c_odd(p)`; that is, `d(p) ≥ (n + 1 - c_odd(p))/2`.

Source: V. Bafna and P. A. Pevzner, SIAM J. Discrete Math. 11 (1998) 224-240, Theorem 2.4.

Source: A. Labarre, *Combinatorial aspects of genome rearrangements and haplotype networks*,
PhD thesis, Université libre de Bruxelles, 2008, Theorem 3.1,
<https://theses.hal.science/tel-00482196v1>. -/
theorem add_one_le_two_mul_add_oddCycles (n : ℕ) {p : List ℕ} (hlen : p.length = n + 2)
    {m : ℕ} (hp : WellFormed (p, m)) (hm : SortingByTranspositionsFeasible (p, m)) :
    n + 1 ≤ 2 * m + oddCycles n p := by
  obtain ⟨ops, hops, hvalid, hsort⟩ := hm
  simp only [hlen] at hvalid hsort
  have := add_one_le_of_foldl n ops p (Framed.of_wellFormed hlen hp)
    (fun o ho => by have := hvalid o ho; omega) hsort
  omega

end WantedExt.Biology.ComputationalBiology.TranspositionWanted
