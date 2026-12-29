/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimplyReducible.TwoSectors

/-!
# A bound on the inner products of incidence rows

For a simple complex representation of a finite group, the trivial constituent
of its endomorphism representation accounts for the diagonal term.
A bound on tensoring by each other constituent controls the
remaining sum, including all multiplicities.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BurnsidePaqb Finset

namespace SimplyReducible

variable {G H : Type} [Group G] [Group H]

variable [Fintype G] {S : Subgroup G} {z : S → ℂ} {V : FDRep ℂ G}

/-- For a simple complex representation `V` of a finite group, the trivial representation occurs
once in the tensor product of the contragredient of `V` with `V`. -/
theorem end_triv (V : FDRep ℂ G) [Simple V] :
    pair (contr V ⊗ V) (rep (Irr.triv G)) = 1 := by
  rw [← pair_self V]
  apply pair_congr
  intro g
  simp only [FDRep.char_tensor, Pi.mul_apply, contr, FDRep.char_dual, char_triv, mul_one, mul_comm]

/-- For a simple `V` of a finite group acting by scalars `z` on restriction to `S`,
fix two ordinary classes `i` and `j` and a positive integer `m`. Suppose that for
each nontrivial constituent `t` of the endomorphism representation, `m` times the
multiplicity of `j` in `t ⊗ i` is at most the degree of `t`. The inner product of
the two incidence rows is at most `⌊(dim(V)² - 1) / m⌋`, plus one if `i = j`. -/
theorem ScalarOn.cost [Simple V] (hv : ScalarOn S z V) [DecidableEq (Sector S 1)]
    {m : ℕ} (hm : 0 < m) (i j : Sector S 1)
    (hc : ∀ t : Irr G, t ≠ Irr.triv G → pair (contr V ⊗ V) (rep t) ≠ 0 →
      m * pair (rep t ⊗ rep i.val) (rep j.val) ≤ deg (rep t)) :
    ∑ k : Sector S z, incidence V i k * incidence V j k ≤
      (deg V ^ 2 - 1) / m + if i = j then 1 else 0 := by
  classical
  let E := SimplyReducible.contr V ⊗ V
  let T := Irr.triv G
  let a (t : Irr G) := pair E (rep t)
  let f (t : Irr G) := pair (rep t ⊗ rep i.val) (rep j.val)
  have ha : a T = 1 := end_triv V
  have hf : f T = if i = j then 1 else 0 := by
    have h : f T = pair (rep i.val) (rep j.val) := by
      apply pair_congr
      intro g
      simp only [T, FDRep.char_tensor, Pi.mul_apply, char_triv, one_mul]
    rw [h, pair_rep]
    by_cases e : i = j
    · simp [e]
    · simp [e, show i.val ≠ j.val from fun h => e (Subtype.ext h)]
  have hsum : ∑ t, a t * f t = pair (contr V ⊗ (V ⊗ rep i.val)) (rep j.val) := by
    rw [show ∑ t, a t * f t = pair (E ⊗ rep i.val) (rep j.val) from
      sum_pair_tensor E _ _]
    apply pair_congr
    intro g
    simp only [E, FDRep.char_tensor, Pi.mul_apply, mul_assoc]
  have hd : ∑ t, deg (rep t) * a t = deg V ^ 2 := by
    rw [show ∑ t, deg (rep t) * a t = deg E from sum_deg E]
    simp only [E, deg_tensor, deg_contr, sq]
  rw [hv.rows, ← hsum, ← sum_erase_add _ _ (mem_univ T), ha, one_mul, hf]
  refine Nat.add_le_add_right ((Nat.le_div_iff_mul_le hm).mpr ?_) _
  rw [← sum_erase_add _ _ (mem_univ T), ha, show deg (rep T) = 1 from deg_triv] at hd
  have hrest : ∑ t ∈ univ.erase T, deg (rep t) * a t = deg V ^ 2 - 1 := by omega
  rw [← hrest, sum_mul]
  apply sum_le_sum
  intro t ht
  by_cases h : a t = 0
  · simp [h]
  rw [mul_assoc, mul_comm (f t), mul_comm (deg _)]
  exact Nat.mul_le_mul_left _ (hc t (mem_erase.mp ht).1 h)

end SimplyReducible
