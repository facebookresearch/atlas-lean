/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.SeveralVariables.RoundedMonomialDomain

/-!
# Tests for the convergence domain of rounded monomials

With one coordinate of weight one and `β = 0` the domain is the open unit disc, and the boundary
point `1` is excluded. A coordinate of weight zero is unrestricted. With every weight zero the
domain is empty for `β = 0` and everything for `β = 1`. A negative weight breaks the formula, so
the nonnegativity of the weights is needed.
-/

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.RoundedMonomialDomain

open MathlibExt.SeveralComplexVariables
open MathlibExt.Analysis.Series.RiemannRearrangementWanted
  (OrderedHasSum orderedHasSum_tendsto_zero)

-- The convergence domain of `∑ₖ e^{-kβ} ∏ⱼ zⱼ ^ ⌈k αⱼ⌉`.
private noncomputable def domain (n : ℕ) (α : Fin n → ℝ) (β : ℝ) : Set (Fin n → ℂ) :=
  interior {z | ∃ s : ℝ, OrderedHasSum
    (fun k : ℕ => ‖(Real.exp (-(k * β)) : ℂ) * ∏ j, z j ^ ⌈(k : ℝ) * α j⌉₊‖) s}

-- One coordinate of weight one, `β = 0`: the open unit disc.
example : domain 1 (fun _ => 1) 0 = {z | ‖z 0‖ < 1} := by
  rw [domain, interior_setOf_orderedHasSum_norm_roundedMonomial _ (fun _ => zero_le_one)]
  ext z
  simp

-- The boundary point `1` of the disc is excluded.
example : (fun _ => (1 : ℂ)) ∉ domain 1 (fun _ => 1) 0 := by
  rw [domain, interior_setOf_orderedHasSum_norm_roundedMonomial _ (fun _ => zero_le_one)]
  simp

-- A coordinate of weight zero imposes no restriction: `(1/2, 100)` is in the domain for the
-- weights `(1, 0)`.
example : ![(1 / 2 : ℂ), 100] ∈ domain 2 ![1, 0] 0 := by
  rw [domain, interior_setOf_orderedHasSum_norm_roundedMonomial _
    (fun j => by fin_cases j <;> norm_num)]
  simp only [Set.mem_ofPred_eq, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.rpow_one, Real.rpow_zero, mul_one, Real.exp_zero]
  norm_num

-- With every weight zero, the series is geometric with ratio `e^{-β}`.
example : domain 2 0 0 = ∅ := by
  rw [domain, interior_setOf_orderedHasSum_norm_roundedMonomial (0 : Fin 2 → ℝ) (fun _ => le_rfl)]
  simp

example : domain 2 0 1 = Set.univ := by
  rw [domain, interior_setOf_orderedHasSum_norm_roundedMonomial (0 : Fin 2 → ℝ) (fun _ => le_rfl)]
  ext z
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one,
    Set.mem_univ, iff_true]
  exact Real.one_lt_exp_iff.mpr one_pos

-- The weights must be nonnegative: for the weight `-1` every term has modulus one, so the domain
-- is empty, while `|2| ^ (-1) < e^0`.
example : domain 1 (fun _ => -1) 0 = ∅ ∧
    ∏ j : Fin 1, ‖(fun _ => (2 : ℂ)) j‖ ^ (fun _ => (-1 : ℝ)) j < Real.exp 0 := by
  refine ⟨Set.eq_empty_of_subset_empty (interior_subset.trans fun z hz => ?_), ?_⟩
  · obtain ⟨s, hs⟩ := hz
    have hone : (fun k : ℕ => ‖(Real.exp (-(k * (0 : ℝ))) : ℂ) *
        ∏ j : Fin 1, z j ^ ⌈(k : ℝ) * (fun _ => (-1 : ℝ)) j⌉₊‖) = fun _ => 1 := by
      funext k
      have hk : ⌈-(k : ℝ)⌉₊ = 0 := Nat.ceil_eq_zero.mpr (neg_nonpos.mpr (Nat.cast_nonneg k))
      simp [hk]
    have h := orderedHasSum_tendsto_zero _ s hs
    rw [hone] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · norm_num [Real.rpow_neg_one]

end MathlibExtTest.Analysis.Complex.SeveralVariables.RoundedMonomialDomain
