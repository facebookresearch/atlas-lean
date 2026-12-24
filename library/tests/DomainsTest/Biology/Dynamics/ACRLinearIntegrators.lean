/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.ACRLinearIntegrators
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tests for linear integrators of mass-action networks -/

namespace DomainsTest.Biology.Dynamics.ACRLinearIntegrators

open Domains.Biology.Dynamics.ACRLinearIntegrators
open MathlibExt.Biology.Dynamics.ComplexBalanced

-- Species `0` and `1`; reaction `0` turns `X₁` into `X₀` and reaction `1` turns `X₀ + X₁` into
-- `2 X₁`.
private def net : ReactionNetwork (Fin 2) (Fin 2) := ⟨![![0, 1], ![1, 1]], ![![1, 0], ![0, 2]]⟩

private noncomputable instance instFintypeNetComplexes : Fintype net.complexes :=
  Fintype.ofFinite _

-- The complexes `X₁` and `X₀ + X₁`, the sources of the two reactions.
private def cB : net.complexes := ⟨![0, 1], ReactionNetwork.src_mem_complexes (N := net) 0⟩
private def cAB : net.complexes := ⟨![1, 1], ReactionNetwork.src_mem_complexes (N := net) 1⟩

-- The pair `((0, 1 / κ₁), κ₀ / κ₁)` lies in the preimage set for `y_i = X₁`, `y_j = X₀ + X₁`.
private theorem mem_preimage (κ : Fin 2 → ℝ) (hκ : κ 1 ≠ 0) :
    (![0, 1 / κ 1], κ 0 / κ 1) ∈ integratorPreimage net κ cB cAB := by
  funext c
  obtain ⟨c, hc⟩ := c
  rw [Pi.add_apply, Pi.smul_apply, laplacian_transpose_mulVec_apply, Pi.single_apply,
    Pi.single_apply, smul_eq_mul]
  rcases ReactionNetwork.mem_complexes.1 hc with ⟨r, hr | hr⟩ <;> fin_cases r <;> subst hr <;>
    simp [Fin.sum_univ_two, srcC, prodC, cB, cAB, net, complexMatrix_transpose_mulVec_apply,
      Subtype.ext_iff, funext_iff, Fin.forall_fin_two] <;>
    field_simp <;> norm_num

-- Hence every steady state with `x₁ ≠ 0` has first coordinate `κ₀ / κ₁`.
example (κ : Fin 2 → ℝ) (hκ : κ 1 ≠ 0) (c : Fin 2 → ℝ) (hc : net.massActionField κ c = 0)
    (hc1 : c 1 ≠ 0) : c 0 = κ 0 / κ 1 := by
  have hci : monomialVector net c cB ≠ 0 := by
    simpa [monomialVector, cB, Fin.prod_univ_two] using hc1
  have h := monomialRatio_eq_of_mem_integratorPreimage (mem_preimage κ hκ) hc hci
  simpa [monomialRatio, cB, cAB, Fin.prod_univ_two] using h

-- Such a steady state exists, so the statement above is not vacuous.
example (κ : Fin 2 → ℝ) (hκ : κ 1 ≠ 0) : net.massActionField κ ![κ 0 / κ 1, 1] = 0 := by
  funext s
  fin_cases s <;> simp [ReactionNetwork.massActionField, net, Fin.sum_univ_two,
    Fin.prod_univ_two] <;> field_simp <;> ring

-- The pairing identity agrees with a direct computation of the field.
example (κ : Fin 2 → ℝ) (hκ : κ 1 ≠ 0) (x : Fin 2 → ℝ) :
    ![0, 1 / κ 1] ⬝ᵥ net.massActionField κ x = x 0 * x 1 - κ 0 / κ 1 * x 1 := by
  rw [dotProduct_massActionField_of_mem_integratorPreimage (mem_preimage κ hκ)]
  simp [monomialVector, cAB, cB, Fin.prod_univ_two]

-- Along every nonnegative forward solution, `x₁ / κ₁` has derivative `x₀ x₁ - (κ₀ / κ₁) x₁`.
example (κ : Fin 2 → ℝ) (hκ : κ 1 ≠ 0) (x : ℝ → Fin 2 → ℝ) (T : ℝ)
    (hx0 : ∀ t ∈ Set.Ico 0 T, 0 ≤ x t)
    (hx : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (net.massActionField κ (x t)) (Set.Ico 0 T) t)
    (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt (fun τ => ![0, 1 / κ 1] ⬝ᵥ x τ)
      (x t 0 * x t 1 - κ 0 / κ 1 * x t 1) (Set.Ico 0 T) t := by
  have h := forall_hasDerivWithinAt_dotProduct_iff.2 (mem_preimage κ hκ) x T hx0 hx t ht
  simpa [monomialVector, cAB, cB, Fin.prod_univ_two] using h

-- The conservation law `(1, 1)` may be added to an element of the projected set.
example (κ : Fin 2 → ℝ) (hκ : κ 1 ≠ 0) :
    ![1, 1 + 1 / κ 1] ∈ integratorWeights net κ cB cAB := by
  have h := add_mem_integratorWeights ⟨_, mem_preimage κ hκ, rfl⟩ (h := ![1, 1]) (fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨r, rfl⟩ := hv
      fin_cases r
      · simp [net, dotProduct, Fin.sum_univ_two]
      · simp [net, dotProduct, Fin.sum_univ_two]
        norm_num
    | zero => exact dotProduct_zero _
    | add u w _ _ hu hw => rw [dotProduct_add, hu, hw, add_zero]
    | smul a u _ hu => rw [dotProduct_smul, hu, smul_zero])
  convert h using 1
  funext s
  fin_cases s <;> simp [add_comm]

-- For `y_i = y_j` the pair `(0, 1)` always lies in the preimage set.
example {S ρ : Type*} [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) [Fintype N.complexes]
    (k : ρ → ℝ) (i : N.complexes) : ((0 : S → ℝ), (1 : ℝ)) ∈ integratorPreimage N k i i := by
  simp [integratorPreimage]

-- A negative power of zero is read as zero.
example : monomialRatio ![0, 2] ![1, 0] ![0, 1] = 0 := by
  simp [monomialRatio, Fin.prod_univ_two]

example : monomialRatio ![3, 2] ![1, 0] ![0, 1] = 2 / 3 := by
  norm_num [monomialRatio, Fin.prod_univ_two]

-- The reactions `X₀ → 2X₀` and `X₁ → 2X₁`, with the complexes `X₀` and `X₁`; the hypotheses of
-- `mem_integratorPreimage_autocatalyticPair` hold for them.
private def netAuto : ReactionNetwork (Fin 2) (Fin 2) := ⟨![![1, 0], ![0, 1]], ![![2, 0], ![0, 2]]⟩

private noncomputable instance instFintypeNetAutoComplexes : Fintype netAuto.complexes :=
  Fintype.ofFinite _

private def cX0 : netAuto.complexes := ⟨![1, 0], ReactionNetwork.src_mem_complexes (N := netAuto) 0⟩
private def cX1 : netAuto.complexes := ⟨![0, 1], ReactionNetwork.src_mem_complexes (N := netAuto) 1⟩

-- For `κ₁ ≠ 0`, the vector `(1, 1 / κ₁)` lies in the projected set for `y_i = X₀`, `y_j = X₁`, and
-- its pairing with the field at `(1, 1)` is `κ₀ + 1`.
example (κ : Fin 2 → ℝ) (hκ : κ 1 ≠ 0) :
    ![1, 1 / κ 1] ∈ integratorWeights netAuto κ cX0 cX1 ∧
      ![1, 1 / κ 1] ⬝ᵥ netAuto.massActionField κ ![1, 1] = κ 0 + 1 := by
  obtain ⟨-, -, h3, h4⟩ :=
    mem_integratorPreimage_autocatalyticPair (N := netAuto) rfl rfl (i := cX0) (j := cX1) rfl rfl hκ
  refine ⟨h3, ?_⟩
  rw [h4]
  simp

-- The boundary case of `forall_hasDerivWithinAt_dotProduct_monomialRatio_iff`: for `netAuto` with
-- both rate constants `1`, `y_i = X₀`, `y_j = X₁` and every `T > 0`, the pair `((0, 1), 0)` lies in
-- the preimage set, `0 ∈ [0, T)`, the curve `x(t) = (0, eᵗ)` is nonnegative and solves the
-- mass-action equation on `[0, T)`, the function `t ↦ ⟨(0, 1), x(t)⟩` has derivative `1` at `t = 0`
-- within `[0, T)`, and the factored expression `x(0) ^ y_i (x(0) ^ (y_j - y_i) - 0)` is `0`.
example (T : ℝ) (hT : 0 < T) :
    (![0, 1], (0 : ℝ)) ∈ integratorPreimage netAuto (fun _ => 1) cX0 cX1 ∧
      (0 : ℝ) ∈ Set.Ico 0 T ∧
      (∀ t ∈ Set.Ico 0 T, 0 ≤ (![0, Real.exp t] : Fin 2 → ℝ)) ∧
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt (fun τ => (![0, Real.exp τ] : Fin 2 → ℝ))
        (netAuto.massActionField (fun _ => 1) ![0, Real.exp t]) (Set.Ico 0 T) t) ∧
      HasDerivWithinAt (fun τ => ![0, 1] ⬝ᵥ (![0, Real.exp τ] : Fin 2 → ℝ)) 1 (Set.Ico 0 T) 0 ∧
      monomialVector netAuto ![0, Real.exp 0] cX0 *
        (monomialRatio ![0, Real.exp 0] cX0.1 cX1.1 - 0) = 0 := by
  refine ⟨?_, ⟨le_rfl, hT⟩, ?_, ?_, ?_, ?_⟩
  · have h := (mem_integratorPreimage_autocatalyticPair (N := netAuto) rfl rfl (i := cX0)
      (j := cX1) rfl rfl (κ := fun _ => 1) one_ne_zero).1
    simpa using h
  · intro t _ s
    fin_cases s <;> simp [(Real.exp_pos t).le]
  · intro t _
    have hd : HasDerivAt (fun τ => (![0, Real.exp τ] : Fin 2 → ℝ)) ![0, Real.exp t] t := by
      refine hasDerivAt_pi.2 fun s => ?_
      fin_cases s
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using Real.hasDerivAt_exp t
    convert hd.hasDerivWithinAt using 1
    funext s
    fin_cases s
    · simp [ReactionNetwork.massActionField, netAuto, Fin.sum_univ_two, Fin.prod_univ_two]
    · simp [ReactionNetwork.massActionField, netAuto, Fin.sum_univ_two, Fin.prod_univ_two]
      norm_num
  · have hd := (Real.hasDerivAt_exp 0).hasDerivWithinAt (s := Set.Ico 0 T)
    simpa [dotProduct, Fin.sum_univ_two] using hd
  · simp [monomialVector, cX0, Fin.prod_univ_two]

end DomainsTest.Biology.Dynamics.ACRLinearIntegrators
