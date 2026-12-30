/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Model
public import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Irreducibility, and the weights of the tensor square

The module with highest weight `ω₁ + ω₈` as an irreducible Lie module, and the weights of the
nonzero singular vectors of its tensor square.
-/

@[expose] public section

open Module Set MathlibExt.Algebra.Lie.HighestWeight
open scoped TensorProduct InnerProductSpace
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing
-- The enveloping algebra acts on tensor products through the Lie bracket, not on the left factor.
attribute [-instance] IsScalarTower.to_smulCommClass IsScalarTower.to_smulCommClass'

namespace MathlibExt.Algebra.Lie.E8TensorSquare

section Transfer
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
  [AddCommGroup N] [Module ℂ N] [LieRingModule L N] [LieModule ℂ L N]

-- A homomorphism of Lie modules is linear over the enveloping algebra.
private def toU (φ : M →ₗ⁅ℂ,L⁆ N) : M →ₗ[U] N where
  toFun := φ
  map_add' := map_add φ
  map_smul' u m := by
    simp only [RingHom.id_apply]
    induction u using UniversalEnvelopingAlgebra.induction generalizing m with
    | algebraMap c => rw [algebraMap_smul, algebraMap_smul, map_smul]
    | ι x => rw [iota_smul, iota_smul, LieModuleHom.map_lie]
    | mul a b ha hb => rw [mul_smul, mul_smul, ha, hb]
    | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]

-- A Lie module which is simple over the enveloping algebra is irreducible.
private theorem isIrreducible_of_isSimpleModule [IsSimpleModule U M] :
    LieModule.IsIrreducible ℂ L M := by
  have : Nontrivial M := IsSimpleModule.nontrivial U M
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  let N' : Submodule U M := T.ofStable N.toSubmodule
    (fun i m hm => by rw [T_e_smul]; exact N.lie_mem hm)
    (fun i m hm => by rw [T_f_smul]; exact N.lie_mem hm)
  have h1 : ∀ m, m ∈ N' ↔ m ∈ N := fun m => Iff.rfl
  rcases eq_bot_or_eq_top N' with h | h
  · refine absurd ?_ hN
    rw [LieSubmodule.eq_bot_iff]
    intro m hm
    have : m ∈ N' := hm
    rw [h] at this
    simpa using this
  · rw [eq_top_iff]
    intro m _
    rw [← h1, h]; trivial

end Transfer

/-- The irreducible Lie submodule of highest weight `ω₁ + ω₈` of the third tensor power. -/
noncomputable def VL : LieSubmodule ℂ L M3 where
  __ := VU.restrictScalars ℂ
  lie_mem {x m} hm := by
    change ⁅x, m⁆ ∈ VU
    rw [← iota_smul]
    exact VU.smul_mem _ hm

private theorem mem_VL {m : M3} : m ∈ VL ↔ m ∈ VU := Iff.rfl

/-- The module `VL` has dimension `779247`. -/
theorem finrank_VL : finrank ℂ VL = 779247 := finrank_VU

-- The generator of `VL`.
private noncomputable def hw : VL := ⟨hwv, Submodule.mem_span_singleton_self (R := U) hwv⟩

private theorem incl_injective : Function.Injective (toU VL.incl) := Subtype.val_injective

private theorem singular_hw : T.Singular lam hw := by
  refine ⟨fun i => incl_injective ?_, fun i => incl_injective ?_⟩
  · rw [map_smul]
    exact singular_hwv.mem i
  · rw [map_smul, map_zero]
    exact singular_hwv.e_smul i

private theorem hw_ne_zero : hw ≠ 0 := fun h => hwv_ne_zero (congrArg Subtype.val h)

private theorem span_hw : Submodule.span U {hw} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨v, hv⟩ -
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (mem_VL.1 hv)
  refine Submodule.mem_span_singleton.2 ⟨u, incl_injective ?_⟩
  rw [map_smul]
  exact hu

/-- The module `VL` is semisimple over the enveloping algebra. -/
instance instSemisimpleVL : IsSemisimpleModule U VL := by
  have := unitary_M3.isSemisimple
  exact IsSemisimpleModule.of_injective _ incl_injective

/-- The module `VL` is simple over the enveloping algebra. -/
instance instSimpleVL : IsSimpleModule U VL := by
  have h := T.isSimple_span C_injective singular_hw hw_ne_zero
  rw [span_hw] at h
  exact IsSimpleModule.congr (Submodule.topEquiv (R := U) (M := VL)).symm

/-- The Lie module `VL` is irreducible. -/
theorem irreducible_VL : LieModule.IsIrreducible ℂ L VL := isIrreducible_of_isSimpleModule

/-- The tensor square of `VL`. -/
abbrev VV := VL ⊗[ℂ] VL

/-- The inclusion of the tensor square of `VL` into that of the third tensor power. -/
noncomputable def inclVV : VV →ₗ⁅ℂ,L⁆ M3 ⊗[ℂ] M3 :=
  TensorProduct.LieModule.map VL.incl VL.incl

private theorem inclVV_injective : Function.Injective (toU inclVV) := by
  have : Function.Injective (TensorProduct.map (VL.incl : VL →ₗ[ℂ] M3) (VL.incl : VL →ₗ[ℂ] M3)) :=
    TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective
  exact this

/-- The tensor square of `VL` is semisimple over the enveloping algebra. -/
instance instSemisimpleVV : IsSemisimpleModule U VV := by
  have := (unitary_M3.tensor unitary_M3).isSemisimple
  exact IsSemisimpleModule.of_injective _ inclVV_injective

/-- The tensor square of `VL` is the sum of its weight spaces of weights below `2 (ω₁ + ω₈)`. -/
theorem weighted_VV : T.Weighted VV (fun x => ∀ j, x j ≤ 2 * lam j) := by
  have h1 : ∀ v : VL, v ∈ ⨆ (x : Q) (_ : ∀ j, x j ≤ lam j), T.wt VL x := by
    intro v
    have hv : v ∈ T.lowSpan hw := by rw [← T.mem_span_iff singular_hw, span_hw]; trivial
    refine (?_ : T.lowSpan hw ≤ _) hv
    rw [ChevalleySystem.lowSpan, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ?_
      (T.low_mem singular_hw.mem w))
    intro j
    have := ChevalleySystem.wd_nonneg w j
    simp only [Pi.sub_apply]
    omega
  set Z : Submodule ℂ VV := ⨆ (x : Q) (_ : ∀ j, x j ≤ 2 * lam j), T.wt VV x with hZ
  have h2 : ∀ x : Q, (∀ j, x j ≤ lam j) → ∀ v ∈ T.wt VL x, ∀ w : VL, v ⊗ₜ[ℂ] w ∈ Z := by
    intro x hx v hv w
    have h3 : (⨆ (y : Q) (_ : ∀ j, y j ≤ lam j), T.wt VL y) ≤
        Z.comap (TensorProduct.mk ℂ VL VL v) := by
      refine iSup₂_le fun y hy => ?_
      intro w hw
      refine Submodule.mem_iSup_of_mem (x + y) (Submodule.mem_iSup_of_mem ?_ (tmul_mem_wt hv hw))
      intro j
      have h4 := hx j
      have h5 := hy j
      simp only [Pi.add_apply]
      omega
    exact h3 (h1 w)
  intro m
  induction m using TensorProduct.inductionOn with
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul v w =>
    have h3 : (⨆ (x : Q) (_ : ∀ j, x j ≤ lam j), T.wt VL x) ≤
        Z.comap ((TensorProduct.mk ℂ VL VL).flip w) :=
      iSup₂_le fun x hx v hv => h2 x hx v hv w
    exact h3 (h1 v)

-- The weight of a singular vector of a unitary module is dominant.
private theorem singular_dominant {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [LieRingModule L M] [LieModule ℂ L M] (hU : IsUnitary M) {x : Q} {v : M}
    (hv : T.Singular x v) (h0 : v ≠ 0) : Dominant x := by
  intro i
  have h1 : ⟪⁅gF i, v⁆, ⁅gF i, v⁆⟫_ℂ = (ip (al i) x : ℂ) * ⟪v, v⟫_ℂ := by
    rw [hU.symm]
    have h2 := hv.e_smul i
    have h3 := hv.mem i
    rw [T_e_smul] at h2
    rw [T_h_smul, C_mulVec] at h3
    rw [leibniz_lie, lie_gE_gF, ite_eq_left rfl, h2, lie_zero, add_zero, h3, inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖⁅gF i, v⁆‖ ^ 2 = (ip (al i) x : ℝ) * ‖v‖ ^ 2 := by
    have h1' : ((‖⁅gF i, v⁆‖ ^ 2 : ℝ) : ℂ) = (((ip (al i) x : ℝ) * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      simpa using h1
    exact_mod_cast h1'
  have h3 : 0 < ‖v‖ ^ 2 := by positivity
  have h4 : 0 ≤ (ip (al i) x : ℝ) := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg ‖⁅gF i, v⁆‖, mul_neg_of_neg_of_pos hneg h3]
  exact_mod_cast h4

/-- The weight of a nonzero singular vector of `VV` is dominant and lies below `2 (ω₁ + ω₈)`. -/
theorem singular_VV {x : Q} {v : VV} (hv : T.Singular x v) (h0 : v ≠ 0) :
    Dominant x ∧ ∀ j, x j ≤ 2 * lam j := by
  constructor
  · refine singular_dominant (unitary_M3.tensor unitary_M3) (hv.map T (toU inclVV)) fun h => h0 ?_
    exact inclVV_injective (h.trans (map_zero _).symm)
  · by_contra hcon
    exact h0 (T.eq_zero_of_mem (P := fun x => ∀ j, x j ≤ 2 * lam j) C_injective hcon hv.mem
      (weighted_VV v))

end MathlibExt.Algebra.Lie.E8TensorSquare
