/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.RepresentationTheory.Basic
public import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.SLTwoZModSurjective

/-!
# The action of `SL(2, ZMod N)` on cusp forms for `Γ(N)`

Since `Γ(N)` is normal in `SL(2, ℤ)`, the slash by `γ⁻¹` for `γ ∈ SL(2, ℤ)` preserves cusp forms
for `Γ(N)` (`CuspForm.slashSL`), and it depends only on the image of `γ` in `SL(2, ZMod N)`. For
positive `N` this gives a representation `CuspForm.gammaNRep N k` of `SL(2, ZMod N)` on
`S_k(Γ(N))`, in which the class of `γ` acts as `f ↦ f ∣[k] γ⁻¹` (`CuspForm.coe_gammaNRep_map`).

In D. Carlton, *On a Result of Atkin and Lehner*, arXiv:math/9903131, §2, the proof of Theorem 1
(the Atkin–Lehner main lemma) uses the action of `SL(2, ℤ/Nℤ)` on the modular forms for `Γ(N)`,
and the same action on the cusp forms for `Γ(N)`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace CuspForm

variable {N : ℕ} {k : ℤ}

-- Conjugation by an element of `SL(2, ℤ)` fixes the image of `Γ(N)` in `GL(2, ℝ)`.
private theorem conjAct_smul_gamma (γ : SL(2, ℤ)) :
    ConjAct.toConjAct (SpecialLinearGroup.mapGL ℝ γ) • (Gamma N : Subgroup (GL (Fin 2) ℝ)) =
      Gamma N := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]
  simp only [map_inv, ConjAct.ofConjAct_toConjAct, inv_inv, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨γ * y * γ⁻¹, (Gamma_normal N).conj_mem y hy γ, ?_⟩
    rw [map_mul, map_mul, hxy, map_inv]
    group
  · rintro ⟨y, hy, rfl⟩
    refine ⟨γ⁻¹ * y * γ⁻¹⁻¹, (Gamma_normal N).conj_mem y hy γ⁻¹, ?_⟩
    simp only [map_mul, map_inv, inv_inv]

-- The image of `γ ∈ SL(2, ℤ)` in `GL(2, ℝ)` through `mapGL` is the one the slash action uses.
private theorem mapGL_eq_toGL_map (γ : SL(2, ℤ)) : SpecialLinearGroup.mapGL ℝ γ =
    SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ) := by
  rw [SpecialLinearGroup.mapGL.eq_1, algebraMap_int_eq, MonoidHom.comp_apply]

-- The slash by `γ⁻¹`, for `γ ∈ SL(2, ℤ)`, of a cusp form for `Γ(N)`.
noncomputable def slashSLFun (γ : SL(2, ℤ)) (f : CuspForm (Gamma N) k) : CuspForm (Gamma N) k :=
  CuspForm.restrict (le_of_eq (by rw [inv_inv, conjAct_smul_gamma]))
    (CuspForm.translate f (SpecialLinearGroup.mapGL ℝ γ)⁻¹)

-- The underlying function of `slashSLFun γ f` is `f ∣[k] γ⁻¹`.
theorem coe_slashSLFun (γ : SL(2, ℤ)) (f : CuspForm (Gamma N) k) :
    ⇑(slashSLFun γ f) = ⇑f ∣[k] γ⁻¹ := by
  rw [slashSLFun, coe_restrict, coe_translate, SL_slash, ← mapGL_eq_toGL_map, map_inv]

-- The slash by `γ⁻¹`, for `γ ∈ SL(2, ℤ)`, on cusp forms for `Γ(N)`.
noncomputable def slashSL (γ : SL(2, ℤ)) : CuspForm (Gamma N) k →ₗ[ℂ] CuspForm (Gamma N) k where
  toFun := slashSLFun γ
  map_add' f g := by
    ext τ
    rw [FunLike.coe_add, coe_slashSLFun, coe_slashSLFun, coe_slashSLFun, FunLike.coe_add,
      SlashAction.add_slash]
  map_smul' c f := by
    ext τ
    rw [FunLike.coe_smul, coe_slashSLFun, coe_slashSLFun, FunLike.coe_smul, SL_smul_slash,
      RingHom.id_apply]

-- The underlying function of `slashSL γ f` is `f ∣[k] γ⁻¹`.
theorem coe_slashSL (γ : SL(2, ℤ)) (f : CuspForm (Gamma N) k) :
    ⇑(slashSL γ f) = ⇑f ∣[k] γ⁻¹ :=
  coe_slashSLFun γ f

-- The slash by an element of `Γ(N)` is the identity.
theorem slashSL_of_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    slashSL (N := N) (k := k) γ = LinearMap.id := by
  ext f τ
  rw [coe_slashSL, SL_slash]
  exact congrFun (SlashInvariantForm.slash_action_eqn f _
    ⟨γ⁻¹, (Gamma N).inv_mem hγ, rfl⟩) τ

-- `slashSL` is multiplicative: `f ∣ (γ δ)⁻¹ = (f ∣ δ⁻¹) ∣ γ⁻¹`.
theorem slashSL_mul (γ δ : SL(2, ℤ)) :
    slashSL (N := N) (k := k) (γ * δ) = slashSL γ ∘ₗ slashSL δ := by
  ext f τ
  rw [LinearMap.comp_apply, coe_slashSL, coe_slashSL, coe_slashSL, _root_.mul_inv_rev,
    SlashAction.slash_mul]

-- `slashSL γ` depends only on the image of `γ` in `SL(2, ZMod N)`.
theorem slashSL_eq_of_map_eq {γ δ : SL(2, ℤ)}
    (h : SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ =
      SpecialLinearGroup.map (Int.castRingHom (ZMod N)) δ) :
    slashSL (N := N) (k := k) γ = slashSL δ := by
  have hmem : γ⁻¹ * δ ∈ Gamma N := by
    rw [Gamma_mem', map_mul, map_inv, h, inv_mul_cancel]
  have : δ = γ * (γ⁻¹ * δ) := by group
  rw [this, slashSL_mul, slashSL_of_mem hmem, LinearMap.comp_id]

/-- For positive `N`, the representation `ρ = gammaNRep N k` of `SL(2, ZMod N)` on
`CuspForm (Gamma N) k` in which the reduction modulo `N` of `γ ∈ SL(2, ℤ)` acts as the slash by
`γ⁻¹`: `ρ (map γ) f = f ∣[k] γ⁻¹` on underlying functions (`CuspForm.coe_gammaNRep_map`). -/
noncomputable def gammaNRep (N : ℕ) [NeZero N] (k : ℤ) :
    Representation ℂ SL(2, ZMod N) (CuspForm (Gamma N) k) where
  toFun g := slashSL (Function.surjInv (SpecialLinearGroup.map_intCastRingHom_zmod_surjective N) g)
  map_one' := by
    apply slashSL_of_mem
    rw [Gamma_mem', Function.surjInv_eq (SpecialLinearGroup.map_intCastRingHom_zmod_surjective N)]
  map_mul' g h := by
    have hs := SpecialLinearGroup.map_intCastRingHom_zmod_surjective N
    rw [Module.End.mul_eq_comp, ← slashSL_mul]
    apply slashSL_eq_of_map_eq
    rw [Function.surjInv_eq hs, map_mul, Function.surjInv_eq hs, Function.surjInv_eq hs]

-- For positive `N`, a class `g ∈ SL(2, ZMod N)` acts as `slashSL γ` for every lift
-- `γ ∈ SL(2, ℤ)` of `g`.
theorem gammaNRep_apply [NeZero N] {g : SL(2, ZMod N)} {γ : SL(2, ℤ)}
    (hγ : SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = g) :
    gammaNRep N k g = slashSL γ := by
  change slashSL _ = _
  apply slashSL_eq_of_map_eq
  rw [Function.surjInv_eq (SpecialLinearGroup.map_intCastRingHom_zmod_surjective N), hγ]

-- For positive `N`, the class of `γ ∈ SL(2, ℤ)` acts on underlying functions as the slash by
-- `γ⁻¹`.
theorem coe_gammaNRep_map [NeZero N] (γ : SL(2, ℤ)) (f : CuspForm (Gamma N) k) :
    ⇑(gammaNRep N k (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) f) =
      ⇑f ∣[k] γ⁻¹ := by
  rw [gammaNRep_apply rfl, coe_slashSL]

end CuspForm
