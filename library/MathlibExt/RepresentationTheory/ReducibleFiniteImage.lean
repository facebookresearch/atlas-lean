/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.UniformBoundModL
public import Mathlib.RepresentationTheory.Maschke

/-!
# A reducible two-dimensional representation with finite image is a sum of two characters

* `MetaMathlibExt.ReducibleFiniteImage.exists_chars_of_reducible`: a homomorphism `G → GL₂(ℂ)` with
  finite image and a stable line is conjugate to `diag(χ₁, χ₂)` for two characters `χ₁, χ₂`.
-/

@[expose] public section


set_option autoImplicit false

open Matrix

namespace MetaMathlibExt.ReducibleFiniteImage

-- A line stable under every `ρ g` gives a character: `ρ g v = χ g • v` for `v` spanning the line.
theorem exists_char_of_line {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ)
    (L : Submodule ℂ (Fin 2 → ℂ)) (hL1 : Module.finrank ℂ L = 1)
    (hst : ∀ g, ∀ v ∈ L, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ L) :
    ∃ (v : Fin 2 → ℂ) (χ : G →* ℂˣ), v ≠ 0 ∧ v ∈ L ∧
      ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = (χ g : ℂ) • v := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 hL1
  have hv0' : (v : Fin 2 → ℂ) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  choose c hc using fun g ↦ hv ⟨_, hst g v v.2⟩
  have hc' : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (v : Fin 2 → ℂ) = c g • (v : Fin 2 → ℂ) :=
    fun g ↦ (congrArg Subtype.val (hc g)).symm
  have huniq : ∀ a b : ℂ, a • (v : Fin 2 → ℂ) = b • (v : Fin 2 → ℂ) → a = b :=
    fun a b h ↦ smul_left_injective ℂ hv0' h
  have hmul : ∀ g h, c (g * h) = c g * c h := fun g h ↦ huniq _ _ (by
    rw [← hc', map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hc', Matrix.mulVec_smul, hc',
      smul_smul, mul_comm])
  have hone : c 1 = 1 := huniq _ _ (by rw [← hc', map_one, Units.val_one, Matrix.one_mulVec,
    one_smul])
  have hne : ∀ g, c g ≠ 0 := fun g h0 ↦ by
    have := hmul g g⁻¹
    rw [mul_inv_cancel, hone, h0, zero_mul] at this
    exact one_ne_zero this
  let χ : G →* ℂˣ :=
    { toFun := fun g ↦ Units.mk0 (c g) (hne g)
      map_one' := Units.ext hone
      map_mul' := fun g h ↦ Units.ext (hmul g h) }
  exact ⟨v, χ, hv0', v.2, fun g ↦ hc' g⟩

/-- **A reducible two-dimensional representation with finite image is a sum of two characters.**
Let `G` be a group and `ρ : G → GL₂(ℂ)` a homomorphism with finite image, and suppose that some line
`L` of `ℂ²` is stable under every `ρ(g)`. Then there are characters `χ₁, χ₂ : G → ℂ×` and
`P ∈ GL₂(ℂ)` with `ρ(g) = P · diag(χ₁(g), χ₂(g)) · P⁻¹` for every `g ∈ G`; in particular
`Tr ρ(g) = χ₁(g) + χ₂(g)` and `det ρ(g) = χ₁(g) χ₂(g)`.

By Maschke's theorem for the finite group `ρ(G)` (`IsSemisimpleModule` of its group algebra over
`ℂ`, via `UniformBoundModL.semisimple_range`), `L` has a stable complement `L'`; generators of `L`
and `L'` are eigenvectors of every `ρ(g)` (`exists_char_of_line`) and form the columns of `P`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.7, p. 526 (the reducible case). -/
theorem exists_chars_of_reducible {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ) [Finite ρ.range]
    (L : Submodule ℂ (Fin 2 → ℂ)) (hL1 : Module.finrank ℂ L = 1)
    (hst : ∀ g, ∀ v ∈ L, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ L) :
    ∃ (χ₁ χ₂ : G →* ℂˣ) (P : GL (Fin 2) ℂ), ∀ g,
      (ρ g : Matrix (Fin 2) (Fin 2) ℂ) = (P : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal ![(χ₁ g : ℂ), χ₂ g] * ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (ρ g : Matrix (Fin 2) (Fin 2) ℂ).trace = χ₁ g + χ₂ g ∧
      (ρ g : Matrix (Fin 2) (Fin 2) ℂ).det = χ₁ g * χ₂ g := by
  -- Maschke: a stable complement
  have hss : IsSemisimpleModule (MonoidAlgebra ℂ ρ.range) (Representation.asModule
      ((Matrix.GeneralLinearGroup.stdRep (Fin 2) ℂ).comp ρ.range.subtype)) := inferInstance
  obtain ⟨L', hc, hst'⟩ := UniformBoundModL.semisimple_range ρ.range.subtype hss L (by
    rintro _ ⟨⟨_, g, rfl⟩, rfl⟩ v hv
    exact hst g v hv)
  have hL'1 : Module.finrank ℂ L' = 1 := by
    have := Submodule.finrank_add_eq_of_isCompl hc
    rw [hL1, Module.finrank_fin_fun] at this
    omega
  obtain ⟨v₁, χ₁, hv₁, hv₁L, hχ₁⟩ := exists_char_of_line ρ L hL1 hst
  obtain ⟨v₂, χ₂, hv₂, hv₂L, hχ₂⟩ := exists_char_of_line ρ L' hL'1 fun g v hv ↦
    hst' _ ⟨⟨ρ g, g, rfl⟩, rfl⟩ v hv
  -- the change of basis to `(v₁, v₂)`
  set P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ ![v₁, v₂] j i
  have hP : ∀ c : Fin 2 → ℂ, P *ᵥ c = c 0 • v₁ + c 1 • v₂ := fun c ↦ by
    ext i
    simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hPu : IsUnit P := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    suffices key : ∀ c, P *ᵥ c = 0 → c = 0 from fun c d h ↦
      sub_eq_zero.1 (key (c - d) (by rw [Matrix.mulVec_sub, h, sub_self]))
    intro c h0
    rw [hP] at h0
    have h1 : c 0 • v₁ ∈ L ⊓ L' := ⟨L.smul_mem _ hv₁L, by
      rw [eq_neg_of_add_eq_zero_left h0]; exact L'.neg_mem (L'.smul_mem _ hv₂L)⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at h1
    have hc0 : c 0 = 0 := (smul_eq_zero.1 h1).resolve_right hv₁
    rw [hc0, zero_smul, zero_add] at h0
    have hc1 : c 1 = 0 := (smul_eq_zero.1 h0).resolve_right hv₂
    ext i
    fin_cases i
    · exact hc0
    · exact hc1
  set U := hPu.unit
  set D : G → Matrix (Fin 2) (Fin 2) ℂ := fun g ↦ Matrix.diagonal ![(χ₁ g : ℂ), χ₂ g]
  have hconj : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) = (U : Matrix _ _ ℂ) * D g *
      ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro g
    have h : (ρ g : Matrix (Fin 2) (Fin 2) ℂ) * P = P * D g := by
      refine Matrix.toLin'.injective (LinearMap.ext fun c ↦ ?_)
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hP, Matrix.mulVec_add,
        Matrix.mulVec_smul, hχ₁, hχ₂, D, Matrix.mulVec_diagonal]
      simp [smul_smul, mul_comm]
    calc (ρ g : Matrix (Fin 2) (Fin 2) ℂ)
        = (ρ g : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix _ _ ℂ) *
          ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = (U : Matrix _ _ ℂ) * D g *
          ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [IsUnit.unit_spec, h]
  refine ⟨χ₁, χ₂, U, fun g ↦ ⟨hconj g, ?_, ?_⟩⟩
  · rw [hconj g, Matrix.trace_units_conj]
    simp [D]
  · rw [hconj g, Matrix.det_units_conj]
    simp [D]

end MetaMathlibExt.ReducibleFiniteImage
