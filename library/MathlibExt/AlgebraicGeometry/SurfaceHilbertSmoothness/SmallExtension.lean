/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TwoSurfaceParameters
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Induction by small extensions of finite algebras

For a surjection with nilpotent kernel, a minimal nonzero ideal in the kernel
is a line over the algebraically closed base field. The action on the line
is through a point of the final quotient. This allows both point derivations
and matrix corrections to be computed over that field.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

variable {k B D E : Type u} [Field k] [CommRing B] [Algebra k B]
    [CommRing D] [Algebra k D] [CommRing E] [Algebra k E]

/-- A small extension with chosen generator of the kernel, a linear functional
reading off its coefficient, and action through a specified rational point. -/
structure SmallExtension (q : D →ₐ[k] E) (p : D →ₐ[k] k) where
  /-- Every element has a lift. -/
  surj : Function.Surjective q
  /-- The chosen infinitesimal element. -/
  ε : D
  /-- Coefficient of the generator, extended linearly to the source. -/
  coeff : D →ₗ[k] k
  /-- The generator is killed in the quotient. -/
  zero : q ε = 0
  /-- The generator has coefficient one. -/
  one : coeff ε = 1
  /-- The generator vanishes at the point. -/
  vanish : p ε = 0
  /-- Every element in the kernel is a multiple of the generator. -/
  recover : ∀ z, q z = 0 → coeff z • ε = z
  /-- The scalar action on the kernel factors through the point. -/
  act : ∀ z, z * ε = p z • ε

variable {q : D →ₐ[k] E} {p : D →ₐ[k] k}

/-- Multiplication of an element of a small kernel is scalar multiplication
by the residue of the other factor, by `SmallExtension.act`. -/
lemma SmallExtension.mul_ker (s : SmallExtension q p) (a b : D) (hb : q b = 0) :
    a * b = p a • b := by
  rw [← s.recover b hb, mul_smul_comm, s.act, smul_comm]

/-- The chosen kernel generator of a small extension has square zero. -/
lemma SmallExtension.square (s : SmallExtension q p) : s.ε * s.ε = 0 := by
  rw [s.act, s.vanish, zero_smul]

/-- The whole kernel is nilpotent, by `Ideal.mul_le` and the square-zero relation. -/
lemma SmallExtension.nilpotent (s : SmallExtension q p) : IsNilpotent (RingHom.ker q) := by
  refine ⟨2, ?_⟩
  rw [pow_two]
  apply le_bot_iff.mp
  refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
  rw [← s.recover a ha, ← s.recover b hb, smul_mul_assoc, mul_smul_comm, s.square, smul_zero,
    smul_zero]
  exact zero_mem _

/-- A minimal nonzero ideal in a nilpotent kernel supplies a small extension.
The scalar point is obtained from `IsSimpleModule.annihilator_isMaximal` and
descends through the original quotient by `AlgHom.liftOfSurjective`. -/
private lemma small_of_atom [IsAlgClosed k] [Module.Finite k D] (f : D →ₐ[k] B)
    (hf : Function.Surjective f) (hn : ∀ z, f z = 0 → IsNilpotent z)
    (I : Ideal D) (hi : IsAtom I) (hle : I ≤ RingHom.ker f) :
    ∃ p : B →ₐ[k] k, Nonempty (SmallExtension (Ideal.Quotient.mkₐ k I) (p.comp f)) := by
  have : IsSimpleModule D I := isSimpleModule_iff_isAtom.mpr hi
  have : (Module.annihilator D I).IsMaximal := IsSimpleModule.annihilator_isMaximal
  obtain ⟨e, he⟩ := exists_point_of_maximal (k := k) (Module.annihilator D I)
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker e.toRingHom :=
    fun z hz ↦ isNilpotent_iff_eq_zero.mp ((hn z hz).map e)
  let p := f.liftOfSurjective hf e hker
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi.ne_bot
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one k hx'
  have hact (z : D) : z * x = e z • x := by
    have hz := Algebra.PointDerivations.sub_algebraMap_mem_ker e z
    rw [he] at hz
    have hz' : (z - algebraMap k D (e z)) * x = 0 :=
      congrArg Subtype.val (Module.mem_annihilator.mp hz (⟨x, hx⟩ : I))
    rwa [sub_mul, sub_eq_zero, ← Algebra.smul_def] at hz'
  have hp : p.comp f = e := AlgHom.liftOfSurjective_comp _ _ _ _
  refine ⟨p, ?_⟩
  rw [hp]
  refine ⟨⟨Ideal.Quotient.mkₐ_surjective k I, x, d,
    (Ideal.Quotient.eq_zero_iff_mem).mpr hx, hd, hker (hle hx), ?_, hact⟩⟩
  intro z hz
  let w : I := ⟨z, Ideal.Quotient.eq_zero_iff_mem.mp hz⟩
  have hw : w ∈ Submodule.span D {(⟨x, hx⟩ : I)} := by
    rw [IsSimpleModule.span_singleton_eq_top D (show (⟨x, hx⟩ : I) ≠ 0 from
      fun h ↦ hx' (congrArg Subtype.val h))]
    trivial
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw
  have h : r * x = z := congrArg Subtype.val hr
  rw [← h, hact, map_smul, hd, smul_eq_mul, mul_one]

/-- To prove a property for surjections of finite algebras over an algebraically
closed field with pointwise nilpotent kernel, it suffices to handle isomorphisms
and precomposition by small extensions. Each small kernel carries the action of
a rational point of the fixed target. -/
theorem induction_nilpotent [IsAlgClosed k] [Module.Finite k D]
    (P : ∀ {C : Type u} [CommRing C] [Algebra k C] [Module.Finite k C], (C →ₐ[k] B) → Prop)
    (iso : ∀ {C : Type u} [CommRing C] [Algebra k C] [Module.Finite k C]
      (g : C →ₐ[k] B), Function.Bijective g → P g)
    (step : ∀ {C F : Type u} [CommRing C] [Algebra k C] [Module.Finite k C]
      [CommRing F] [Algebra k F] [Module.Finite k F]
      (g : F →ₐ[k] B) (r : C →ₐ[k] F) (e : B →ₐ[k] k),
      Function.Surjective g → (∀ z, g z = 0 → IsNilpotent z) →
      SmallExtension r (e.comp (g.comp r)) → P g → P (g.comp r))
    (f : D →ₐ[k] B) (hf : Function.Surjective f) (hn : ∀ z, f z = 0 → IsNilpotent z) : P f := by
  induction hrank : Module.finrank k D using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    have : IsArtinianRing D := isArtinian_of_tower k inferInstance
    rcases eq_bot_or_exists_atom_le (RingHom.ker f) with hker | ⟨I, hi, hle⟩
    · exact iso f ⟨(RingHom.injective_iff_ker_eq_bot f).mpr hker, hf⟩
    obtain ⟨e, ⟨s⟩⟩ := small_of_atom f hf hn I hi hle
    let g : (D ⧸ I) →ₐ[k] B := Ideal.Quotient.liftₐ I f hle
    have hg : Function.Surjective g := fun b ↦ by
      obtain ⟨d, rfl⟩ := hf b
      exact ⟨Ideal.Quotient.mk I d, rfl⟩
    have hg' (z) (hz : g z = 0) : IsNilpotent z := by
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I z
      exact (hn d hz).map (Ideal.Quotient.mkₐ k I)
    have hlt : Module.finrank k (D ⧸ I) < n := by
      have hi' : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hi.ne_bot
      have hp : 0 < Module.finrank k I := Module.finrank_pos_iff.mpr hi'
      have eq := (I.restrictScalars k).finrank_quotient_add_finrank
      exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right hp) (eq.trans hrank)
    exact step g (Ideal.Quotient.mkₐ k I) e hg hg' s (ih _ hlt g hg hg' rfl)

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
