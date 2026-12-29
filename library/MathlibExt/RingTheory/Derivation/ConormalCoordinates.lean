/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Derivation.RegularSequence
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lifting conormal coordinates to dual derivations

Suppose a quotient between formally smooth algebras over a field factors as a
surjection followed by a nilpotent extension of the target. A coordinate on
the kernel of the extension gives a derivation into the quotient by
subtracting a section. Projectivity of the source differentials lifts this
derivation. For a finite family with dual coordinates, invert the pairing
matrix over the local source to obtain exact duality.
-/

@[expose] public noncomputable section

namespace Derivation

open Function

variable {k A B D : Type*} [Field k] [CommRing A] [CommRing B] [CommRing D]
  [Algebra k A] [Algebra k B] [Algebra k D]

/-- Given a formally smooth algebra `A` and a surjective linear map
of `A`-modules, any derivation from `A` to the target lifts to the
source. Use `Module.projective_lifting_property` for Kähler differentials
and `Derivation.liftKaehlerDifferential_comp_D`. -/
theorem lift_along_linear [Algebra.FormallySmooth k A]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    [Module k M] [Module k N] [IsScalarTower k A M] [IsScalarTower k A N]
    (l : M →ₗ[A] N) (hl : Surjective l) (d : Derivation k A N) :
    ∃ δ : Derivation k A M, ∀ a, l (δ a) = d a := by
  obtain ⟨v, hv⟩ := Module.projective_lifting_property l d.liftKaehlerDifferential hl
  refine ⟨v.compDer (KaehlerDifferential.D k A), fun a => ?_⟩
  exact (LinearMap.congr_fun hv _).trans (d.liftKaehlerDifferential_comp_D a)

variable (f : A →ₐ[k] D) (g : D →ₐ[k] B)

/-- A coordinate on the kernel of a surjective map to a formally smooth
algebra, linear for the scalar action through that map, lifts to an
algebra-valued derivation on a formally smooth source mapping onto the
extension, provided the kernel is nilpotent. The lift agrees with the
coordinate modulo the composite kernel on elements in that kernel. -/
theorem lift_coordinate [Algebra.FormallySmooth k A] [Algebra.FormallySmooth k B]
    (hf : Surjective f) (hg : Surjective g) (hn : IsNilpotent (RingHom.ker g))
    (c : RingHom.ker g →+ B) (hc : ∀ (d : D) z, c (d • z) = g d * c z) :
    ∃ δ : Derivation k A A, ∀ a (ha : g (f a) = 0),
      g (f (δ a)) = c ⟨f a, ha⟩ := by
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k B) g hg hn
  have hs (b : B) : g (s b) = b :=
    Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _
  let e (a : A) : RingHom.ker g :=
    ⟨f a - s (g (f a)), RingHom.mem_ker.mpr (by rw [map_sub, hs, sub_self])⟩
  let := (g.comp f).toAlgebra
  let : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r =>
    ((g.comp f).commutes r).symm
  let l : A →ₗ[A] B := Algebra.linearMap A B
  let L : A →ₗ[k] B :=
    { toFun := fun a => c (e a)
      map_add' := fun a b => by
        have : e (a + b) = e a + e b := Subtype.ext (by
          change f (a + b) - s (g (f (a + b))) = _ - _ + (_ - _)
          simp only [map_add]
          abel)
        rw [this, map_add]
      map_smul' := fun r a => by
        have : e (r • a) = algebraMap k D r • e a := Subtype.ext (by
          change f (r • a) - s (g (f (r • a))) = algebraMap k D r * (f a - s (g (f a)))
          rw [_root_.map_smul, _root_.map_smul, _root_.map_smul,
            Algebra.smul_def, Algebra.smul_def, mul_sub])
        rw [this, hc, g.commutes]
        exact (Algebra.smul_def _ _).symm }
  have hL (a b : A) : L (a * b) = a • L b + b • L a := by
    have h : e (a * b) = f a • e b + s (g (f b)) • e a := Subtype.ext (by
      change f (a * b) - s (g (f (a * b))) =
        f a * (f b - s (g (f b))) + s (g (f b)) * (f a - s (g (f a)))
      simp only [map_mul]
      ring)
    change c (e (a * b)) = g (f a) * c (e b) + g (f b) * c (e a)
    rw [h, map_add, hc, hc, hs]
  obtain ⟨δ, hδ⟩ := lift_along_linear l (hg.comp hf) (Derivation.mk' L hL)
  refine ⟨δ, fun a ha => (hδ a).trans (congrArg c ?_)⟩
  apply Subtype.ext
  change f a - s (g (f a)) = _
  rw [ha, map_zero, sub_zero]

variable {ι : Type*} [Finite ι] [DecidableEq ι] (v : ι → A)

omit [Algebra k B] in
/-- For a local ring map, duality of a finite family of derivations with
a family of elements after applying the map can be corrected to exact
duality in the source. -/
theorem correct_dual (ρ : A →+* B) [hρ : IsLocalHom ρ] (d : ι → Derivation k A A)
    (h : ∀ i j, ρ (d i (v j)) = if i = j then 1 else 0) :
    ∃ δ : ι → Derivation k A A, ∀ i j, δ i (v j) = if i = j then 1 else 0 := by
  let := Fintype.ofFinite ι
  let M : Matrix ι ι A := Matrix.of fun i j => d i (v j)
  have hm : ρ.mapMatrix M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  have hu : IsUnit M.det := by
    refine hρ.map_nonunit M.det ?_
    rw [ρ.map_det, hm, Matrix.det_one]
    exact isUnit_one
  refine ⟨fun i => ∑ t, M⁻¹ i t • d t, fun i j => ?_⟩
  change (↑(∑ t, M⁻¹ i t • d t) : A →ₗ[k] A) (v j) = _
  rw [coe_sum_linearMap, LinearMap.sum_apply, ← Matrix.one_apply, ← M.nonsing_inv_mul hu,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun t _ => rfl

/-- For a quotient between formally smooth algebras over a field of
characteristic zero, suppose the source is Noetherian local and the target
nontrivial. Factor as a surjection followed by a nilpotent extension. A
finite family in the composite kernel with dual coordinates on the extension
kernel is weakly regular in every injective order. -/
theorem isWeaklyRegular_of_coordinates [CharZero k] [IsNoetherianRing A]
    [IsLocalRing A] [Nontrivial B] [Algebra.FormallySmooth k A] [Algebra.FormallySmooth k B]
    (hf : Surjective f) (hg : Surjective g) (hn : IsNilpotent (RingHom.ker g))
    (hv : ∀ j, g (f (v j)) = 0)
    (c : ι → RingHom.ker g →+ B) (hc : ∀ i (d : D) z, c i (d • z) = g d * c i z)
    (hd : ∀ i j, c i ⟨f (v j), hv j⟩ = if i = j then 1 else 0)
    {n : ℕ} (e : Fin n → ι) (he : Injective e) :
    RingTheory.Sequence.IsWeaklyRegular A (List.ofFn fun j => v (e j)) := by
  choose d h using fun i => lift_coordinate f g hf hg hn (c i) (hc i)
  let ρ := (g.comp f).toRingHom
  have := IsLocalHom.of_surjective ρ (hg.comp hf)
  obtain ⟨δ, hδ⟩ := correct_dual v ρ d fun i j => (h i _ (hv j)).trans (hd i j)
  refine isWeaklyRegular_of_dual v δ (fun i u => ?_)
    (fun i => by rw [hδ, ite_eq_left rfl]) (fun i j hij => by rw [hδ, ite_eq_right hij]) e he
  exact (u.map ρ).ne_zero (hv i)

end Derivation
