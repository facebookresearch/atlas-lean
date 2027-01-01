/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SmallExtension
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Lifting a pair of prescribed parameters

A formally smooth algebra map can be lifted through a nilpotent extension.
For a pair of functions giving coordinates on the tangent spaces above the
quotient, one can prescribe their images and the resulting lift is unique.
We correct one small extension at a time by a scalar point derivation.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open Algebra PointDerivations

universe u

variable {k A B D E : Type u} [Field k] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [CommRing D] [Algebra k D] [CommRing E] [Algebra k E]
  {q : D →ₐ[k] E} {p : D →ₐ[k] k}

/-- Adding the infinitesimal multiple of a scalar point derivation to a map
into the extension gives a new algebra map. -/
private def correct (s : SmallExtension q p) (u : A →ₐ[k] D)
    (d : PointDerivations k A (p.comp u) k) : A →ₐ[k] D where
  toFun a := u a + d.val a • s.ε
  map_zero' := by simp
  map_add' a b := by simp only [map_add, add_smul]; ac_rfl
  map_one' := by rw [map_one, apply_one d.property, zero_smul, add_zero]
  map_mul' a b := by
    rw [map_mul, d.property, AlgHom.comp_apply, AlgHom.comp_apply, add_smul, smul_eq_mul,
      smul_eq_mul, mul_smul, mul_smul, add_mul, mul_add, mul_add, mul_smul_comm, s.act,
      smul_mul_assoc, mul_comm s.ε, s.act, smul_mul_assoc, mul_smul_comm, s.square,
      smul_zero, smul_zero, add_zero, smul_comm (d.val b), smul_comm (d.val a)]
    ac_rfl
  commutes' c := by rw [apply_algebraMap d.property, zero_smul, add_zero, AlgHom.commutes]

/-- Two lifts through the same small extension differ by a scalar point
derivation, since the action on the kernel factors through the residue. -/
private def difference (s : SmallExtension q p) (u v : A →ₐ[k] D) (h : q.comp u = q.comp v) :
    PointDerivations k A (p.comp u) k := by
  refine ⟨s.coeff.comp (v.toLinearMap - u.toLinearMap), fun a b ↦ ?_⟩
  have hz (z : A) : q (v z - u z) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h.symm z
  have hv : p (v b) = p (u b) := by
    rw [← sub_eq_zero, ← map_sub, ← s.recover _ (hz b), map_smul, s.vanish, smul_zero]
  change s.coeff (v (a * b) - u (a * b)) =
    p (u a) • s.coeff (v b - u b) + p (u b) • s.coeff (v a - u a)
  have hw : v (a * b) - u (a * b) = u a * (v b - u b) + v b * (v a - u a) := by
    rw [map_mul, map_mul, mul_sub, mul_sub, mul_comm (v b) (v a), mul_comm (v b) (u a)]
    abel
  rw [hw, s.mul_ker _ _ (hz b), s.mul_ker _ _ (hz a), hv, map_add, map_smul, map_smul]

/-- A single correction of an arbitrary lift from
`Algebra.FormallySmooth.liftOfSurjective` realizes the prescribed values.
Differences of two such lifts vanish by tangent injectivity. -/
private lemma lift_small [FormallySmooth k A] (s : SmallExtension q p) (a : A →ₐ[k] E)
    (x y : A) (z w : D) (hz : q z = a x) (hw : q w = a y)
    (h : ∀ u : A →ₐ[k] D, q.comp u = a → Function.Bijective (evalPair (p.comp u) x y)) :
    ∃! u : A →ₐ[k] D, q.comp u = a ∧ u x = z ∧ u y = w := by
  let v := FormallySmooth.liftOfSurjective a q s.surj s.nilpotent
  have hv : q.comp v = a := FormallySmooth.comp_liftOfSurjective a q s.surj s.nilpotent
  obtain ⟨d, hd⟩ := (h v hv).surjective (s.coeff (z - v x), s.coeff (w - v y))
  have dx : d.val x = _ := congrArg Prod.fst hd
  have dy : d.val y = _ := congrArg Prod.snd hd
  have hq (b : A) : q (v b) = a b := DFunLike.congr_fun hv b
  let u := correct s v d
  have hu : q.comp u = a := by
    ext b
    change q (v b + d.val b • s.ε) = a b
    rw [map_add, map_smul, s.zero, smul_zero, add_zero, hq]
  have ux : u x = z := by
    change v x + d.val x • s.ε = z
    rw [dx, s.recover _ (by rw [map_sub, hz, hq, sub_self]), add_sub_cancel]
  have uy : u y = w := by
    change v y + d.val y • s.ε = w
    rw [dy, s.recover _ (by rw [map_sub, hw, hq, sub_self]), add_sub_cancel]
  refine ⟨u, ⟨hu, ux, uy⟩, ?_⟩
  rintro t ⟨ht, tx, ty⟩
  let l := difference s u t (hu.trans ht.symm)
  have hl : l = 0 := by
    apply (h u hu).injective
    rw [map_zero]
    change (s.coeff (t x - u x), s.coeff (t y - u y)) = (0, 0)
    rw [tx, ux, ty, uy, sub_self, sub_self, map_zero]
  ext b
  have hb : s.coeff (t b - u b) = 0 := DFunLike.congr_fun (congrArg Subtype.val hl) b
  apply sub_eq_zero.mp
  rw [← s.recover (t b - u b) (by
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun (ht.trans hu.symm) b),
    hb, zero_smul]

/-- Over an algebraically closed field, a map from a formally smooth algebra
lifts uniquely through a surjection from a finite algebra with nilpotent
kernel once the images of two functions have been prescribed compatibly.
They must give tangent coordinates at all rational points of the quotient. -/
theorem lift_prescribed [IsAlgClosed k] [Module.Finite k D] [FormallySmooth k A]
    (a : A →ₐ[k] B) (x y : A)
    (h : ∀ e : B →ₐ[k] k, Function.Bijective (evalPair (e.comp a) x y))
    (f : D →ₐ[k] B) (hf : Function.Surjective f) (hn : ∀ z, f z = 0 → IsNilpotent z)
    (z w : D) (hz : f z = a x) (hw : f w = a y) :
    ∃! u : A →ₐ[k] D, f.comp u = a ∧ u x = z ∧ u y = w := by
  let P {C : Type u} [CommRing C] [Algebra k C] [Module.Finite k C] (g : C →ₐ[k] B) :=
    ∀ z w : C, g z = a x → g w = a y →
      ∃! u : A →ₐ[k] C, g.comp u = a ∧ u x = z ∧ u y = w
  refine induction_nilpotent (@P) ?_ ?_ f hf hn z w hz hw
  · intro C _ _ _ g hg z w hz hw
    let e := AlgEquiv.ofBijective g hg
    let u := e.symm.toAlgHom.comp a
    have hu (b : A) : g (u b) = a b := e.apply_symm_apply _
    refine ⟨u, ⟨AlgHom.ext hu, hg.injective ((hu _).trans hz.symm),
      hg.injective ((hu _).trans hw.symm)⟩, ?_⟩
    exact fun v hv ↦ AlgHom.ext fun b ↦
      hg.injective ((DFunLike.congr_fun hv.1 b).trans (hu b).symm)
  · intro C F _ _ _ _ _ _ g r e _ _ s ih z w hz hw
    obtain ⟨v, ⟨hv, vx, vy⟩, hvuniq⟩ := ih (r z) (r w) hz hw
    have heval (u : A →ₐ[k] C) (hu : r.comp u = v) :
        Function.Bijective (evalPair ((e.comp (g.comp r)).comp u) x y) := by
      change Function.Bijective (evalPair (e.comp (g.comp (r.comp u))) x y)
      rw [hu, hv]
      exact h e
    obtain ⟨u, ⟨hu, ux, uy⟩, huuniq⟩ := lift_small s v x y z w vx.symm vy.symm heval
    refine ⟨u, ⟨show g.comp (r.comp u) = a by rw [hu, hv], ux, uy⟩, ?_⟩
    rintro t ⟨ht, tx, ty⟩
    exact huuniq t ⟨hvuniq (r.comp t) ⟨ht, by rw [AlgHom.comp_apply, tx],
      by rw [AlgHom.comp_apply, ty]⟩, tx, ty⟩

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
