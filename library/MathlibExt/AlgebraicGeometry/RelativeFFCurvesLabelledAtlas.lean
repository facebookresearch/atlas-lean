/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativePerfectoidBases

/-!
# Residue-linear labels for the original perfectoid atlas

Uniformity rules out nonzero elements with zero $p$-th power. Integral closure
puts both the Frobenius roots and the original topologically nilpotent unit in
the plus ring. Each chart gets its residue algebra from its identity point.
-/

open CategoryTheory Opposite Filter Topology
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open MathlibExt.AlgebraicGeometry.PerfectoidDiamondModels
open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.RelativePerfectoidBases

namespace WantedExt.AlgebraicGeometry.RelativeFFCurves

variable (p : ℕ) [Fact p.Prime] (P : Affine p)

private lemma mem_plus_of_pow_mem {x : P.ring} {n : ℕ} (hn : 0 < n) (hx : x ^ n ∈ P.plus) :
    x ∈ P.plus := by
  apply Subring.isIntegrallyClosedIn_iff.mp P.plus_integral
  exact IsIntegral.of_pow hn (isIntegral_algebraMap (R := P.plus) (A := P.ring) (x := ⟨_, hx⟩))

private lemma eq_zero_of_pow_eq_zero (x : P.ring) (hx : x ^ p = 0) : x = 0 := by
  by_contra hne
  obtain ⟨V, hV, h⟩ := P.uniform {x}ᶜ
    (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using Ne.symm hne))
  obtain ⟨n, hn⟩ := P.parameter_nilpotent.exists_pow_mem_of_mem_nhds hV
  let v := P.parameter ^ n
  -- Even after rescaling by the inverse unit, the p-th power is zero.
  have hs : (↑v⁻¹ : P.ring) * x ∈ P.powerbounded := by
    apply P.plus_bound
    apply mem_plus_of_pow_mem p P (Fact.out : p.Prime).pos
    rw [mul_pow, hx, mul_zero]
    exact P.plus.zero_mem
  exact h v hn _ hs (show (↑v : P.ring) * (↑v⁻¹ * x) = x by
    rw [← mul_assoc, Units.mul_inv, one_mul])

private lemma plus_perfect : Function.Bijective (fun x : P.plus => x ^ p) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero p P
    rw [sub_pow_char]
    exact sub_eq_zero.mpr (congrArg (fun z : P.plus => z.val) hab)
  · intro a
    let b : P.powerbounded := ⟨a, P.plus_bound a.property⟩
    let I := Ideal.span {(p : P.powerbounded)}
    obtain ⟨y, hy⟩ := P.frobenius_surjective (Ideal.Quotient.mk I b)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk I y ^ p = Ideal.Quotient.mk I b at hy
    rw [← map_pow, Ideal.Quotient.eq] at hy
    have hp : (p : P.powerbounded) = 0 := by
      apply Subtype.ext
      exact CharP.cast_eq_zero P.ring p
    have ey : y ^ p = b := by simpa [I, hp, sub_eq_zero] using hy
    have he : (y.val : P.ring) ^ p = a := congrArg (fun t : P.powerbounded => t.val) ey
    refine ⟨⟨y, mem_plus_of_pow_mem p P (Fact.out : p.Prime).pos ?_⟩, Subtype.ext he⟩
    rw [he]
    exact a.property

private lemma parameter_mem_plus : (P.parameter : P.ring) ∈ P.plus := by
  have h := P.parameter_nilpotent.eventually (P.plus_open.eventually_mem P.plus.zero_mem)
  obtain ⟨n, hn, hpos⟩ := (h.and (eventually_gt_atTop 0)).exists
  exact mem_plus_of_pow_mem p P hpos hn

variable {E : MixedField p} (C : CoefficientData p E)

/-- Label the original small open atlas by the same original residue-linear affine pairs. -/
public noncomputable def labelledAtlas
    (S : MathlibExt.AlgebraicGeometry.RelativePerfectoidBases.Space p C) :
    MathlibExt.AlgebraicGeometry.RelativePerfectoidBases.LabelledAtlas p C S := by
  let A := S.perfectoid.atlas
  let z := fun i => (A.chart i).hom.app (op (A.affine i)) (affinePoint p (𝟙 (A.affine i)))
  let B : A.index → Base p C := fun i =>
    { pair := A.affine i
      residueAlgebra := (S.coefficients _ (z i)).toAlgebra
      perfect := plus_perfect p _
      varpi := ⟨(A.affine i).parameter, parameter_mem_plus p _⟩
      unit := (A.affine i).parameter.isUnit
      nilpotent := (A.affine i).parameter_nilpotent }
  refine ⟨B, fun _ => Iso.refl _, ?_⟩
  intro i T f
  refine Eq.trans ?_ (S.natural f (z i))
  have hid : affineMap p (𝟙 (A.affine i)) = 𝟙 _ := by
    unfold affineMap
    rw [CategoryTheory.Functor.map_id, Functor.whiskerRight_id', CategoryTheory.Functor.map_id]
    rfl
  change S.coefficients T ((affineMap p (𝟙 (A.affine i)) ≫ A.chart i).hom.app (op T)
    (affinePoint p f)) = _
  rw [hid, Category.id_comp]
  apply congrArg (S.coefficients T)
  have h := congrArg (fun m => m (affinePoint p (𝟙 (A.affine i)))) ((A.chart i).hom.naturality f.op)
  refine Eq.trans ?_ h
  change (A.chart i).hom.app (op T) (affinePoint p f) =
    (A.chart i).hom.app (op T) ((affineSheaf p (A.affine i)).obj.map f.op (affinePoint p (𝟙 _)))
  apply congrArg ((A.chart i).hom.app (op T))
  have h' := congrArg (fun m => m (ULift.up (𝟙 (A.affine i))))
    ((toSheafify (MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite.topology p)
      (yoneda.obj (A.affine i) ⋙ liftTypes)).naturality f.op)
  refine Eq.trans ?_ h'
  change affinePoint p f = affinePoint p (f ≫ 𝟙 (B i).pair)
  rw [Category.comp_id]

end WantedExt.AlgebraicGeometry.RelativeFFCurves
