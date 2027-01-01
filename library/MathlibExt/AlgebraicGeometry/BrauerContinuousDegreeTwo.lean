/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerCoefficients
import MathlibExt.Algebra.Category.ModuleCat.Topology.Homology

/-!
# Continuous degree-two classes with separable unit coefficients

For a field `K`, every continuous cohomological Brauer class has a continuous two-cocycle
representative. Two such cocycles give the same class exactly when their difference is
the alternating sum of a continuous equivariant edge function with separable unit
coefficients.
-/

open CategoryTheory Limits Field

namespace AlgebraicGeometry.BrauerCoefficients

noncomputable section

variable {K : Type} [Field K]

local notation "G" => absoluteGaloisGroup K
local notation "V" => SepUnits K
local notation "D" => TopRep.homogeneousCochains (unitsRep K)

/-- The homogeneous values of a continuous two-cocycle over a field `K`, in the units
of its separable closure. -/
@[expose] public def triple (c : TwoCocycles K) : C(G, C(G, C(G, V))) :=
  (((D).iCycles 2).hom c).val

/-- Simultaneous left translation of both vertices of a continuous homogeneous
one-cochain over `K` acts on its value by the Galois action on separable units,
by `ContRepresentation.coind₁_apply_apply`. -/
public lemma edge_translate (b : (D).X 1) (a x y : G) :
    b.val (a * x) (a * y) = unitAction K a (b.val x y) := by
  have h := congrArg (fun f : C(G, C(G, V)) => f (a * x) (a * y)) (b.property a)
  change unitAction K a (b.val (a⁻¹ * (a * x)) (a⁻¹ * (a * y))) = _ at h
  rw [inv_mul_cancel_left, inv_mul_cancel_left] at h
  exact h.symm

/-- Simultaneous left translation of the three vertices of any continuous two-cocycle
over `K` acts on its value by the Galois action on separable units,
by `ContRepresentation.coind₁_apply_apply`. -/
public lemma triple_translate (c : TwoCocycles K) (a x y z : G) :
    triple c (a * x) (a * y) (a * z) = unitAction K a (triple c x y z) := by
  have h := congrArg (fun f : C(G, C(G, C(G, V))) => f (a * x) (a * y) (a * z))
    ((((D).iCycles 2).hom c).property a)
  change unitAction K a (triple c (a⁻¹ * (a * x)) (a⁻¹ * (a * y)) (a⁻¹ * (a * z))) = _ at h
  rw [inv_mul_cancel_left, inv_mul_cancel_left, inv_mul_cancel_left] at h
  exact h.symm

/-- Evaluate `TopRep.homogeneousCochains.d_apply` in degree two. -/
private lemma diff (b : (D).X 2) (x y z w : G) :
    (((D).d 2 3).hom b).val x y z w =
      b.val y z w - b.val x z w + b.val x y w - b.val x y z := by
  rw [TopRep.homogeneousCochains.d_apply]
  change b.val y z w - (b.val x z w - (b.val x y w - b.val x y z)) = _
  abel

/-- For every continuous two-cocycle over `K`, the alternating sum of its values on
the four faces of any tuple of absolute Galois elements vanishes. -/
public lemma triple_cocycle (c : TwoCocycles K) (x y z w : G) :
    triple c y z w - triple c x z w + triple c x y w - triple c x y z = 0 := by
  have h : ((D).d 2 3).hom (((D).iCycles 2).hom c) = 0 :=
    congrArg (fun f => f.hom c) ((D).iCycles_d 2 3)
  exact (diff (((D).iCycles 2).hom c) x y z w).symm.trans
    (congrArg (fun b : (D).X 3 => b.val x y z w) h)

/-- A continuous equivariant function on pairs of absolute Galois elements over a field
`K`, valued in separable units, defines a homogeneous one-cochain. -/
@[expose] public def edge (f : G → G → V)
    (hf : Continuous (fun p : G × G => f p.1 p.2))
    (he : ∀ a x y, f (a * x) (a * y) = unitAction K a (f x y)) : (D).X 1 :=
  ⟨(⟨_, hf⟩ : C(G × G, V)).curry, by
    intro a
    apply ContinuousMap.ext
    intro x
    apply ContinuousMap.ext
    intro y
    change unitAction K a (f (a⁻¹ * x) (a⁻¹ * y)) = f x y
    rw [← he, mul_inv_cancel_left, mul_inv_cancel_left]⟩

/-- The degree-two case of the kernel comparison from
`HomologicalComplex.cyclesIsKernel` and `TopModuleCat.isLimitKer`. -/
private lemma kernelComparison (K : Type) [Field K] :
    let E := (unitsRep K).homogeneousCochains
    ∃ e : E.cycles 2 ≅ TopModuleCat.ker (E.d 2 3),
      e.hom ≫ TopModuleCat.kerι (E.d 2 3) = E.iCycles 2 := by
  intro E
  let q := E.cyclesIsKernel 2 3 (by simp)
  let k := TopModuleCat.isLimitKer (E.d 2 3)
  exact ⟨q.conePointUniqueUpToIso k, q.conePointUniqueUpToIso_hom_comp k WalkingParallelPair.zero⟩

/-- Equivariant continuous functions of three absolute Galois elements with values in
separable units satisfying the four-term identity come from continuous two-cocycles. -/
public lemma exists_triple (f : G → G → G → V)
    (hf : Continuous (fun p : (G × G) × G => f p.1.1 p.1.2 p.2))
    (he : ∀ a x y z, f (a * x) (a * y) (a * z) = unitAction K a (f x y z))
    (hd : ∀ x y z w, f y z w - f x z w + f x y w - f x y z = 0) :
    ∃ c : TwoCocycles K, ∀ x y z, triple c x y z = f x y z := by
  let b : (D).X 2 := ⟨(⟨_, hf⟩ : C((G × G) × G, V)).curry.curry, by
    intro a
    refine ContinuousMap.ext fun x => ContinuousMap.ext fun y => ContinuousMap.ext fun z => ?_
    change unitAction K a (f (a⁻¹ * x) (a⁻¹ * y) (a⁻¹ * z)) = f x y z
    rw [← he, mul_inv_cancel_left, mul_inv_cancel_left, mul_inv_cancel_left]⟩
  have hb : ((D).d 2 3).hom b = 0 := by
    refine Subtype.ext (ContinuousMap.ext fun x => ContinuousMap.ext fun y =>
      ContinuousMap.ext fun z => ContinuousMap.ext fun w => ?_)
    exact (diff b x y z w).trans (hd x y z w)
  obtain ⟨e, h⟩ := kernelComparison K
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 ⟨b, hb⟩
  have eq : ((D).iCycles 2).hom c = b :=
    (congrArg (fun m => m.hom c) h.symm).trans (congrArg Subtype.val hc)
  exact ⟨c, fun x y z => congrArg (fun v : (D).X 2 => v.val x y z) eq⟩

/-- Two continuous two-cocycles over a field agree if all their homogeneous values agree. -/
public lemma triple_ext {c d : TwoCocycles K} (h : ∀ x y z, triple c x y z = triple d x y z) :
    c = d := by
  obtain ⟨e, he⟩ := kernelComparison K
  have hv (v : TwoCocycles K) : (e.hom.hom v).val = ((D).iCycles 2).hom v :=
    congrArg (fun m => m.hom v) he
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  apply Subtype.ext
  refine (hv c).trans (Eq.trans ?_ (hv d).symm)
  refine Subtype.ext ?_
  change triple c = triple d
  exact ContinuousMap.ext fun x => ContinuousMap.ext fun y => ContinuousMap.ext (h x y)

/-- For a field `K`, every element of its continuous cohomological Brauer group is the
class of a continuous two-cocycle, by `HomologicalComplex.homologyπ_surjective`. -/
public lemma cocycleClass_surjective (K : Type) [Field K] :
    Function.Surjective (cocycleClass K) :=
  (unitsRep K).homogeneousCochains.homologyπ_surjective 1 2 (by simp)

/-- Two continuous two-cocycles over `K` have the same Brauer class exactly when
their homogeneous values differ by the differential of a continuous homogeneous
one-cochain with separable unit coefficients, by
`HomologicalComplex.homologyπ_eq_zero_iff_exists_boundary`. -/
public lemma cocycleClass_eq_iff (c d : TwoCocycles K) :
    cocycleClass K c = cocycleClass K d ↔
      ∃ b : (D).X 1, ∀ x y z, triple c x y z - triple d x y z =
        b.val y z - b.val x z + b.val x y := by
  rw [← sub_eq_zero, ← map_sub]
  refine ((D).homologyπ_eq_zero_iff_exists_boundary 1 2 (by simp) (c - d)).trans ?_
  apply exists_congr
  intro b
  have hb (x y z : G) : (((D).d 1 2).hom b).val x y z =
      b.val y z - b.val x z + b.val x y := by
    rw [TopRep.homogeneousCochains.d_apply]
    change b.val y z - (b.val x z - b.val x y) = _
    abel
  rw [map_sub]
  constructor
  · intro h x y z
    exact (congrArg (fun t : (D).X 2 => t.val x y z) h).trans (hb x y z)
  · intro h
    refine Subtype.ext (ContinuousMap.ext fun x => ContinuousMap.ext fun y =>
      ContinuousMap.ext fun z => ?_)
    exact (h x y z).trans (hb x y z).symm

end
end AlgebraicGeometry.BrauerCoefficients
