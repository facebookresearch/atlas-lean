/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.MobiusSeam.Coordinates
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Homology in marked seam and core coordinates
-/

public noncomputable section
open CategoryTheory Limits HomologicalComplex
namespace MobiusSeam

variable (A : Type) [AddCommGroup A] (T : Set Bool)

abbrev H (n : ℕ) := (chains A T).homology n

def rel : entries A T 2 →ₗ[ℤ] entries A T 1 :=
  Finsupp.lsum ℤ fun b : T => Finsupp.lsingle (some b) + Finsupp.lsingle (some b) -
    Finsupp.lsingle none

lemma rel_single (b : T) (v : A) : rel A T (Finsupp.single b v) =
    Finsupp.single (some b) (v+v) - Finsupp.single none v := by
  rw [rel,Finsupp.lsum_single]; simp [← Finsupp.single_add]

lemma d_coords (z : (chains A T).X 2) : coords A T 1 ((chains A T).d 2 1 z) =
    rel A T (coords A T 2 z) := by
  obtain ⟨v,rfl⟩ := (coords A T 2).symm.surjective z
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single b v =>
    rw [← coords_gen A T 2 b v, LinearEquiv.symm_apply_apply, triangle_d, map_sub, map_add,
      coords_gen, coords_gen, coords_gen, rel_single, Finsupp.single_add]

private abbrev toOne := (chains A T).moduleCatHomologyClass (ChainComplex.next_nat_succ 0)
  (LinearMap.id (R := ℤ)) (fun z => by rw [d_one]; rfl)

def edgeClass : entries A T 1 →ₗ[ℤ] H A T 1 := (toOne A T).comp (coords A T 1).symm.toLinearMap

lemma edgeClass_onto : Function.Surjective (edgeClass A T) :=
  ((chains A T).moduleCatHomologyClass_surjective _ _ _ fun x _ => ⟨x,rfl⟩).comp
    (coords A T 1).symm.surjective

/-- **Relations among the marked homology classes of the folded bands.** In the first
homology of the seam, either Möbius band, or their double, a sum of oriented edge classes
vanishes precisely when it is a sum of triangle boundaries. Each such relation identifies
the seam coefficient with twice the corresponding core coefficient, for arbitrary abelian
coefficients.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for the integral boundary
wrapping. The exact normalized-chain presentation with arbitrary coefficients is derived here. -/
lemma edgeClass_zero (x : entries A T 1) : edgeClass A T x = 0 ↔ x ∈ (rel A T).range := by
  change toOne A T ((coords A T 1).symm x) = 0 ↔ _
  rw [(chains A T).moduleCatHomologyClass_eq_zero_iff _ _ _ (ChainComplex.prev ℕ 1)]
  constructor
  · rintro ⟨z,hz⟩; exact ⟨coords A T 2 z, (d_coords A T z).symm.trans
      ((congrArg (coords A T 1) hz).trans ((coords A T 1).apply_symm_apply x))⟩
  · rintro ⟨v,rfl⟩; refine ⟨(coords A T 2).symm v, (coords A T 1).injective ?_⟩
    change coords A T 1 ((chains A T).d 2 1 ((coords A T 2).symm v)) = _
    rw [d_coords,LinearEquiv.apply_symm_apply]; exact ((coords A T 1).apply_symm_apply _).symm

lemma map_edgeClass {V : Set Bool} (h : T ⊆ V) (i : Cell T 1) (j : Cell V 1)
    (e : raw 1 i = raw 1 j) (v : A) :
    homologyMap (SSet.normalizedChainComplexMap (incl T h) (coeff A)) 1
      (edgeClass A T (Finsupp.single i v)) = edgeClass A V (Finsupp.single j v) := by
  let f := SSet.normalizedChainComplexMap (incl T h) (coeff A)
  change homologyMap f 1 (toOne A T ((coords A T 1).symm _)) = toOne A V ((coords A V 1).symm _)
  rw [← coords_gen A T 1 i, ← coords_gen A V 1 j, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, ← map_gen A T h 1 i j e]
  exact homologyMap_moduleCatHomologyClass (ChainComplex.next_nat_succ 0) _ _ f _ _ (f.f 1).hom
    (fun _ => rfl) _

private def includeTwo := (coords A T 2).symm.toLinearMap.comp (rel A T).ker.subtype

private lemma include_closed (z : (rel A T).ker) :
    (chains A T).d 2 1 (includeTwo A T z) = 0 := by
  apply (coords A T 1).injective; rw [map_zero, d_coords]
  change rel A T (coords A T 2 ((coords A T 2).symm z.val)) = 0
  rw [LinearEquiv.apply_symm_apply]; exact z.property

/-- **Top cycles on the double have no further boundary relations.** For the folded band
models, degree-two homology with abelian coefficients is the kernel of the signed triangle
matrix. The isomorphism sends a tuple with zero boundary to its native simplicial homology
class; no nonzero such tuple is a boundary from degree three.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed p. 151, for the integral top homology.
The kernel identification on arbitrary coefficients is derived here. -/
def faceClasses : (rel A T).ker ≃ₗ[ℤ] H A T 2 := by
  let j := includeTwo A T
  let f := (chains A T).moduleCatHomologyClass (ChainComplex.next_nat_succ 1) j (include_closed A T)
  refine LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp (bot_unique ?_),?_⟩
  · intro z hz; obtain ⟨v,hv⟩ := ((chains A T).moduleCatHomologyClass_eq_zero_iff _ _ _
      (ChainComplex.prev ℕ 2) z).mp (show f z = 0 from hz)
    have hd := (upper_zero A T 0).eq_of_src ((chains A T).d 3 2) 0
    change (chains A T).d 3 2 v = (coords A T 2).symm z.val at hv; rw [hd] at hv
    apply Subtype.ext; exact (coords A T 2).symm.injective (hv.symm.trans (map_zero _).symm)
  · apply (chains A T).moduleCatHomologyClass_surjective; intro x hx
    have H := d_coords A T x; rw [hx,map_zero] at H
    exact ⟨⟨coords A T 2 x,H.symm⟩, (coords A T 2).symm_apply_apply x⟩

lemma homology_above (n : ℕ) : IsZero (H A T (n+3)) :=
  ((chains A T).sc (n+3)).isZero_homology_of_isZero_X₂ (upper_zero A T n)

end MobiusSeam
