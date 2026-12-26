/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The sequential colimit of integer degree maps

The finitely supported presentation keeps each stage generator and the sign of its relation.
No injectivity or nonvanishing assumption is made on a degree.
-/

public noncomputable section

open CategoryTheory Limits Finsupp

namespace IntegerDegreeTower

abbrev Stage := ModuleCat.of ℤ ℤ
abbrev Free := ℕ →₀ ℤ

abbrev step (d : ℕ → ℤ) (n : ℕ) : Stage ⟶ Stage := ModuleCat.ofHom (d n • LinearMap.id)

abbrev diagram (d : ℕ → ℤ) : ℕ ⥤ ModuleCat.{0} ℤ :=
  Functor.ofSequence (X := fun _ => Stage) (step d)

lemma successor (d : ℕ → ℤ) (n : ℕ) : (diagram d).map (homOfLE (Nat.le_succ n)) = step d n :=
  Functor.ofSequence_map_homOfLE_succ ..

/-- **Stage relations in an integer telescope.** For a sequence of integer degrees $d_n$,
let $e_n$ be the generator from the $n$th stage. The relation homomorphism on the direct sum
of the stages sends $e_n$ to $e_n-d_n e_{n+1}$. Its cokernel identifies the generator with
its image at the next stage.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, printed p. 311, direct-limit presentation preceding Example 3F.1. -/
def difference (d : ℕ → ℤ) : Free →ₗ[ℤ] Free :=
  linearCombination ℤ fun n => single n 1 - single (n + 1) (d n)

lemma difference_single (d : ℕ → ℤ) (n : ℕ) (z : ℤ) :
    difference d (single n z) = single n z - single (n + 1) (d n * z) := by
  simp [difference, smul_sub, Finsupp.smul_single, mul_comm]

private lemma value_zero (d : ℕ → ℤ) (x : Free) : difference d x 0 = x 0 := by
  have he : (FunLike.evalLinearMap ℤ Free 0).comp (difference d) =
      FunLike.evalLinearMap ℤ Free 0 := by
    apply lhom_ext; intro n z
    simp [difference_single, FunLike.evalLinearMap_apply, single_apply]
  simpa only [LinearMap.comp_apply, FunLike.evalLinearMap_apply] using
    LinearMap.congr_fun he x

private lemma value_succ (d : ℕ → ℤ) (x : Free) (k : ℕ) :
    difference d x (k + 1) = x (k + 1) - d k * x k := by
  have he : (lapply (k + 1)).comp (difference d) =
      (lapply (k + 1) - d k • lapply k : Free →ₗ[ℤ] ℤ) := by
    apply lhom_ext; intro n z
    simp only [LinearMap.comp_apply, difference_single, lapply_apply, Finsupp.sub_apply,
      single_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Nat.add_right_cancel_iff]
    split_ifs with h h' <;> simp_all
  exact LinearMap.congr_fun he x

/-- **The telescope relations are independent.** The relation homomorphism is injective for
any integer degree sequence, including when some degrees are zero. Thus the indicated
relations give a free resolution of length at most one of the sequential colimit.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, printed p. 311, for the direct-limit presentation used in
Example 3F.1. Injectivity of the displayed relation map is derived here. -/
theorem injective_difference (d : ℕ → ℤ) : Function.Injective (difference d) := by
  apply (injective_iff_map_eq_zero _).mpr; intro x hx
  ext n; change x n = 0
  induction n with
  | zero => exact (value_zero d x).symm.trans (congrArg (fun f : Free => f 0) hx)
  | succ n ih =>
    have h := (value_succ d x n).symm.trans (congrArg (fun f : Free => f (n + 1)) hx)
    simpa [ih] using h

abbrev Presented (d : ℕ → ℤ) := Free ⧸ (difference d).range

@[expose] def stageClass (d : ℕ → ℤ) (n : ℕ) : ℤ →ₗ[ℤ] Presented d :=
  (difference d).range.mkQ.comp (lsingle n)

lemma stageClass_next (d : ℕ → ℤ) (n : ℕ) (z : ℤ) :
    stageClass d n z = stageClass d (n + 1) (d n * z) := by
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨single n z, difference_single d n z⟩

@[expose] def coconeOfMaps (d : ℕ → ℤ) (V : ModuleCat.{0} ℤ) (p : ℕ → ℤ →ₗ[ℤ] V)
    (hp : ∀ n z, p n z = p (n + 1) (d n * z)) : Cocone (diagram d) where
  pt := V
  ι := NatTrans.ofSequence (fun n => ModuleCat.ofHom (p n)) fun n => by
    rw [successor, Functor.const_obj_map]
    exact ModuleCat.hom_ext (LinearMap.ext fun z => (hp n z).symm)

def quotientCocone (d : ℕ → ℤ) : Cocone (diagram d) :=
  coconeOfMaps d (ModuleCat.of ℤ (Presented d)) (stageClass d) (stageClass_next d)

private def sumTo (d : ℕ → ℤ) (s : Cocone (diagram d)) : Free →ₗ[ℤ] s.pt :=
  lsum ℕ fun n => (s.ι.app n).hom

private lemma sumTo_single (d : ℕ → ℤ) (s : Cocone (diagram d)) (n : ℕ) (z : ℤ) :
    sumTo d s (single n z) = s.ι.app n z := by
  let p (i : ℕ) : ℤ →ₗ[ℤ] s.pt := (s.ι.app i).hom
  change lsum ℕ p (single n z) = p n z
  exact lsum_single ℕ p n z

private lemma compatible (d : ℕ → ℤ) (s : Cocone (diagram d)) (n : ℕ) (z : ℤ) :
    s.ι.app (n + 1) (d n * z) = s.ι.app n z := by
  have h := s.w (homOfLE (Nat.le_succ n)); rw [successor] at h
  exact ConcreteCategory.congr_hom h z

private lemma kills (d : ℕ → ℤ) (s : Cocone (diagram d)) :
    (difference d).range ≤ (sumTo d s).ker := by
  apply LinearMap.range_le_ker_iff.mpr; apply lhom_ext; intro n z
  change sumTo d s (difference d (single n z)) = 0
  rw [difference_single, map_sub, sumTo_single, sumTo_single, compatible, sub_self]

/-- **The signed presentation represents the integer degree tower.** The quotient of the
free abelian group on the stages by the image of the relation map is the colimit of the successive
multiplications. Its structure map sends $z$ at stage $n$ to the class of $ze_n$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.1 and preceding definition, printed p. 311. -/
def quotientIsColimit (d : ℕ → ℤ) : IsColimit (quotientCocone d) where
  desc s := ModuleCat.ofHom ((difference d).range.liftQ (sumTo d s) (kills d s))
  fac s n := ModuleCat.hom_ext (LinearMap.ext fun z => by
    change (difference d).range.liftQ (sumTo d s) (kills d s)
      (Submodule.Quotient.mk (single n z)) = _
    exact sumTo_single d s n z)
  uniq s f h := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    obtain ⟨y, rfl⟩ := (difference d).range.mkQ_surjective x
    have he : f.hom.comp (difference d).range.mkQ = sumTo d s := by
      apply lhom_ext; intro n z
      exact (ConcreteCategory.congr_hom (h n) z).trans (sumTo_single d s n z).symm
    exact LinearMap.congr_fun he y

/-- **Comparison of a telescope presentation with a colimit.** For a colimit cocone $s$ of the
same degree tower, the canonical isomorphism from the presented quotient to the cocone point
of $s$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, printed p. 311, for the direct-limit representatives in
Example 3F.1. The comparison of the marked presentations is derived here. -/
def presentationIso (d : ℕ → ℤ) {s : Cocone (diagram d)} (hs : IsColimit s) :
    ModuleCat.of ℤ (Presented d) ≅ s.pt := (quotientIsColimit d).coconePointUniqueUpToIso hs

/-- **The comparison on stage classes.** For a sequence of integer degrees $d_n$ and a colimit
cocone $s$ of its tower, the canonical isomorphism from the presented quotient to the cocone
point of $s$ sends the class of the stage-$n$ integer $z$ to the image of $z$ under the $n$th
leg of $s$. -/
lemma presentationIso_stage (d : ℕ → ℤ) {s : Cocone (diagram d)} (hs : IsColimit s)
    (n : ℕ) (z : ℤ) : (presentationIso d hs).hom (stageClass d n z) = s.ι.app n z :=
  ConcreteCategory.congr_hom ((quotientIsColimit d).comp_coconePointUniqueUpToIso_hom hs n) z

end IntegerDegreeTower
