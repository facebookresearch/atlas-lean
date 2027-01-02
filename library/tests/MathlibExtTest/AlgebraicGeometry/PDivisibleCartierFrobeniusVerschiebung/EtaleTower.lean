/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.ConstantLevels
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.AlgebraicGeometry.PDivisibleGeometricTateModels

/-! # A height-one constant 2-divisible group over the prime field

Complex roots of unity serve only as labels for the components of the finite constant schemes.
The scheme-theoretic base is the field of two elements, not the complex numbers.
-/

@[expose] public noncomputable section

namespace CartierFVTest

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CartesianMonoidalCategory MonoidalCategory
open MathlibExt.AlgebraicGeometry.PDivisibleGroupSchemes
open MathlibExt.AlgebraicGeometry.PDivisibleGeometricTateModels (multiplication_point)
open scoped CategoryTheory.MonObj

/-- The group of component labels at the `n`-th level of the Prüfer group. -/
abbrev Index (n : ℕ) := rootsOfUnity (2 ^ n) ℂ

/-- Increase the torsion bound without changing the label. -/
def inc {n m : ℕ} (h : n ≤ m) : Index n →* Index m :=
  Subgroup.inclusion (rootsOfUnity_le_of_dvd (pow_dvd_pow 2 h))

/-- The division map raises the original label to a power of two. -/
def division (n m : ℕ) : Index (n + m) →* Index m where
  toFun x := ⟨x.val ^ (2 ^ n), by
    rw [mem_rootsOfUnity, ← pow_mul, ← pow_add]
    exact x.property⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := Subtype.ext (mul_pow x.val y.val _)

private theorem division_surj (n m : ℕ) : Function.Surjective (division n m) := by
  intro a
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a.val : ℂ) (pow_pos (by decide : 0 < 2) n)
  have h : b ^ (2 ^ (n + m)) = 1 := by
    rw [pow_add, pow_mul, hb]
    exact (mem_rootsOfUnity' _ _).mp a.property
  exact ⟨rootsOfUnity.mkOfPowEq b h, rootsOfUnity.coe_injective hb⟩

/-- Level `n` is the finite constant scheme indexed by the `2^n`-th roots of unity. -/
def levels : ℕ ⥤ Over base where
  obj n := level (Index n)
  map f := reindex (inc f.le)
  map_id n := label_ext fun x => (label_comp (𝟙 (level (Index n))) (inc (le_refl n)) x)
  map_comp {n m l} f g := by
    apply label_ext
    intro x
    exact (label_comp (𝟙 (level (Index n))) (inc (f ≫ g).le) x).trans
      (((congrArg (inc g.le) (label_comp (𝟙 (level (Index n))) (inc f.le) x)).symm).trans
        (label_comp (reindex (inc f.le)) (inc g.le) x).symm)

private theorem fiber (n m : ℕ) :
    IsPullback (reindex (inc (Nat.le_add_right n m))) (toUnit (level (Index n)))
      (multiply base (level (Index (n + m))) (2 ^ n)) η[level (Index (n + m))] := by
  let i := inc (Nat.le_add_right n m)
  let N := 2 ^ n
  have killed (a : Index n) : i a ^ N = 1 := Subtype.ext a.property
  have pre {a : Index (n + m)} (h : a ^ N = 1) : ∃ x : Index n, i x = a :=
    ⟨⟨a.val, congrArg Subtype.val h⟩, rfl⟩
  have hker : reindex i ≫ multiply base (level (Index (n + m))) N = toUnit _ ≫ η[_] := by
    rw [multiplication_point]
    apply label_ext
    intro x
    change labels _ (reindex i ^ N) x = labels _ 1 x
    rw [map_pow, map_one]
    exact (congrArg (· ^ N) (label_comp (𝟙 _) i x)).trans (killed _)
  refine ⟨⟨hker⟩, ⟨PullbackCone.isLimitAux' _ (fun c => ?_)⟩⟩
  let s := Function.invFun i
  let lift := c.fst ≫ reindex s
  have hc : c.fst ^ N = 1 := by
    have hw := c.condition
    rw [multiplication_point] at hw
    exact hw.trans (congrArg (· ≫ _) (toUnit_unique c.snd (toUnit _)))
  have hi : lift ≫ reindex i = c.fst := by
    apply label_ext
    intro x
    have hk : (labels _ c.fst x) ^ N = 1 := by
      have hx := congrArg (fun t => labels _ t x) hc
      simpa only [map_pow, map_one, LocallyConstant.coe_pow, LocallyConstant.coe_one, Pi.one_apply,
        Pi.pow_apply] using hx
    exact (label_comp lift i x).trans ((congrArg i (label_comp c.fst s x)).trans
      (Function.invFun_eq (pre hk)))
  refine ⟨lift, hi, toUnit_unique _ _, fun {g} h _ => ?_⟩
  apply label_ext
  intro x
  have hinj : Function.Injective i := Subgroup.inclusion_injective _
  exact hinj ((label_comp g i x).symm.trans
    ((congrArg (fun t => points t x) (h.trans hi.symm)).trans (label_comp lift i x)))

private theorem factorLaw (n m : ℕ) : reindex (division n m) ≫ reindex (inc (Nat.le_add_left m n)) =
    (𝟙 (level (Index (n + m)))) ^ (2 ^ n) := by
    let A := Index (n + m)
    change reindex (division n m) ≫ reindex (inc _) = (𝟙 (level A)) ^ (2 ^ n)
    apply label_ext
    intro x
    rw [label_comp]
    have h := label_comp (𝟙 (level A)) (division n m) x
    change _ = labels _ ((𝟙 (level A)) ^ (2 ^ n)) x
    rw [map_pow]
    exact (congrArg (inc (Nat.le_add_left m n)) h).trans rfl

/-- The constant étale Prüfer 2-group over the field of two elements. -/
def etaleTower : PDivisibleGroup base 2 where
  levels := levels
  group n := inferInstanceAs (GrpObj (level (Index n)))
  commutative n := commLevel (Index n)
  finite n := Scheme.isFinite_constant_hom k (Index n)
  flat n := inferInstanceAs (Flat (level (Index n)).hom)
  presentation n := inferInstanceAs (LocallyOfFinitePresentation (level (Index n)).hom)
  height := LocallyConstant.const _ 1
  rank n s := (constant_rank (Index n) s).trans ((Complex.card_rootsOfUnity (2 ^ n)).trans
    (by simp))
  zero := by
    let X := level (Index 0)
    have hz : IsIso X.hom := (Scheme.Hom.isIso_iff_finrank_eq X.hom).mpr (by
      funext s
      exact (constant_rank (Index 0) s).trans (Complex.card_rootsOfUnity (2 ^ 0)))
    exact ⟨Over.isoMk (@asIso _ _ _ _ X.hom hz) (Category.comp_id _)⟩
  transition_group h := reindex_group (inc h)
  closed h := constant_closed (inc h) (Subgroup.inclusion_injective _)
  kernel n m := by exact fiber n m
  divide n m := reindex (division n m)
  divide_group n m := reindex_group (division n m)
  factor n m := by exact factorLaw n m
  divide_finite n m := constant_finite (reindex (division n m))
  divide_flat n m := by
    have he := constant_etale (reindex (division n m))
    exact inferInstanceAs (Flat (reindex (division n m)).left)
  divide_presentation n m := by
    have he := constant_etale (reindex (division n m))
    exact inferInstanceAs (LocallyOfFinitePresentation (reindex (division n m)).left)
  divide_surjective n m := by exact constant_surjective _ (division_surj n m)

end CartierFVTest
