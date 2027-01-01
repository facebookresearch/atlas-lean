/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Interval
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Resolution

/-!
# Descent of an interval contraction

For simplicial modules over a simplicial commutative algebra, suppose an interval pairing
joins the round trip from `U` through `W` to the identity on `U`. Tensor with a second factor.
Given a shuffle algebra functor and a cofibrant module identified equivariantly with the
normalization of that factor, the homotopy descends to the balanced tensor. In consecutive
degrees, existence of comparison cone primitives for `W` implies existence for `U`.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Interval.Contraction

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V W : Family R}
    {p : U.Hom W} {s : W.Hom U} (H : Contraction p s)
    {N : ShuffleAlgebraFunctor k} (P : Coefficients N V) {i j : ℤ}

private def tensorAction (V : Family R) : Pairing (line R) (U.tensor V) (U.tensor V) where
  app n := (LinearMap.rTensorHom (V.val.obj n)).comp (H.act.app n)
  natural {n m} f a z := by
    induction z using Family.tensor_induction with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul x y =>
      change (U.tensor V).val.map f ((U.tmul V).app n (H.act.app n a x) y) = _
      rw [(U.tmul V).natural, H.act.natural, (U.tmul V).natural]
      rfl

/-- Given a simplicial interval contraction from the round trip through `W` to the identity on
`U`, tensor both maps and the contraction with any simplicial module over the same simplicial
commutative algebra. -/
@[no_expose] def tensor (V : Family R) : Contraction (p.tensor V) (s.tensor V) where
  act := H.tensorAction V
  start n z := by
    induction z using Family.tensor_induction with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul x y =>
      change (U.tmul V).app n (H.act.app n (Family.basis (SSet.stdSimplex.const 1 0 n) 1) x) y = _
      rw [H.start, Family.Hom.tensor_tmul, Family.Hom.tensor_tmul]
  finish n z := by
    induction z using Family.tensor_induction with
    | add x y hx hy => rw [map_add, hx, hy]
    | tmul x y =>
      change (U.tmul V).app n (H.act.app n (Family.basis (SSet.stdSimplex.const 1 1 n) 1) x) y = _
      rw [H.finish]

private theorem right {a b c : ℤ} (h : a + b = c)
    (x : (normalizeModule U.val).X a) (z : (N.functor.obj R).X.X b) :
    H.hom N (show c - 1 + 1 = c by omega)
      ((U.right N).f c (tensorElement _ _ h x z)) =
    (U.right N).f (c-1) (tensorElement _ _ (show a - 1 + b = c - 1 by omega)
      (H.hom N (show a - 1 + 1 = a by omega) x) z) := by
  rw [Family.right_apply, Family.right_apply]
  exact (H.act.shuffle_right N (show -1 + a = a - 1 by omega) h
    (show a - 1 + b = c - 1 by omega) (edge R) x ((N.model R).complexIso.hom.f b z)).symm

private def pairHom (h : i + 1 = j) (a b : ℤ) (e : a + b = j) :
    (normalizeModule U.val).X a →ₗ[k]
      (value _ (vertex (N.functor.obj R)) P.M.obj).X b →ₗ[k] (P.tensor U).X i :=
  (Balanced.pair (U.right N) P.L.map (show a - 1 + b = i by omega)).comp
    (H.hom N (show a - 1 + 1 = a by omega))

private lemma balance (h : i + 1 = j) :
    Balanced.IsBalanced (U.right N) P.L.map j (H.pairHom P h) := by
  intro a b c d e ha hb hc x z y
  change Balanced.pair (U.right N) P.L.map (show d - 1 + c = i by omega)
    (H.hom N (by omega) ((U.right N).f d (tensorElement _ _ ha x z))) y = _
  rw [H.right]
  exact Balanced.pair_balance (U.right N) P.L.map (show a - 1 + b = d - 1 by omega)
    hb (show d - 1 + c = i by omega) _ _ _

/-- Given a simplicial interval contraction, a shuffle functor and cofibrant coefficients
equivariantly identified with the normalized second factor, descend the contraction to the
balanced tensor from degree `j` to `i` for `i + 1 = j`. -/
@[no_expose] def balanced (h : i + 1 = j) :
    (P.tensor U).X j ⟶ (P.tensor U).X i :=
  Balanced.desc (U.right N) P.L.map _ (H.balance P h)

/-- Given a simplicial interval contraction, a shuffle functor and equivariantly identified
cofibrant coefficients, the balanced homotopy sends a generator of bidegree `(a,b)` to the pair
with the homotopy applied to the first input when `a+b = j`, `i+1 = j` and `c+1 = a`. Its new
bidegree is `(c,b)`. -/
theorem balanced_pair (h : i + 1 = j) {a b c : ℤ} (ha : c + 1 = a) (e : a + b = j)
    (x : (normalizeModule U.val).X a) (y : (value _ _ P.M.obj).X b) :
    H.balanced P h (Balanced.pair (U.right N) P.L.map e x y) =
      Balanced.pair (U.right N) P.L.map (show c + b = i by omega) (H.hom N ha x) y := by
  obtain rfl : c = a - 1 := by omega
  exact Balanced.desc_pair _ _ _ (H.balance P h) _ x y

/-- Given a simplicial interval contraction, a shuffle functor and equivariantly identified
cofibrant coefficients, the balanced homotopy satisfies `dH + Hd = id - s p` on every element
of degree `j` for `i + 1 = j`, with the round trip induced by the simplicial maps. -/
theorem balanced_d (h : i + 1 = j) (x : (P.tensor U).X j) :
    (P.tensor U).d i j (H.balanced P h x) +
      H.balanced P rfl ((P.tensor U).d j (j + 1) x) =
    x - (P.map s).f j ((P.map p).f j x) := by
  subst j
  suffices he : H.balanced P rfl ≫ (P.tensor U).d i (i + 1) +
      (P.tensor U).d (i + 1) (i + 1 + 1) ≫ H.balanced P rfl =
        𝟙 _ - (P.map p).f (i + 1) ≫ (P.map s).f (i + 1) from
    ConcreteCategory.congr_hom he x
  apply Balanced.hom_ext (U.right N) P.L.map
  intro a b e u v
  obtain ⟨c, rfl⟩ : ∃ c : ℤ, a = c + 1 := ⟨a - 1, by omega⟩
  simp only [ModuleCat.hom_add, ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
  rw [H.balanced_pair P rfl rfl, Balanced.d_pair, Balanced.d_pair, map_add, map_zsmul_unit,
    H.balanced_pair P rfl rfl, H.balanced_pair P rfl rfl, Coefficients.map,
    Coefficients.map, Balanced.mapLeft_pair, Balanced.mapLeft_pair]
  have he := congrArg (fun w => Balanced.pair (U.right N) P.L.map e w v) (H.hom_d N rfl u)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at he
  rw [← he, Int.negOnePow_succ, Units.neg_smul]
  abel

include H in
/-- Given a shuffle functor and equivariantly identified cofibrant coefficients, suppose a
simplicial interval pairing joins the round trip through `W` to the identity on `U`. If cone
primitives exist for the comparison on `W` at `(i,j,t)` with `i+1 = j` and `j+1 = t`, they
exist for the comparison on `U` there. -/
theorem transfer {t : ℤ} (hi : i + 1 = j) (hj : j + 1 = t)
    (h : ConeExact (P.comparison W) i j t) : ConeExact (P.comparison U) i j t := by
  subst t
  refine ConeExact.transfer (P.map p) (Moore.map (p.tensor V).val) (P.map s)
    (Moore.map (s.tensor V).val) (P.comparison_natural p).symm (P.comparison_natural s).symm
    ?_ ?_ h
  · intro x hx
    exact ⟨H.balanced P rfl x, by simpa only [hx, map_zero, add_zero] using H.balanced_d P rfl x⟩
  · intro y hy
    refine ⟨(H.tensor V).hom N hi y, ?_⟩
    simpa only [hy, map_zero, add_zero] using (H.tensor V).hom_d N hi y

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Interval.Contraction
