/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Classes
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.DihedralClasses
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Normalize
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.PointGroups
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.ReflectionClasses
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.RotationClasses

/-!
# Classification of plane crystallographic groups

This file assembles the classification of the crystallographic groups of the plane up to affine
equivalence.

* `MathlibExt.Geometry.Wallpaper.exists_affConj_intModel_of_isIntegralGroup`: every integral group
  is conjugate, by an affine automorphism, to the integral model of one of the 17 wallpaper groups.
  Conjugating by an element of `GL₂(ℤ)` brings its point group to one of the 13 class
  representatives (`MathlibExt.Geometry.Wallpaper.exists_map_conj_eq_subgroup`), and each class is
  then treated by its cocycles.
* `MathlibExt.Geometry.Wallpaper.exists_affConj_intModel_of_isCrystallographicGroup`: hence every
  crystallographic group of the plane is affinely equivalent to one of the 17 models; with the
  invariants of `MathlibExt.Geometry.Wallpaper.WallpaperType.eq_of_affConj_intModel` this gives
  `there_are_17_wallpaper_groups` in `MathlibExt.Geometry.WallpaperGroups`.
-/

@[expose] public section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

/-- Conjugating an integral group by `M ∈ GL₂(ℤ)` gives an integral group whose point group is the
conjugate of the original one by `M`. -/
private theorem IsIntegralGroup.conjBy_affOfInt {Γ : Subgroup (AffineGroup 2)}
    (hΓ : IsIntegralGroup Γ) (M : GL (Fin 2) ℤ) :
    IsIntegralGroup (conjBy (affOfInt M 0) Γ) ∧
      pointGroup (conjBy (affOfInt M 0) Γ) = (pointGroup Γ).map (MulAut.conj M).toMonoidHom := by
  obtain ⟨t, ht, hΓt⟩ := hΓ.exists_eq_cocycleGroup
  have hfin := hΓ.finite_pointGroup
  rw [hΓt, conjBy_affOfInt_cocycleGroup] at *
  rw [pointGroup_cocycleGroup] at hfin
  refine ⟨isIntegralGroup_cocycleGroup _ ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hfin.image _
  · rw [pointGroup_cocycleGroup, pointGroup_cocycleGroup]

/-- **Classification of integral groups.** Let $\Gamma$ be an integral group of invertible affine
maps of $\mathbb{R}^2$. Then for some wallpaper label $w$ and some invertible affine map $\varphi$
of $\mathbb{R}^2$, $\varphi \Gamma \varphi^{-1} = \Gamma_w$, the integral model of $w$.

A group $\Gamma$ of invertible affine maps of $\mathbb{R}^2$ is integral if the linear part of each
of its elements is $x \mapsto A x$ for some $A \in \mathrm{GL}_2(\mathbb{Z})$, if it contains the
translation $x \mapsto x + v$ exactly when $v \in \mathbb{Z}^2$, and if its point group is finite;
the point group of $\Gamma$ is the set of the $A \in \mathrm{GL}_2(\mathbb{Z})$ such that some
element of $\Gamma$ has linear part $x \mapsto A x$.

The integral model of a wallpaper label $w$ is the group $\Gamma_w$ of the affine maps
$x \mapsto A x + t_w(A) + n$ of $\mathbb{R}^2$ with $A \in P_w$ and $n \in \mathbb{Z}^2$, where
$P_w \le \mathrm{GL}_2(\mathbb{Z})$ is the subgroup of the matrices in the representative list of
the point-group label of $w$ (p1 $\mapsto c_1$, p2 $\mapsto c_2$, pm, pg $\mapsto d_{1p}$, cm
$\mapsto d_{1c}$, pmm, pmg, pgg $\mapsto d_{2p}$, cmm $\mapsto d_{2c}$, p4 $\mapsto c_4$, p4m, p4g
$\mapsto d_4$, p3 $\mapsto c_3$, p3m1 $\mapsto d_{3b}$, p31m $\mapsto d_{3a}$, p6 $\mapsto c_6$, p6m
$\mapsto d_6$), and $t_w \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ sends the matrices of
determinant $-1$ to $(a/2, b/2)$ and all other matrices to $0$, where $(a, b)$ is $(1, 0)$ for pg
and pmg, $(1, 1)$ for pgg and p4g, and $(0, 0)$ for the other thirteen labels. A wallpaper label is
one of the seventeen symbols p1, p2, pm, pg, cm, pmm, pmg, pgg, cmm, p4, p4m, p4g, p3, p3m1, p31m,
p6 and p6m. A point-group label is one of the thirteen symbols $c_1$, $c_2$, $c_3$, $c_4$, $c_6$,
$d_{1p}$, $d_{1c}$, $d_{2p}$, $d_{2c}$, $d_{3a}$, $d_{3b}$, $d_4$, $d_6$, each with a fixed list of
$2 \times 2$ integer matrices, its representative.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem exists_affConj_intModel_of_isIntegralGroup {Γ : Subgroup (AffineGroup 2)}
    (hΓ : IsIntegralGroup Γ) : ∃ w : WallpaperType, AffConj Γ w.intModel := by
  obtain ⟨M, c, hc⟩ := exists_map_conj_eq_subgroup _ hΓ.finite_pointGroup
  obtain ⟨hΓ', hP'⟩ := hΓ.conjBy_affOfInt M
  rw [hc] at hP'
  have h : AffConj Γ (conjBy (affOfInt M 0) Γ) := ⟨_, rfl⟩
  cases c with
  | c1 => exact ⟨.p1, h.trans (affConj_of_pointGroup_eq_c1 hΓ' hP')⟩
  | c2 => exact ⟨.p2, h.trans (affConj_of_pointGroup_eq_c2 hΓ' hP')⟩
  | c3 => exact ⟨.p3, h.trans (affConj_of_pointGroup_eq_c3 hΓ' hP')⟩
  | c4 => exact ⟨.p4, h.trans (affConj_of_pointGroup_eq_c4 hΓ' hP')⟩
  | c6 => exact ⟨.p6, h.trans (affConj_of_pointGroup_eq_c6 hΓ' hP')⟩
  | d1p =>
    rcases affConj_of_pointGroup_eq_d1p hΓ' hP' with h' | h'
    exacts [⟨.pm, h.trans h'⟩, ⟨.pg, h.trans h'⟩]
  | d1c => exact ⟨.cm, h.trans (affConj_of_pointGroup_eq_d1c hΓ' hP')⟩
  | d2p =>
    rcases affConj_of_pointGroup_eq_d2p hΓ' hP' with h' | h' | h'
    exacts [⟨.pmm, h.trans h'⟩, ⟨.pmg, h.trans h'⟩, ⟨.pgg, h.trans h'⟩]
  | d2c => exact ⟨.cmm, h.trans (affConj_of_pointGroup_eq_d2c hΓ' hP')⟩
  | d3a => exact ⟨.p31m, h.trans (affConj_of_pointGroup_eq_d3a hΓ' hP')⟩
  | d3b => exact ⟨.p3m1, h.trans (affConj_of_pointGroup_eq_d3b hΓ' hP')⟩
  | d4 =>
    rcases affConj_of_pointGroup_eq_d4 hΓ' hP' with h' | h'
    exacts [⟨.p4m, h.trans h'⟩, ⟨.p4g, h.trans h'⟩]
  | d6 => exact ⟨.p6m, h.trans (affConj_of_pointGroup_eq_d6 hΓ' hP')⟩

/-- **Every plane crystallographic group is conjugate to an integral model.** Let $G$ be a
crystallographic group of isometries of the Euclidean plane $\mathbb{R}^2$, and let $\Gamma$ be the
group of the elements of $G$ viewed as affine maps. Then for some wallpaper label $w$ and some
invertible affine map $\varphi$ of $\mathbb{R}^2$, $\varphi \Gamma \varphi^{-1} = \Gamma_w$, the
integral model of $w$.

A group $G$ of isometries of $\mathbb{R}^2$ is crystallographic if for every point $x$ and every
$\varepsilon > 0$ only finitely many $g \in G$ satisfy
$\operatorname{dist}(g x, x) \le \varepsilon$, and if $G$ contains the translations by two linearly
independent vectors. An isometry of $\mathbb{R}^2$ is here an affine bijection of $\mathbb{R}^2$
onto itself that preserves the Euclidean distance.

The integral model of a wallpaper label $w$ is the group $\Gamma_w$ of the affine maps
$x \mapsto A x + t_w(A) + n$ of $\mathbb{R}^2$ with $A \in P_w$ and $n \in \mathbb{Z}^2$, where
$P_w \le \mathrm{GL}_2(\mathbb{Z})$ is the subgroup of the matrices in the representative list of
the point-group label of $w$ (p1 $\mapsto c_1$, p2 $\mapsto c_2$, pm, pg $\mapsto d_{1p}$, cm
$\mapsto d_{1c}$, pmm, pmg, pgg $\mapsto d_{2p}$, cmm $\mapsto d_{2c}$, p4 $\mapsto c_4$, p4m, p4g
$\mapsto d_4$, p3 $\mapsto c_3$, p3m1 $\mapsto d_{3b}$, p31m $\mapsto d_{3a}$, p6 $\mapsto c_6$, p6m
$\mapsto d_6$), and $t_w \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ sends the matrices of
determinant $-1$ to $(a/2, b/2)$ and all other matrices to $0$, where $(a, b)$ is $(1, 0)$ for pg
and pmg, $(1, 1)$ for pgg and p4g, and $(0, 0)$ for the other thirteen labels. A wallpaper label is
one of the seventeen symbols p1, p2, pm, pg, cm, pmm, pmg, pgg, cmm, p4, p4m, p4g, p3, p3m1, p31m,
p6 and p6m. A point-group label is one of the thirteen symbols $c_1$, $c_2$, $c_3$, $c_4$, $c_6$,
$d_{1p}$, $d_{1c}$, $d_{2p}$, $d_{2c}$, $d_{3a}$, $d_{3b}$, $d_4$, $d_6$, each with a fixed list of
$2 \times 2$ integer matrices, its representative.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem exists_affConj_intModel_of_isCrystallographicGroup {G : Subgroup (EuclideanIsom 2)}
    (hG : IsCrystallographicGroup G) : ∃ w : WallpaperType, AffConj (toAff G) w.intModel := by
  obtain ⟨Γ, hΓ, hGΓ⟩ := exists_affConj_isIntegralGroup hG
  obtain ⟨w, hw⟩ := exists_affConj_intModel_of_isIntegralGroup hΓ
  exact ⟨w, hGΓ.trans hw⟩

end MathlibExt.Geometry.Wallpaper
