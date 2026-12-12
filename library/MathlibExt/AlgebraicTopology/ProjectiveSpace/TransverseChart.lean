/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.Projectivization
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Topology.Category.TopPair.HomotopyEquiv
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import MathlibExt.Algebra.Homology.HomCochainComplex
import MathlibExt.AlgebraicTopology.SingularHomology.EilenbergSteenrod
import Mathlib.Topology.LocalAtTarget
import MathlibExt.Topology.Category.TopCat.Subspace

/-!
# Restricting a relative class to a transverse slice in complex projective space

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition at Hatcher's Cornell page,
  retrieved 12 Dec 2026 (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.2,
  proof of Theorem 3.19, pp. 220–221 (the affine chart and diagram (ii)).
-/

public noncomputable section

open Set Topology CategoryTheory HomologicalComplex AlgebraicTopology
open scoped LinearAlgebra.Projectivization

namespace Projectivization.TransverseChart

universe u

variable (E : Type u) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousSMul ℂ E]

abbrev domain := affineOpen (ContinuousLinearMap.fst ℂ ℂ E)

private lemma scale_ne {E : Type u} [Zero E] {a : ℂ} {x : E} (ha : a ≠ 0) : (a, x) ≠ 0 :=
  fun h => ha (congrArg Prod.fst h)

private def coords (p : domain E) : E := p.1.rep.1⁻¹ • p.1.rep.2

omit [ContinuousSMul ℂ E] in
private lemma coords_mk (a : ℂ) (x : E) (ha : a ≠ 0) :
    coords E ⟨mk ℂ (a, x) (scale_ne ha), (mk_mem_affineOpen ..).mpr ha⟩ = a⁻¹ • x := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℂ (a, x) (scale_ne ha)
  unfold coords
  dsimp only
  rw [← hc]
  change ((c : ℂ) * a)⁻¹ • ((c : ℂ) • x) = a⁻¹ • x
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ c.ne_zero, mul_one]

/-- **Affine coordinates at a complex projective point.** Let $E$ be a complex vector space
with a topology for which scalar multiplication is continuous (for instance a complex normed
space). The open set $U$ of lines $[a:x]$ in $\mathbb P(\mathbb C\oplus E)$ with $a\ne0$ is
homeomorphic to $E$: the coordinates are $a^{-1}x$, and the inverse sends $y\in E$ to $[1:y]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Theorem 3.19, pp. 220–221, for the finite-dimensional affine
chart, which is the special case $E=\mathbb C^n$; this general version is derived here. -/
def chart : domain E ≃ₜ E where
  toFun := coords E
  invFun x := ⟨mk ℂ (1, x) (scale_ne one_ne_zero), (mk_mem_affineOpen ..).mpr one_ne_zero⟩
  left_inv p := by
    apply Subtype.ext
    change mk ℂ (1, coords E p) _ = p.1
    conv_rhs => rw [← p.1.mk_rep]
    exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨p.1.rep.1⁻¹,
      Prod.ext (inv_mul_cancel₀ p.2) rfl⟩
  right_inv x := (coords_mk E 1 x one_ne_zero).trans (by simp)
  continuous_toFun := by
    let q := (domain E).restrictPreimage (mk' ℂ)
    apply (isOpenQuotientMap_mk'.restrictPreimage (domain E)).continuous_comp_iff.mp
    have eqn : coords E ∘ q = fun p => p.1.1.1⁻¹ • p.1.1.2 := by
      funext p
      have ha : p.1.1.1 ≠ 0 := (mk_mem_affineOpen ..).mp p.2
      exact coords_mk E _ _ ha
    change Continuous (coords E ∘ q)
    rw [eqn]
    exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
      (fun p => (mk_mem_affineOpen ..).mp p.2)).smul
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := (continuous_mk (continuous_const.prodMk continuous_id) _).subtype_mk _

lemma chart_symm_apply (x : E) :
    ((chart E).symm x).1 = mk ℂ (1, x) (fun h => one_ne_zero (congrArg Prod.fst h)) := by rfl

variable (V W : Type u) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousSMul ℂ V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousSMul ℂ W]

abbrev planeV : Set (ℙ ℂ (ℂ × V × W)) :=
  ((LinearMap.snd ℂ V W).comp (LinearMap.snd ℂ ℂ (V × W))).ker.projectivization

abbrev planeW : Set (ℙ ℂ (ℂ × V × W)) :=
  ((LinearMap.fst ℂ V W).comp (LinearMap.snd ℂ ℂ (V × W))).ker.projectivization

/-- **Two projective subspaces meet in a single coordinate point.** Let $V,W$ be complex
vector spaces with topologies for which scalar multiplication is continuous. In
$\mathbb P(\mathbb C\oplus V\oplus W)$ the projective subspaces
$\mathbb P(\mathbb C\oplus V\oplus0)$ and $\mathbb P(\mathbb C\oplus0\oplus W)$ have
intersection exactly $\{[1:0:0]\}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Theorem 3.19, pp. 220–221, for finite coordinate blocks,
which are the special case $V=\mathbb C^i$, $W=\mathbb C^j$; this general formulation is derived
here. -/
theorem inter_planes : planeV V W ∩ planeW V W = {((chart (V × W)).symm 0).1} := by
  ext p
  induction p using Projectivization.ind with | h z hz => ?_
  change z.2.2 = 0 ∧ z.2.1 = 0 ↔ mk ℂ z hz = mk ℂ (1, (0 : V × W)) _
  constructor
  · rintro ⟨hw, hv⟩
    have he : (0 : V × W) = z.2 := Prod.ext hv.symm hw.symm
    exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨z.1, Prod.ext (mul_one _) (by simpa using he)⟩
  · intro h
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp h
    rw [← ha]
    simp

/-- **Coordinate factors in the common affine chart.** Let $V,W$ be complex vector spaces
with topologies for which scalar multiplication is continuous. In the chart
$(v,w)\mapsto[1:v:w]$ of $\mathbb P(\mathbb C\oplus V\oplus W)$,
membership in the projective subspace with vanishing $W$ coordinate is equivalent to $w=0$;
membership in the subspace with vanishing $V$ coordinate is equivalent to $v=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, proof of Theorem 3.19, pp. 220–221, in finite dimensions, the special
case $V=\mathbb C^i$, $W=\mathbb C^j$. -/
theorem chart_planes (z : V × W) :
    (((chart (V × W)).symm z).1 ∈ planeV V W ↔ z.2 = 0) ∧
      (((chart (V × W)).symm z).1 ∈ planeW V W ↔ z.1 = 0) := ⟨Iff.rfl, Iff.rfl⟩

abbrev supportedPair := TopPair.ofSubset (X := TopCat.of (domain (V × W)))
  {p | p.1 ∉ planeW V W}

abbrev puncturedPair := TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)

private lemma off_iff (p : domain (V × W)) : p.1 ∉ planeW V W ↔ (chart (V × W) p).1 ≠ 0 := by
  simpa only [Homeomorph.symm_apply_apply] using not_congr (chart_planes V W (chart _ p)).2

/-- **A transverse slice to a coordinate projective subspace.** Let $V,W$ be complex vector
spaces with topologies for which scalar multiplication is continuous, and $[a:v:w]$ the homogeneous
coordinates in $\mathbb P(\mathbb C\oplus V\oplus W)$.
Let $U$ be the open set $a\ne0$ and $B$ the subspace $v=0$. The inclusion $v\mapsto[1:v:0]$ defines
a map of pairs $(V,V\setminus\{0\})\to(U,U\setminus B)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026, §3.2, proof of
Theorem 3.19, pp. 220–221, diagram (ii).
The map of pairs in this generality is constructed here. -/
def slice : puncturedPair V ⟶ supportedPair V W := by
  let f : TopCat.of V ⟶ TopCat.of (domain (V × W)) := TopCat.ofHom
    ⟨fun v => (chart _).symm (v, (0 : W)), (chart _).symm.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
  refine TopPair.ofHom f (subspaceMap f ?_) rfl
  intro v hv
  exact fun h => hv ((chart_planes V W (v, 0)).2.mp h)

private def project : supportedPair V W ⟶ puncturedPair V := by
  let f : TopCat.of (domain (V × W)) ⟶ TopCat.of V := TopCat.ofHom
    ⟨fun p => (chart _ p).1, continuous_fst.comp (chart _).continuous⟩
  refine TopPair.ofHom f (subspaceMap f ?_) rfl
  exact fun p hp => (off_iff V W p).mp hp

lemma slice_apply (v : V) :
    TopPair.Hom.fst (slice V W) v = (chart (V × W)).symm (v, 0) := by rfl

lemma range_slice : Set.range (TopPair.Hom.fst (slice V W)) = {p | p.1 ∈ planeV V W} := by
  change Set.range (fun v : V => (chart _).symm (v, (0 : W))) = _
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    exact (chart_planes V W (v, 0)).1.mpr rfl
  · intro hp
    let e := chart (V × W)
    have he : ((e.symm (e p)).1) ∈ planeV V W := (e.symm_apply_apply p).symm ▸ hp
    have hw := (chart_planes V W (e p)).1.mp he
    refine ⟨(e p).1, ?_⟩
    change e.symm ((e p).1, 0) = p
    rw [← hw, Prod.mk.eta]
    exact e.symm_apply_apply p

private def move (t : unitInterval) (p : domain (V × W)) : domain (V × W) :=
  (chart _).symm ((chart _ p).1, ((t : ℝ) : ℂ) • (chart _ p).2)

private lemma continuous_move : Continuous (fun z : unitInterval × domain (V × W) =>
    move V W z.1 z.2) := by
  unfold move
  apply (chart _).symm.continuous.comp
  exact ((continuous_fst.comp (chart _).continuous).comp continuous_snd).prodMk
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
      ((continuous_snd.comp (chart _).continuous).comp continuous_snd))

private lemma move_off (t : unitInterval) {p : domain (V × W)} (hp : p.1 ∉ planeW V W) :
    (move V W t p).1 ∉ planeW V W := by
  rw [off_iff] at hp ⊢
  simpa only [move, Homeomorph.apply_symm_apply] using hp

private lemma move_zero (p : domain (V × W)) :
    move V W 0 p = TopPair.Hom.fst (project V W ≫ slice V W) p := by
  change (chart _).symm (_, ((0 : ℝ) : ℂ) • _) = (chart _).symm ((chart _ p).1, (0 : W))
  simp

private lemma move_one (p : domain (V × W)) : move V W 1 p = p := by simp [move]

private def stretch : TopPair.Homotopy (project V W ≫ slice V W) (𝟙 _) where
  fst := {
    toFun := fun z => move V W z.1 z.2
    continuous_toFun := continuous_move V W
    map_zero_left := move_zero V W
    map_one_left := move_one V W }
  snd := {
    toFun := fun z => ⟨move V W z.1 z.2.1, move_off V W z.1 z.2.2⟩
    continuous_toFun := ((continuous_move V W).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun p => Subtype.ext (move_zero V W p.1)
    map_one_left := fun p => Subtype.ext (move_one V W p.1) }
  w := rfl

private lemma slice_project : slice V W ≫ project V W = 𝟙 _ := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact congrArg (Prod.fst : V × W → V) ((chart (V × W)).apply_symm_apply (p.1, (0 : W)))
  · apply ConcreteCategory.hom_ext
    intro p
    exact congrArg (Prod.fst : V × W → V) ((chart (V × W)).apply_symm_apply (p, (0 : W)))

/-- **Homotopy equivalence of a transverse slice and a supported chart.** For complex vector
spaces $V,W$ with topologies for which scalar multiplication is continuous, write $[a:v:w]$ for
coordinates in $\mathbb P(\mathbb C\oplus V\oplus W)$.
Let $U$ be the open set $a\ne0$ and $B$ the subspace $v=0$. The inclusion $v\mapsto[1:v:0]$ from the
punctured pair $(V,V\setminus\{0\})$ to $(U,U\setminus B)$ is a homotopy equivalence of pairs.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026, §3.2, proof of
Theorem 3.19, pp. 220–221, diagram (ii).
The homotopy equivalence of pairs is constructed here. -/
def sliceEquiv : TopPair.HomotopyEquiv (puncturedPair V) (supportedPair V W) where
  hom := slice V W
  inv := project V W
  homotopyHomInvId := (slice_project V W).symm ▸ TopPair.Homotopy.refl (𝟙 _)
  homotopyInvHomId := stretch V W

@[simp] lemma sliceEquiv_hom : (sliceEquiv V W).hom = slice V W := by rfl

lemma sliceEquiv_inv_apply (p : domain (V × W)) :
    TopPair.Hom.fst (sliceEquiv V W).inv p = (chart (V × W) p).1 := by rfl

/-- **Relative cohomology restriction to a transverse projective slice.** Let $V,W$ be complex
vector spaces with topologies for which scalar multiplication is continuous, with coordinates
$[a:v:w]$ on $\mathbb P(\mathbb C\oplus V\oplus W)$.
Let $U$ be the open set $a\ne0$ and $B$ the subspace $v=0$. For any abelian group $G$ and
any $k\ge0$, the inclusion
$v\mapsto[1:v:0]$ induces an isomorphism in relative singular cohomology
$H^k(U,U\setminus B;G)\to H^k(V,V\setminus\{0\};G)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026, §3.2, proof of
Theorem 3.19, pp. 220–221, diagram (ii).
The isomorphism in all degrees with arbitrary abelian coefficients is proved here. -/
theorem isIso_relativeCohomology_slice (G : AddCommGrpCat.{u}) (k : ℕ) :
    let f := (relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients).map
      (slice V W)
    IsIso (homologyMap ((homCochainComplexFunctor AddCommGrpCat G).map f.op) k) := by
  intro f
  let F := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients
  let e := sliceEquiv V W
  let h : _root_.HomotopyEquiv (F.obj _) (F.obj _) := {
    hom := F.map e.hom, inv := F.map e.inv
    homotopyHomInvId := by
      rw [← F.map_comp, ← F.map_id]
      exact relativeSingularChainMapHomotopy _ e.homotopyHomInvId
    homotopyInvHomId := by
      rw [← F.map_comp, ← F.map_id]
      exact relativeSingularChainMapHomotopy _ e.homotopyInvHomId }
  exact inferInstanceAs (IsIso ((h.mapHomCochainComplex G).toHomologyIso k).hom)

end Projectivization.TransverseChart
