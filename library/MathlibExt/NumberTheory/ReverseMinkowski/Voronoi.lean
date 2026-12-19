/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import MathlibExt.NumberTheory.ReverseMinkowski.LatticeMass
import MathlibExt.NumberTheory.ReverseMinkowski.Sublattice
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Voronoi cells of lattices

For a `ℤ`-submodule `L` of a finite-dimensional real inner product space `E`, the Voronoi cell
`voronoiCell L` is the set of points at least as close to `0` as to every point of `L`. This file
proves the facts about Voronoi cells used in the proof of the reverse Minkowski theorem of Regev
and Stephens-Davidowitz (not read; unverified).

## Main results

* `MathlibExt.GeometryOfNumbers.mem_voronoiCell_iff_norm_le`: `x` lies in the Voronoi cell iff
  `‖x‖ ≤ ‖x - y‖` for every lattice vector `y`.
* Basic properties: the Voronoi cell is convex, closed, measurable, symmetric, contains
  `closedBall 0 (r / 2)` when every nonzero lattice vector has norm at least `r`, has a null
  frontier, and is compact for a full-rank lattice.
* `MathlibExt.GeometryOfNumbers.exists_sub_mem_voronoiCell`: the translates of the Voronoi cell
  by a discrete lattice cover the space.
* `MathlibExt.GeometryOfNumbers.volume_voronoiCell_inter_vadd`: distinct translates meet in a
  null set.
* `MathlibExt.GeometryOfNumbers.isAddFundamentalDomain_voronoiCell` and
  `MathlibExt.GeometryOfNumbers.volume_voronoiCell`: the Voronoi cell of a full-rank lattice is a
  fundamental domain, of volume the covolume of the lattice;
  `MathlibExt.GeometryOfNumbers.volume_voronoiCell_eq_latticeDet` restates this volume as the
  determinant of the lattice.
* `MathlibExt.GeometryOfNumbers.latticeMass_mul_gaussMass_voronoiCell_le`: the inequality
  `ρ_s(L) γ_s(V(L)) ≤ 1` (Lemma 4.1 of Regev and Stephens-Davidowitz (not read; unverified)), here
  for every `ℤ`-submodule.
* `MathlibExt.GeometryOfNumbers.gaussMass_le_gaussMass_voronoiCell`: among null-measurable sets
  whose nonzero lattice translates meet them in null sets, the Voronoi cell has the largest
  Gaussian mass.
* `MathlibExt.GeometryOfNumbers.gaussMass_voronoiCell_mul_le`: for a primitive sublattice `L'`
  of `L`, the product of the Gaussian masses of the Voronoi cells of `L'` (in the span `W` of
  `L'`) and of the quotient lattice `L / L'` (in `Wᗮ`) is at most the Gaussian mass of the
  Voronoi cell of `L`.
* Transport: `voronoiCell_map`, `gaussMass_image`, `voronoiCell_comap`.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024; arXiv:1611.05979v6, Section 2.5, Lemma 4.1 and the proof of Proposition 4.14
  (numbering of arXiv v6) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real MeasureTheory Function
open scoped RealInnerProductSpace ENNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Basic properties -/

/-- Let $E$ be a real inner product space, $L \subseteq E$ a $\mathbb{Z}$-submodule, and $x \in E$.
Then $x \in \mathcal{V}(L)$ if and only if $\lVert x\rVert \le \lVert x - y\rVert$ for every
$y \in L$, where the Voronoi cell $\mathcal{V}(L)$ of $L$ is the set of $u \in E$ with
$\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem mem_voronoiCell_iff_norm_le {L : Submodule ℤ E} {x : E} :
    x ∈ voronoiCell L ↔ ∀ y ∈ L, ‖x‖ ≤ ‖x - y‖ := by
  simp only [voronoiCell, Set.mem_ofPred_eq]
  refine forall₂_congr fun y _ => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

/-- Let $E$ be a real inner product space and $L \subseteq E$ a $\mathbb{Z}$-submodule. Then
$0 \in \mathcal{V}(L)$, where the Voronoi cell $\mathcal{V}(L)$ of $L$ is the set of $u \in E$ with
$\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem zero_mem_voronoiCell (L : Submodule ℤ E) : (0 : E) ∈ voronoiCell L := by
  intro y _
  rw [inner_zero_left]
  positivity

/-- Let $E$ be a real inner product space and $L \subseteq E$ a $\mathbb{Z}$-submodule. Then
$\mathcal{V}(L)$ is convex, where the Voronoi cell $\mathcal{V}(L)$ of $L$ is the set of $u \in E$
with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem convex_voronoiCell (L : Submodule ℤ E) : Convex ℝ (voronoiCell L) := by
  intro x hx z hz a b ha hb hab y hy
  have h1 := mul_le_mul_of_nonneg_left (hx y hy) ha
  have h2 := mul_le_mul_of_nonneg_left (hz y hy) hb
  obtain rfl : b = 1 - a := by linarith
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith

/-- Let $E$ be a real inner product space and $L \subseteq E$ a $\mathbb{Z}$-submodule. Then
$\mathcal{V}(L)$ is closed, where the Voronoi cell $\mathcal{V}(L)$ of $L$ is the set of $u \in E$
with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem isClosed_voronoiCell (L : Submodule ℤ E) : IsClosed (voronoiCell L) := by
  have : voronoiCell L = ⋂ y : L, {x : E | ⟪x, (y : E)⟫ ≤ ‖(y : E)‖ ^ 2 / 2} := by
    ext x
    simp [voronoiCell]
  rw [this]
  exact isClosed_iInter fun y => isClosed_le (continuous_id.inner continuous_const)
    continuous_const

/-- Let $E$ be a real inner product space, $L \subseteq E$ a $\mathbb{Z}$-submodule, and
$x \in \mathcal{V}(L)$. Then $-x \in \mathcal{V}(L)$, where the Voronoi cell $\mathcal{V}(L)$ of $L$
is the set of $u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem neg_mem_voronoiCell {L : Submodule ℤ E} {x : E} (hx : x ∈ voronoiCell L) :
    -x ∈ voronoiCell L := by
  intro y hy
  have := hx (-y) (L.neg_mem hy)
  rw [inner_neg_right, norm_neg] at this
  rw [inner_neg_left]
  linarith

/-- Let $E$ be a real inner product space and $L \subseteq E$ a $\mathbb{Z}$-submodule. Then
$\{-x : x \in \mathcal{V}(L)\} = \mathcal{V}(L)$, where the Voronoi cell $\mathcal{V}(L)$ of $L$ is
the set of $u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem neg_image_voronoiCell (L : Submodule ℤ E) :
    Neg.neg '' voronoiCell L = voronoiCell L := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact neg_mem_voronoiCell hz
  · intro hx
    exact ⟨-x, neg_mem_voronoiCell hx, neg_neg x⟩

/-- Let $E$ be a real inner product space, $L \subseteq E$ a $\mathbb{Z}$-submodule, and $r$ a real
number with $\lVert y\rVert \ge r$ for every nonzero $y \in L$. Then the closed ball
$\{x : \lVert x\rVert \le r/2\}$ is contained in $\mathcal{V}(L)$, where the Voronoi cell
$\mathcal{V}(L)$ of $L$ is the set of $u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$
for all $z \in L$. -/
theorem closedBall_subset_voronoiCell {L : Submodule ℤ E} {r : ℝ}
    (h : ∀ y ∈ L, y ≠ 0 → r ≤ ‖y‖) : Metric.closedBall (0 : E) (r / 2) ⊆ voronoiCell L := by
  intro x hx y hy
  rw [mem_closedBall_zero_iff] at hx
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have hr := h y hy hy0
    calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ (‖y‖ / 2) * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = ‖y‖ ^ 2 / 2 := by ring

omit [InnerProductSpace ℝ E] in
private lemma vadd_set_eq_preimage (y : E) (S : Set E) :
    y +ᵥ S = (fun x => -y + x) ⁻¹' S := by
  ext x
  simp [Set.mem_vadd_set_iff_neg_vadd_mem]

/-- Let $E$ be a real inner product space, $L \subseteq E$ a $\mathbb{Z}$-submodule, and $y \in L$
with $y \neq 0$. Then every point of $\mathcal{V}(L) \cap (y + \mathcal{V}(L))$ lies on the frontier
(topological boundary) of $\mathcal{V}(L)$, where the Voronoi cell $\mathcal{V}(L)$ of $L$ is the
set of $u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem voronoiCell_inter_vadd_subset_frontier {L : Submodule ℤ E} {y : E} (hy : y ∈ L)
    (hy0 : y ≠ 0) : voronoiCell L ∩ (y +ᵥ voronoiCell L) ⊆ frontier (voronoiCell L) := by
  rintro x ⟨hx, hxy⟩
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hxy
  refine ⟨subset_closure hx, fun hint => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set t : ℝ := ε / (2 * ‖y‖) with ht_def
  have ht : 0 < t := by positivity
  have hty : t * ‖y‖ = ε / 2 := by
    rw [ht_def]
    field_simp
  have hmem : x + t • y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, hty]
    linarith
  have h1 := interior_subset (hball hmem) y hy
  have h2 := hxy (-y) (L.neg_mem hy)
  simp only [inner_add_left, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_neg] at h1 h2
  have : 0 < t * ‖y‖ ^ 2 := by positivity
  linarith

variable [FiniteDimensional ℝ E]

private lemma finite_closedBall_inter (L : Submodule ℤ E) [DiscreteTopology L] (x : E) (R : ℝ) :
    (Metric.closedBall x R ∩ (L : Set E)).Finite := by
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall ?_
  rw [← Submodule.coe_toAddSubgroup]
  exact AddSubgroup.isClosed_of_discreteTopology

/-- **Covering.** Let $E$ be a finite-dimensional real inner product space, $L \subseteq E$ a
discrete $\mathbb{Z}$-submodule, and $x \in E$. Then there is $y \in L$ with
$x - y \in \mathcal{V}(L)$, where the Voronoi cell $\mathcal{V}(L)$ of $L$ is the set of $u \in E$
with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem exists_sub_mem_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] (x : E) :
    ∃ y ∈ L, x - y ∈ voronoiCell L := by
  set S := Metric.closedBall x ‖x‖ ∩ (L : Set E)
  have h0 : (0 : E) ∈ S := ⟨by simp, L.zero_mem⟩
  obtain ⟨y, hyS, hymin⟩ :=
    Set.exists_min_image S (fun z => ‖x - z‖) (finite_closedBall_inter L x ‖x‖) ⟨0, h0⟩
  refine ⟨y, hyS.2, mem_voronoiCell_iff_norm_le.2 fun z hz => ?_⟩
  rw [sub_sub]
  by_cases hz' : y + z ∈ Metric.closedBall x ‖x‖
  · exact hymin (y + z) ⟨hz', L.add_mem hyS.2 hz⟩
  · have hle : ‖x - y‖ ≤ ‖x‖ := by simpa using hymin 0 h0
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hz'
    linarith

/-- Let $E$ be a finite-dimensional real inner product space and $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule of full rank (its real span is $E$). Then $\mathcal{V}(L)$ is bounded, where
the Voronoi cell $\mathcal{V}(L)$ of $L$ is the set of $u \in E$ with
$\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem isBounded_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Bornology.IsBounded (voronoiCell L) := by
  obtain ⟨b, hb⟩ : ∃ b : Basis (Module.Free.ChooseBasisIndex ℤ L) ℝ E,
      Submodule.span ℤ (Set.range b) = L :=
    ⟨_, (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ⟩
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := ∑ i, ‖b i‖)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have hspan : ∀ v ∈ Submodule.span ℤ (Set.range b), v ∈ L := fun v hv => by rwa [hb] at hv
  have hmem : (ZSpan.floor b x : E) ∈ L := hspan _ (ZSpan.floor b x).2
  calc ‖x‖ ≤ ‖x - ZSpan.floor b x‖ := mem_voronoiCell_iff_norm_le.1 hx _ hmem
    _ = ‖ZSpan.fract b x‖ := by rw [ZSpan.fract_apply]
    _ ≤ ∑ i, ‖b i‖ := ZSpan.norm_fract_le b x

/-- Let $E$ be a finite-dimensional real inner product space and $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule of full rank (its real span is $E$). Then $\mathcal{V}(L)$ is compact, where
the Voronoi cell $\mathcal{V}(L)$ of $L$ is the set of $u \in E$ with
$\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem isCompact_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsCompact (voronoiCell L) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_voronoiCell L) (isBounded_voronoiCell L)

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Let $E$ be a real inner product space, with its Borel sets, and $L \subseteq E$ a
$\mathbb{Z}$-submodule. Then $\mathcal{V}(L)$ is a Borel set, where the Voronoi cell
$\mathcal{V}(L)$ of $L$ is the set of $u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$
for all $z \in L$. -/
theorem measurableSet_voronoiCell (L : Submodule ℤ E) : MeasurableSet (voronoiCell L) :=
  (isClosed_voronoiCell L).measurableSet

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure, and
$L \subseteq E$ a $\mathbb{Z}$-submodule. Then the frontier (topological boundary) of
$\mathcal{V}(L)$ has volume $0$, where the Voronoi cell $\mathcal{V}(L)$ of $L$ is the set of
$u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem volume_frontier_voronoiCell (L : Submodule ℤ E) :
    volume (frontier (voronoiCell L)) = 0 :=
  (convex_voronoiCell L).addHaar_frontier volume

private lemma volume_vadd (y : E) (T : Set E) : volume (y +ᵥ T) = volume T := by
  rw [vadd_set_eq_preimage]
  exact measure_preimage_add _ _ _

private lemma nullMeasurableSet_vadd {T : Set E} (hT : NullMeasurableSet T) (y : E) :
    NullMeasurableSet (y +ᵥ T) := by
  rw [vadd_set_eq_preimage]
  exact hT.preimage (measurePreserving_add_left volume (-y)).quasiMeasurePreserving

/-- **Packing.** Let $E$ be a finite-dimensional real inner product space, with its volume measure,
$L \subseteq E$ a $\mathbb{Z}$-submodule, and $y \in L$ with $y \neq 0$. Then
$\mathcal{V}(L) \cap (y + \mathcal{V}(L))$ has volume $0$, where the Voronoi cell $\mathcal{V}(L)$
of $L$ is the set of $u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$.
-/
theorem volume_voronoiCell_inter_vadd {L : Submodule ℤ E} {y : E} (hy : y ∈ L) (hy0 : y ≠ 0) :
    volume (voronoiCell L ∩ (y +ᵥ voronoiCell L)) = 0 :=
  measure_mono_null (voronoiCell_inter_vadd_subset_frontier hy hy0)
    (volume_frontier_voronoiCell L)

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure (the volume of
an arbitrary set being its outer measure), $L \subseteq E$ a $\mathbb{Z}$-submodule, and
$S \subseteq E$ a set such that $S \cap (y + S)$ has volume $0$ for every nonzero $y \in L$. Then
$(y + S) \cap (z + S)$ has volume $0$ for all distinct $y, z \in L$. -/
theorem volume_vadd_inter_vadd {L : Submodule ℤ E} {S : Set E}
    (hS : ∀ y ∈ L, y ≠ 0 → volume (S ∩ (y +ᵥ S)) = 0) {y z : E} (hy : y ∈ L) (hz : z ∈ L)
    (hyz : y ≠ z) : volume ((y +ᵥ S) ∩ (z +ᵥ S)) = 0 := by
  have h : (y +ᵥ S) ∩ (z +ᵥ S) = y +ᵥ (S ∩ ((-y + z) +ᵥ S)) := by
    rw [Set.vadd_set_inter, vadd_vadd, add_neg_cancel_left]
  rw [h, volume_vadd]
  exact hS _ (L.add_mem (L.neg_mem hy) hz) fun h => hyz (neg_add_eq_zero.1 h)

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure, and
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule, not necessarily of full rank. Then
$\mathcal{V}(L)$ is a fundamental domain for the action of $L$ on $E$ by translations: it is
measurable, almost every point of $E$ lies in some translate $y + \mathcal{V}(L)$ with $y \in L$,
and two distinct translates meet in a set of volume $0$, where the Voronoi cell $\mathcal{V}(L)$ of
$L$ is the set of $u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem isAddFundamentalDomain_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] :
    IsAddFundamentalDomain L (voronoiCell L) volume where
  nullMeasurableSet := (measurableSet_voronoiCell L).nullMeasurableSet
  ae_covers := Filter.Eventually.of_forall fun x => by
    obtain ⟨y, hy, hxy⟩ := exists_sub_mem_voronoiCell L x
    refine ⟨⟨-y, L.neg_mem hy⟩, ?_⟩
    rw [Submodule.vadd_def, vadd_eq_add, neg_add_eq_sub]
    exact hxy
  aedisjoint := fun g h hgh => by
    have hne : (g : E) ≠ (h : E) := fun e => hgh (Subtype.ext e)
    exact volume_vadd_inter_vadd (fun y hy hy0 => volume_voronoiCell_inter_vadd hy hy0)
      g.2 h.2 hne

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure, and
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule of full rank (its real span is $E$). Then the
volume of $\mathcal{V}(L)$ is the covolume of $L$, the volume of a fundamental domain for the action
of $L$ on $E$ by translations, where the Voronoi cell $\mathcal{V}(L)$ of $L$ is the set of
$u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem volume_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    volume (voronoiCell L) = ENNReal.ofReal (ZLattice.covolume L) := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
    (isAddFundamentalDomain_voronoiCell L), measureReal_def,
    ENNReal.ofReal_toReal (isBounded_voronoiCell L).measure_lt_top.ne]

/-- Let $E$ be a finite-dimensional real inner product space, with its volume measure, and
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule of full rank (its real span is $E$). Then the
volume of $\mathcal{V}(L)$ is $\det L$, where the Voronoi cell $\mathcal{V}(L)$ of $L$ is the set of
$u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$, and $\det$ denotes
the determinant of a lattice (the square root of the determinant of the Gram matrix of a
$\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not
discrete). -/
theorem volume_voronoiCell_eq_latticeDet (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : volume (voronoiCell L) = ENNReal.ofReal (latticeDet L) := by
  rw [latticeDet_eq_covolume L, volume_voronoiCell L]

/-! ### The Gaussian measure -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma two_mul_gaussWeight_le (s : ℝ) (y t : E) :
    2 * (gaussWeight s y * gaussWeight s t) ≤ gaussWeight s (y + t) + gaussWeight s (y - t) := by
  unfold gaussWeight
  have h1 : -π * ‖y + t‖ ^ 2 / s ^ 2 =
      -π * ‖y‖ ^ 2 / s ^ 2 + -π * ‖t‖ ^ 2 / s ^ 2 + -(2 * π * ⟪y, t⟫ / s ^ 2) := by
    rw [norm_add_sq_real]
    ring
  have h2 : -π * ‖y - t‖ ^ 2 / s ^ 2 =
      -π * ‖y‖ ^ 2 / s ^ 2 + -π * ‖t‖ ^ 2 / s ^ 2 + 2 * π * ⟪y, t⟫ / s ^ 2 := by
    rw [norm_sub_sq_real]
    ring
  rw [h1, h2]
  simp only [Real.exp_add]
  have hc : 2 ≤ rexp (-(2 * π * ⟪y, t⟫ / s ^ 2)) + rexp (2 * π * ⟪y, t⟫ / s ^ 2) := by
    have h₁ := Real.add_one_le_exp (2 * π * ⟪y, t⟫ / s ^ 2)
    have h₂ := Real.add_one_le_exp (-(2 * π * ⟪y, t⟫ / s ^ 2))
    linarith
  have hp := mul_nonneg (mul_pos (Real.exp_pos (-π * ‖y‖ ^ 2 / s ^ 2))
    (Real.exp_pos (-π * ‖t‖ ^ 2 / s ^ 2))).le (sub_nonneg.2 hc)
  nlinarith [hp]

/-- The density of the Gaussian measure with parameter `s`. -/
private noncomputable def gDens (s : ℝ) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal ((s ^ finrank ℝ E)⁻¹ * gaussWeight s x)

/-- The Gaussian measure with parameter `s`, as a measure. -/
private noncomputable def gMeas (s : ℝ) : Measure E :=
  volume.withDensity (gDens s)

omit [FiniteDimensional ℝ E] in
private lemma measurable_gDens (s : ℝ) : Measurable (gDens s : E → ℝ≥0∞) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_const.mul (continuous_gaussWeight s)).measurable)

private lemma gMeas_apply (s : ℝ) (S : Set E) : gMeas s S = ∫⁻ x in S, gDens s x :=
  withDensity_apply' _ _

private lemma gMeas_ac (s : ℝ) : gMeas s ≪ (volume : Measure E) :=
  withDensity_absolutelyContinuous _ _

private lemma gaussMass_eq_toReal {s : ℝ} (hs : 0 < s) (S : Set E) :
    gaussMass s S = (gMeas s S).toReal := by
  rw [gMeas_apply, gaussMass, integral_eq_lintegral_of_nonneg_ae]
  · rfl
  · exact Filter.Eventually.of_forall fun x =>
      mul_nonneg (inv_nonneg.2 (pow_nonneg hs.le _)) (gaussWeight_nonneg s x)
  · exact (continuous_const.mul (continuous_gaussWeight s)).aestronglyMeasurable

private lemma gMeas_univ {s : ℝ} (hs : 0 < s) : gMeas s (Set.univ : Set E) = 1 :=
  (ENNReal.toReal_eq_one_iff _).1 ((gaussMass_eq_toReal hs _).symm.trans (gaussMass_univ hs))

private lemma gMeas_ne_top {s : ℝ} (hs : 0 < s) (S : Set E) : gMeas s S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [gMeas_univ hs]; exact ENNReal.one_ne_top)
    (measure_mono (Set.subset_univ S))

private lemma gMeas_vadd (s : ℝ) (y : E) (S : Set E) :
    gMeas s (y +ᵥ S) = ∫⁻ t in S, gDens s (y + t) := by
  rw [gMeas_apply]
  exact ((measurePreserving_add_left (volume : Measure E) y).setLIntegral_comp_emb
    (MeasurableEquiv.addLeft y).measurableEmbedding (gDens s) S).symm

private lemma setLIntegral_neg_voronoiCell (L : Submodule ℤ E) (f : E → ℝ≥0∞) :
    ∫⁻ t in voronoiCell L, f (-t) = ∫⁻ t in voronoiCell L, f t := by
  rw [(Measure.measurePreserving_neg (volume : Measure E)).setLIntegral_comp_emb
    (MeasurableEquiv.neg E).measurableEmbedding f (voronoiCell L), neg_image_voronoiCell]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gDens_vadd_le {L : Submodule ℤ E} {s : ℝ} (hs : 0 < s) {y t : E} (hy : y ∈ L)
    (ht : t ∈ voronoiCell L) : gDens s (y + t) ≤ gDens s t := by
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (gaussWeight_le_of_norm_le s ?_)
    (inv_nonneg.2 (pow_nonneg hs.le _)))
  have := mem_voronoiCell_iff_norm_le.1 ht (-y) (L.neg_mem hy)
  rwa [sub_neg_eq_add, add_comm] at this

/-! ### The Gaussian mass of a lattice and of its Voronoi cell -/

/-- **Gaussian mass of a lattice and of its Voronoi cell.** Let $E$ be a finite-dimensional real
inner product space, with its volume measure, let $L \subseteq E$ be any $\mathbb{Z}$-submodule and
$s > 0$. Then $\rho_s(L) \, \gamma_s(\mathcal{V}(L)) \le 1$, where
$\rho_s(L) = \sum_{y \in L} e^{-\pi \lVert y\rVert^2/s^2}$ is the Gaussian mass of $L$ (taken to be
$0$ when the series is not summable);
$\gamma_s(S) = s^{-n} \int_S e^{-\pi \lVert x\rVert^2/s^2}\,dx$ is the Gaussian measure of a set
$S \subseteq E$, with $n = \dim E$ and $dx$ the volume measure of $E$; and the Voronoi cell
$\mathcal{V}(L)$ of $L$ is the set of $u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$
for all $z \in L$. No discreteness is assumed: when the series defining $\rho_s(L)$ is not summable,
$\rho_s(L) = 0$ by convention.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 4, Lemma 4.1, stated there for lattices in $\mathbb{R}^n$
(numbering of arXiv v6) (not read; unverified). -/
theorem latticeMass_mul_gaussMass_voronoiCell_le (L : Submodule ℤ E) {s : ℝ} (hs : 0 < s) :
    latticeMass s L * gaussMass s (voronoiCell L) ≤ 1 := by
  have hV := measurableSet_voronoiCell L
  have hc : 0 ≤ (s ^ finrank ℝ E)⁻¹ := inv_nonneg.2 (pow_nonneg hs.le _)
  -- Each translate `y + V` has mass at least `ρ_s(y) γ_s(V)`.
  have key : ∀ y : L, ENNReal.ofReal (gaussWeight s (y : E)) * gMeas s (voronoiCell L) ≤
      gMeas s ((y : E) +ᵥ voronoiCell L) := by
    intro y
    have hm₁ : Measurable fun t : E => gDens s ((y : E) + t) :=
      (measurable_gDens s).comp (measurable_const_add _)
    have hm₂ : Measurable fun t : E => gDens s ((y : E) - t) :=
      (measurable_gDens s).comp (measurable_const_sub _)
    have h2 : ∫⁻ t in voronoiCell L, gDens s ((y : E) - t) =
        ∫⁻ t in voronoiCell L, gDens s ((y : E) + t) := by
      rw [← setLIntegral_neg_voronoiCell L (fun t => gDens s ((y : E) + t))]
      simp [sub_eq_add_neg]
    have h3 : 2 * gMeas s ((y : E) +ᵥ voronoiCell L) =
        ∫⁻ t in voronoiCell L, (gDens s ((y : E) + t) + gDens s ((y : E) - t)) := by
      rw [lintegral_add_left hm₁, h2, gMeas_vadd, two_mul]
    have h4 : 2 * (ENNReal.ofReal (gaussWeight s (y : E)) * gMeas s (voronoiCell L)) ≤
        2 * gMeas s ((y : E) +ᵥ voronoiCell L) := by
      rw [h3, gMeas_apply, ← lintegral_const_mul _ (measurable_gDens s),
        ← lintegral_const_mul _ ((measurable_gDens s).const_mul _)]
      refine setLIntegral_mono (hm₁.add hm₂) fun t _ => ?_
      unfold gDens
      have hP := mul_nonneg (gaussWeight_nonneg s (y : E)) (mul_nonneg hc (gaussWeight_nonneg s t))
      rw [← ENNReal.ofReal_mul (gaussWeight_nonneg _ _), two_mul, ← ENNReal.ofReal_add hP hP,
        ← ENNReal.ofReal_add (mul_nonneg hc (gaussWeight_nonneg _ _))
          (mul_nonneg hc (gaussWeight_nonneg _ _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have := two_mul_gaussWeight_le s (y : E) t
      have hy0 := gaussWeight_nonneg s (y : E)
      have ht0 := gaussWeight_nonneg s t
      nlinarith [mul_le_mul_of_nonneg_left this hc]
    have h2inv : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    calc ENNReal.ofReal (gaussWeight s (y : E)) * gMeas s (voronoiCell L)
        = 2⁻¹ * (2 * (ENNReal.ofReal (gaussWeight s (y : E)) * gMeas s (voronoiCell L))) := by
          rw [← mul_assoc, h2inv, one_mul]
      _ ≤ 2⁻¹ * (2 * gMeas s ((y : E) +ᵥ voronoiCell L)) := mul_le_mul_right h4 _
      _ = gMeas s ((y : E) +ᵥ voronoiCell L) := by rw [← mul_assoc, h2inv, one_mul]
  -- The translates of `V` are almost disjoint.
  have hdisj : Pairwise (AEDisjoint (gMeas s) on fun y : L => (y : E) +ᵥ voronoiCell L) := by
    intro y z hyz
    have hne : (y : E) ≠ (z : E) := fun e => hyz (Subtype.ext e)
    exact gMeas_ac s (volume_vadd_inter_vadd (fun w hw hw0 => volume_voronoiCell_inter_vadd hw hw0)
      y.2 z.2 hne)
  have hsum : ∑' y : L, gMeas s ((y : E) +ᵥ voronoiCell L) ≤ 1 := by
    rw [← gMeas_univ (E := E) hs]
    refine tsum_measure_le_measure_univ (fun y => ?_) hdisj
    exact (nullMeasurableSet_vadd hV.nullMeasurableSet (y : E)).mono_ac (gMeas_ac s)
  have htot : (∑' y : L, ENNReal.ofReal (gaussWeight s (y : E))) * gMeas s (voronoiCell L) ≤ 1 := by
    rw [← ENNReal.tsum_mul_right]
    exact (tsum_le_tsum (Pi.le_def.2 key)).trans hsum
  by_cases hsm : Summable fun y : L => gaussWeight s (y : E)
  · have hlm : ENNReal.ofReal (latticeMass s L) =
        ∑' y : L, ENNReal.ofReal (gaussWeight s (y : E)) :=
      ENNReal.ofReal_tsum_of_nonneg (fun y => gaussWeight_nonneg _ _) hsm
    have hgm : ENNReal.ofReal (gaussMass s (voronoiCell L)) = gMeas s (voronoiCell L) := by
      rw [gaussMass_eq_toReal hs, ENNReal.ofReal_toReal (gMeas_ne_top hs _)]
    have : ENNReal.ofReal (latticeMass s L * gaussMass s (voronoiCell L)) ≤ 1 := by
      rw [ENNReal.ofReal_mul (latticeMass_nonneg s L), hlm, hgm]
      exact htot
    exact ENNReal.ofReal_le_one.1 this
  · rw [latticeMass, tsum_eq_zero_of_not_summable hsm, zero_mul]
    exact zero_le_one

/-! ### Voronoi wins -/

/-- **The Voronoi cell among packing bodies.** Let $E$ be a finite-dimensional real inner product
space, with its volume measure (the volume of an arbitrary set being its outer measure), let $L
\subseteq E$ be a discrete $\mathbb{Z}$-submodule, $K \subseteq E$ a null-measurable set (one that
differs from a measurable set by a set of volume $0$) such that $K \cap (y + K)$ has volume $0$ for
every nonzero $y \in L$, and $s > 0$. Then $\gamma_s(K) \le \gamma_s(\mathcal{V}(L))$, where
$\gamma_s(S) = s^{-n} \int_S e^{-\pi \lVert x\rVert^2/s^2}\,dx$ is the Gaussian measure of a set $S
\subseteq E$, with $n = \dim E$ and $dx$ the volume measure of $E$, and the Voronoi cell
$\mathcal{V}(L)$ of $L$ is the set of $u \in E$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$
for all $z \in L$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.5, Corollary 2.9; the source states it for fundamental
bodies and non-decreasing functions of the norm, and this is a variant for the Gaussian measure in
which $K$ need only pack under translations by $L$ (numbering of arXiv v6) (not read; unverified).
-/
theorem gaussMass_le_gaussMass_voronoiCell (L : Submodule ℤ E) [DiscreteTopology L] {K : Set E}
    (hK : NullMeasurableSet K) (hpack : ∀ y ∈ L, y ≠ 0 → volume (K ∩ (y +ᵥ K)) = 0) {s : ℝ}
    (hs : 0 < s) : gaussMass s K ≤ gaussMass s (voronoiCell L) := by
  have : Countable L := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  set V := voronoiCell L with hV_def
  have hV : MeasurableSet V := measurableSet_voronoiCell L
  -- Split `K` along the translates of `V`.
  have h1 : gMeas s K ≤ ∑' y : L, gMeas s (K ∩ ((y : E) +ᵥ V)) := by
    refine (measure_mono fun x hx => ?_).trans (measure_iUnion_le _)
    obtain ⟨y, hy, hxy⟩ := exists_sub_mem_voronoiCell L x
    refine Set.mem_iUnion.2 ⟨⟨y, hy⟩, hx, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    exact hxy
  -- Moving each piece back into `V` does not decrease its Gaussian mass.
  have h2 : ∀ y : L, gMeas s (K ∩ ((y : E) +ᵥ V)) ≤ gMeas s ((-(y : E) +ᵥ K) ∩ V) := by
    intro y
    have h : K ∩ ((y : E) +ᵥ V) = (y : E) +ᵥ ((-(y : E) +ᵥ K) ∩ V) := by
      rw [Set.vadd_set_inter, vadd_vadd, add_neg_cancel, zero_vadd]
    rw [h, gMeas_vadd, gMeas_apply]
    exact setLIntegral_mono (measurable_gDens s) fun t ht => gDens_vadd_le hs y.2 ht.2
  have h3 := (Equiv.neg L).tsum_eq (fun y : L => gMeas s (((y : E) +ᵥ K) ∩ V))
  simp only [Equiv.neg_apply, Submodule.coe_neg] at h3
  -- The moved pieces are almost disjoint subsets of `V`.
  have hac : (gMeas s).restrict V ≪ (volume : Measure E) :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans (gMeas_ac s)
  have h4 : ∑' y : L, gMeas s (((y : E) +ᵥ K) ∩ V) ≤ gMeas s V := by
    have := tsum_measure_le_measure_univ (μ := (gMeas s).restrict V)
      (s := fun y : L => (y : E) +ᵥ K)
      (fun y => (nullMeasurableSet_vadd hK (y : E)).mono_ac hac)
      (fun y z hyz => hac (volume_vadd_inter_vadd hpack y.2 z.2
        (fun e => hyz (Subtype.ext e))))
    simpa only [Measure.restrict_apply' hV, Set.univ_inter] using this
  have hfin : gMeas s K ≤ gMeas s V :=
    h1.trans ((tsum_le_tsum (Pi.le_def.2 h2)).trans (h3.le.trans h4))
  rw [gaussMass_eq_toReal hs, gaussMass_eq_toReal hs]
  exact ENNReal.toReal_mono (gMeas_ne_top hs V) hfin

/-! ### The boundary inequality -/

open Submodule in
/-- **Product inequality for a primitive sublattice.** Let $E$ be a finite-dimensional real inner
product space, with its volume measure, let $L \subseteq E$ be a discrete $\mathbb{Z}$-submodule,
$L'$ a $\mathbb{Z}$-submodule primitive in $L$, where $L'$ is primitive in $L$ when $L' \subseteq L$
and every point of $L$ in the real span of $L'$ lies in $L'$, and $s > 0$; let
$W = \operatorname{span}_{\mathbb{R}} L'$ and let $P$ be the orthogonal projection of $E$ onto the
orthogonal complement $W^\perp$. Regard $L'$ as a $\mathbb{Z}$-submodule of the inner product space
$W$ and the quotient lattice $L/L' = P(L)$ as a $\mathbb{Z}$-submodule of $W^\perp$, and let
$V_1 \subseteq W$ and $V_2 \subseteq W^\perp$ be their Voronoi cells there. Then
$\gamma_s(V_1) \, \gamma_s(V_2) \le \gamma_s(\mathcal{V}(L))$, where $\gamma_s$ is the Gaussian
measure computed in $W$, in $W^\perp$ and in $E$ respectively,
$\gamma_s(S) = s^{-m} \int_S e^{-\pi \lVert x\rVert^2/s^2}\,dx$ for a subset $S$ of a space of
dimension $m$ with its volume measure, and the Voronoi cell of a $\mathbb{Z}$-submodule $M$ of a
space $U$ is the set of $u \in U$ with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all
$z \in M$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 4.2, proof of Proposition 4.14, Eq. (17), which the source
derives from Corollary 2.9 and Claim 2.6 (numbering of arXiv v6) (not read; unverified). -/
theorem gaussMass_voronoiCell_mul_le (L L' : Submodule ℤ E) [DiscreteTopology L]
    (hp : IsPrimitive L L') {s : ℝ} (hs : 0 < s) :
    gaussMass s (voronoiCell (L'.comap ((span ℝ (L' : Set E)).subtype.restrictScalars ℤ))) *
        gaussMass s (voronoiCell ((quotLattice L L').comap
          ((span ℝ (L' : Set E))ᗮ.subtype.restrictScalars ℤ))) ≤
      gaussMass s (voronoiCell L) := by
  set W := span ℝ (L' : Set E) with hW
  set L₁ := L'.comap (W.subtype.restrictScalars ℤ) with hL₁
  set Q := (quotLattice L L').comap (Wᗮ.subtype.restrictScalars ℤ) with hQ
  set V₁ := voronoiCell L₁ with hV₁
  set V₂ := voronoiCell Q with hV₂
  -- The orthogonal decomposition `E ≃ W × Wᗮ` preserves volume.
  let Φ : E ≃ᵐ W × Wᗮ :=
    W.orthogonalDecomposition.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (W × Wᗮ)).symm
  have hΦ : MeasurePreserving Φ volume volume :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod W Wᗮ).comp
      W.orthogonalDecomposition.measurePreserving
  have hΦapp : ∀ x, Φ x = (W.orthogonalProjectionOnto x, Wᗮ.orthogonalProjectionOnto x) := by
    intro x
    simp [Φ]
  have hΦlin : ∀ x y : E, Φ (-y + x) = -Φ y + Φ x := by
    intro x y
    simp only [hΦapp, map_add, map_neg, Prod.neg_mk, Prod.mk_add_mk]
  -- The Gaussian mass of the fundamental body `V₁ + V₂` is the product of the masses.
  have hmass : gMeas s (Φ ⁻¹' (V₁ ×ˢ V₂)) = gMeas s V₁ * gMeas s V₂ := by
    have hpt : ∀ x : E, gDens s x = gDens s (Φ x).1 * gDens s (Φ x).2 := by
      intro x
      rw [hΦapp]
      unfold gDens
      rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 (pow_nonneg hs.le _))
        (gaussWeight_nonneg _ _))]
      congr 1
      have hn : finrank ℝ E = finrank ℝ W + finrank ℝ Wᗮ :=
        (W.finrank_add_finrank_orthogonal).symm
      unfold gaussWeight
      rw [hn, pow_add, mul_inv, W.norm_sq_eq_add_norm_sq_projection x, mul_add, add_div,
        Real.exp_add]
      ring
    rw [gMeas_apply]
    simp_rw [hpt]
    rw [hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding
      (fun p : W × Wᗮ => gDens s p.1 * gDens s p.2) (V₁ ×ˢ V₂), Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod_mul (measurable_gDens s).aemeasurable
        (measurable_gDens s).aemeasurable, gMeas_apply, gMeas_apply]
  -- The fundamental body `V₁ + V₂` packs under translations by `L`.
  have hpack : ∀ y ∈ L, y ≠ 0 → volume (Φ ⁻¹' (V₁ ×ˢ V₂) ∩ (y +ᵥ Φ ⁻¹' (V₁ ×ˢ V₂))) = 0 := by
    intro y hy hy0
    have hsub : ∀ x ∈ Φ ⁻¹' (V₁ ×ˢ V₂) ∩ (y +ᵥ Φ ⁻¹' (V₁ ×ˢ V₂)),
        (Φ x).1 ∈ V₁ ∧ -(Φ y).1 + (Φ x).1 ∈ V₁ ∧ (Φ x).2 ∈ V₂ ∧ -(Φ y).2 + (Φ x).2 ∈ V₂ := by
      rintro x ⟨hx, hxy⟩
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_preimage, hΦlin] at hxy
      exact ⟨hx.1, hxy.1, hx.2, hxy.2⟩
    by_cases h2 : Wᗮ.orthogonalProjectionOnto y = 0
    · -- `y` lies in `W`, hence in `L'`.
      have hyL' : y ∈ L' :=
        (starProjection_eq_zero_iff_of_isPrimitive hp hy).1
          (by rw [starProjection_apply, h2, Submodule.coe_zero])
      have hyW : y ∈ W := subset_span hyL'
      have hy₁ : (⟨y, hyW⟩ : W) ∈ L₁ := hyL'
      have hy₁0 : (⟨y, hyW⟩ : W) ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
      have hPy : (Φ y).1 = ⟨y, hyW⟩ := by
        rw [hΦapp]
        exact orthogonalProjectionOnto_mem_subspace_eq_self (⟨y, hyW⟩ : W)
      refine measure_mono_null (t := Φ ⁻¹' ((V₁ ∩ ((⟨y, hyW⟩ : W) +ᵥ V₁)) ×ˢ Set.univ))
        (fun x hx => ?_) ?_
      · obtain ⟨a, b, -, -⟩ := hsub x hx
        rw [hPy] at b
        refine ⟨⟨a, ?_⟩, Set.mem_univ _⟩
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
        exact b
      · rw [hΦ.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod,
          volume_voronoiCell_inter_vadd hy₁ hy₁0, zero_mul]
    · -- The projection of `y` to `Wᗮ` is a nonzero vector of the quotient lattice.
      have hzQ : Wᗮ.orthogonalProjectionOnto y ∈ Q := by
        rw [hQ, Submodule.mem_comap]
        change (Wᗮ.orthogonalProjectionOnto y : E) ∈ quotLattice L L'
        rw [← starProjection_apply]
        exact mem_quotLattice.2 ⟨y, hy, rfl⟩
      refine measure_mono_null (t := Φ ⁻¹' (Set.univ ×ˢ
        (V₂ ∩ (Wᗮ.orthogonalProjectionOnto y +ᵥ V₂)))) (fun x hx => ?_) ?_
      · obtain ⟨-, -, c, d⟩ := hsub x hx
        have hPy : (Φ y).2 = Wᗮ.orthogonalProjectionOnto y := by rw [hΦapp]
        rw [hPy] at d
        refine ⟨Set.mem_univ _, c, ?_⟩
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
        exact d
      · rw [hΦ.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod,
          volume_voronoiCell_inter_vadd hzQ h2, mul_zero]
  have hK : NullMeasurableSet (Φ ⁻¹' (V₁ ×ˢ V₂)) :=
    (Φ.measurable ((measurableSet_voronoiCell L₁).prod
      (measurableSet_voronoiCell Q))).nullMeasurableSet
  have hwin := gaussMass_le_gaussMass_voronoiCell L hK hpack hs
  rw [gaussMass_eq_toReal hs, gaussMass_eq_toReal hs, ← ENNReal.toReal_mul, ← hmass,
    ← gaussMass_eq_toReal hs]
  exact hwin

/-! ### Transport -/

section Transport

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Let $E$ and $F$ be real inner product spaces, $e : E \to F$ a linear isometry onto $F$, and
$L \subseteq E$ a $\mathbb{Z}$-submodule. Then $\mathcal{V}(e(L)) = e(\mathcal{V}(L))$, where the
Voronoi cell of a $\mathbb{Z}$-submodule $M$ of a space $U$ is the set $\mathcal{V}(M)$ of $u \in U$
with $\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in M$. -/
theorem voronoiCell_map (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    voronoiCell (L.map (e.toLinearMap.restrictScalars ℤ)) = e '' voronoiCell L := by
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x, fun y hy => ?_, e.apply_symm_apply x⟩
    have h := hx (e y) ⟨y, hy, rfl⟩
    rw [← e.inner_map_map, e.apply_symm_apply, ← e.norm_map y]
    exact h
  · rintro ⟨z, hz, rfl⟩ y ⟨w, hw, rfl⟩
    change ⟪e z, e w⟫ ≤ ‖e w‖ ^ 2 / 2
    rw [e.inner_map_map, e.norm_map]
    exact hz w hw

/-- Let $E$ and $F$ be finite-dimensional real inner product spaces with their volume measures,
$e : E \to F$ a linear isometry onto $F$, $s$ a real number, and $S \subseteq E$ any subset. Then
$\gamma_s(e(S)) = \gamma_s(S)$, where $\gamma_s$ is computed in $F$ and in $E$ respectively and
$\gamma_s(T) = s^{-n} \int_T e^{-\pi \lVert x\rVert^2/s^2}\,dx$ is the Gaussian measure of a subset
$T$ of a space of dimension $n$. -/
theorem gaussMass_image [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (s : ℝ) (S : Set E) : gaussMass s (e '' S) = gaussMass s S := by
  have hf : finrank ℝ F = finrank ℝ E := e.toLinearEquiv.finrank_eq.symm
  unfold gaussMass
  rw [e.measurePreserving.setIntegral_image_emb e.toMeasurableEquiv.measurableEmbedding]
  simp only [gaussWeight, LinearIsometryEquiv.norm_map, hf]

end Transport

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Let $E$ be a real inner product space, $W \subseteq E$ a real subspace, and $L \subseteq W$ a
$\mathbb{Z}$-submodule. Then the Voronoi cell of $L$, regarded as a $\mathbb{Z}$-submodule of the
inner product space $W$, is the set of points of $W$ that lie in $\mathcal{V}(L)$, where the Voronoi
cell $\mathcal{V}(L)$ of $L$ is the set of $u \in E$ with
$\langle u, z\rangle \le \lVert z\rVert^2/2$ for all $z \in L$. -/
theorem voronoiCell_comap (W : Submodule ℝ E) {L : Submodule ℤ E}
    (hL : L ≤ W.restrictScalars ℤ) :
    voronoiCell (L.comap (W.subtype.restrictScalars ℤ)) = ((↑) : W → E) ⁻¹' voronoiCell L := by
  ext x
  simp only [voronoiCell, Set.mem_ofPred_eq, Set.mem_preimage, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, Submodule.coe_subtype]
  constructor
  · intro h y hy
    simpa using h ⟨y, hL hy⟩ hy
  · intro h y hy
    simpa using h _ hy

end MathlibExt.GeometryOfNumbers
