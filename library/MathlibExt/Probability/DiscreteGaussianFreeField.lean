/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import MathlibExt.Probability.Distributions.GaussianDensity
import MathlibExt.Probability.Statistics.GaussianGraphicalModel
import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian

/-! # The zero-boundary Gaussian free field on a finite weighted graph -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace WantedExt.Probability.DiscreteGaussianFreeField

/-- For a vertex type `V` and finite boundary `B`, the interior consists of the vertices
of `V` outside `B`: coordinates of a field with prescribed zero boundary values. -/
@[nolint unusedArguments]
public abbrev Interior {V : Type*} [DecidableEq V] (boundary : Finset V) :=
  {x : V // x ∉ boundary}

/-- **Zero extension from interior vertices.** Keep the interior field values and assign
zero to each boundary vertex.

Source: S. Sheffield, *Gaussian free fields for mathematicians*,
[§4.1, pp. 20–21](https://arxiv.org/pdf/math/0312099#page=20), for the zero boundary convention. -/
@[expose] public def zeroExtension {V : Type*} [DecidableEq V] (boundary : Finset V)
    (h : Interior boundary → ℝ) : V → ℝ :=
  fun x => if hx : x ∉ boundary then h ⟨x, hx⟩ else 0

private abbrev edgeWeight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → V → ℝ) (x y : V) : ℝ :=
  if G.Adj x y then c x y else 0

/-- **Conductance Laplacian on vertex fields.** At a vertex $x$ the Laplacian sums
$c_{xy}(f(y)-f(x))$ over its neighbors $y$.

Source: N. Berestycki and E. Powell, *Gaussian free field and Liouville quantum gravity*,
[§1.1, Remark 1.3 and the preceding paragraph, p. 13](https://arxiv.org/pdf/2404.16642v2#page=13),
for symmetric positive edge rates; the formula itself is defined here for real weights. -/
@[expose] public noncomputable def laplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y, (if G.Adj x y then c x y else 0) * (f y - f x)

/-- **Dirichlet energy of a vertex field.** The energy sums the weighted squared differences
across edges, with a factor of one half because each edge is visited in both directions.

Source: N. Berestycki and E. Powell, *Gaussian free field and Liouville quantum gravity*,
[§1.1, (1.7), p. 18](https://arxiv.org/pdf/2404.16642v2#page=18), for positive symmetric
conductances; the sum itself is defined here for arbitrary real edge weights. -/
@[expose] public noncomputable def energy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → V → ℝ) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ y, (if G.Adj x y then c x y else 0) * (f x - f y) ^ 2

private noncomputable abbrev weightedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun x => ∑ y, edgeWeight G c x y) - Matrix.of (edgeWeight G c)

/-- **Interior Dirichlet matrix.** Restrict the negative conductance Laplacian to the
interior rows and columns, keeping the full weighted degrees on the diagonal.

Source: N. Berestycki and E. Powell, *Gaussian free field and Liouville quantum gravity*,
[§1.1, Proposition 1.2, pp. 12–13](https://arxiv.org/pdf/2404.16642v2#page=12), uses this
principal block for positive symmetric conductances. -/
@[expose] public noncomputable def dirichletLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → ℝ) (boundary : Finset V) :
    Matrix (Interior boundary) (Interior boundary) ℝ :=
  let w := fun x y ↦ if G.Adj x y then c x y else 0
  (Matrix.diagonal (fun x => ∑ y, w x y) - Matrix.of w).submatrix Subtype.val Subtype.val

open Matrix Finset WithLp
open MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
open MathlibExt.Probability.Statistics.GaussianGraphicalModel

section Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → V → ℝ) (B : Finset V)

private lemma sum_interior (g : V → ℝ) (hg : ∀ v ∈ B, g v = 0) :
    ∑ v, g v = ∑ v : Interior B, g v := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v ↦ v ∈ B) g]
  simp [hg]

private lemma full_action (f : V → ℝ) (v : V) :
    (weightedLaplacian G c *ᵥ f) v = -laplacian G c f v := by
  rw [weightedLaplacian, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  simp only [laplacian, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mulVec, dotProduct,
    of_apply, edgeWeight]; ring

private lemma boundary_action (h : Interior B → ℝ) :
    dirichletLaplacian G c B *ᵥ h =
      fun x : Interior B ↦ -laplacian G c (zeroExtension B h) x := by
  funext x; rw [← full_action]; unfold mulVec dotProduct
  rw [sum_interior B _ (by intro y hy; simp [zeroExtension, hy])]
  exact sum_congr rfl fun j _ ↦ by simp [zeroExtension, j.property, dirichletLaplacian]

omit [Fintype V] [DecidableEq V] in
private lemma weights_symm (hc : ∀ x y, G.Adj x y → c x y = c y x) :
    (Matrix.of (edgeWeight G c)).IsSymm := by
  ext i j; change edgeWeight G c j i = edgeWeight G c i j
  by_cases h : G.Adj i j
  · simp [edgeWeight, h, h.symm, hc i j h]
  · have hji : ¬ G.Adj j i := fun e ↦ h e.symm
    simp [edgeWeight, h, hji]

private lemma energy_boundary (hc : ∀ x y, G.Adj x y → c x y = c y x) (f : V → ℝ)
    (hf : ∀ x ∈ B, f x = 0) : energy G c f = ∑ x : Interior B, f x * (-laplacian G c f x) := by
  have eqn := (dotProduct_laplacian_mulVec_and_posDef_leroux (weights_symm G c hc)).1 f
  change f ⬝ᵥ (weightedLaplacian G c *ᵥ f) = _ at eqn
  rw [← sum_interior B (fun x ↦ f x * (-laplacian G c f x)) (fun x hx ↦ by rw [hf x hx, zero_mul])]
  simp only [dotProduct, full_action, of_apply, edgeWeight] at eqn; unfold energy; rw [eqn]; ring

private lemma energy_quadratic (hc : ∀ x y, G.Adj x y → c x y = c y x) (h : Interior B → ℝ) :
    energy G c (zeroExtension B h) = h ⬝ᵥ (dirichletLaplacian G c B *ᵥ h) := by
  rw [energy_boundary G c B hc _ (fun x hx ↦ by simp [zeroExtension, hx]), boundary_action]
  exact sum_congr rfl fun i _ ↦ by simp [zeroExtension, i.property]

private lemma dirichlet_pos (hc : ∀ x y, G.Adj x y → c x y = c y x)
    (hp : ∀ x y, G.Adj x y → 0 < c x y) (conn : G.Connected) (hB : B.Nonempty) :
    (dirichletLaplacian G c B).PosDef := by
  have sym := (Matrix.isHermitian_diagonal (fun v ↦ ∑ w, edgeWeight G c v w)).sub
    (isHermitian_iff_isSymm.mpr (weights_symm G c hc))
  apply PosDef.of_dotProduct_mulVec_pos (sym.submatrix Subtype.val)
  intro h hne; rw [star_trivial]
  change 0 < h ⬝ᵥ (dirichletLaplacian G c B *ᵥ h)
  rw [← energy_quadratic G c B hc]
  let w := fun e : V × V ↦ edgeWeight G c e.1 e.2
  let f := zeroExtension B h
  have hw (e : V × V) : 0 ≤ w e := by
    dsimp [w, edgeWeight]; split_ifs with he
    · exact (hp _ _ he).le
    · rfl
  have terms (e : V × V) : 0 ≤ w e * (f e.1 - f e.2) ^ 2 := mul_nonneg (hw e) (sq_nonneg _)
  -- Enumerate directed pairs so positive arcs contain each actual graph edge.
  have connects : G ≤ positiveArcGraph Prod.snd Prod.fst w := by
    intro x y hxy; apply (SimpleGraph.fromRel_adj _ _ _).mpr
    refine ⟨hxy.ne, Or.inl ⟨(y, x), ?_, rfl, rfl⟩⟩
    simpa only [w, edgeWeight, ite_eq_left hxy.symm] using hp _ _ hxy.symm
  have he : energy G c f = (1 / 2 : ℝ) * ∑ e : V × V, w e * (f e.1 - f e.2) ^ 2 := by
    rw [energy, Fintype.sum_prod_type]
  rw [he]; apply mul_pos (by norm_num)
  apply lt_of_le_of_ne (sum_nonneg (fun e _ ↦ terms e)); intro hz
  obtain ⟨r, hr⟩ := hB; apply hne; funext i
  have eqn := eq_of_energy_eq_zero Prod.snd Prod.fst w hw f hz.symm
    ((conn.preconnected i.val r).mono connects)
  simpa [f, zeroExtension, hr, i.property] using eqn

end Geometry

-- Extend a field by continuous linear coordinate projections, including zero projections on
-- the boundary. The pushforward on the full vertex set may be a singular Gaussian law.
private noncomputable def extendCLM {V : Type*} [DecidableEq V] (B : Finset V) :
    (Interior B → ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.pi fun x ↦ if hx : x ∉ B then ContinuousLinearMap.proj ⟨x, hx⟩ else 0

private lemma extendCLM_apply {V : Type*} [DecidableEq V] (B : Finset V)
    (h : Interior B → ℝ) : extendCLM B h = zeroExtension B h := by
  funext x; by_cases hx : x ∈ B <;> simp [extendCLM, zeroExtension, hx]

-- Use the Gaussian density with inverse precision as covariance, transporting both the law
-- and its Lebesgue reference measure to the product coordinate space.
private lemma precision_law {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) (i : ι) :
    ∃ μ : Measure (ι → ℝ), IsGaussian μ ∧ (∫ h, h ∂μ) = 0 ∧
      0 < variance (fun h ↦ h i) μ ∧ ∃ a : ℝ, 0 < a ∧
        μ = volume.withDensity (fun h ↦ ENNReal.ofReal (a * Real.exp (-(h ⬝ᵥ A *ᵥ h) / 2))) := by
  classical
  let e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  let L := (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) A⁻¹
  let μ := ν.map e
  have hg : IsGaussian μ := isGaussian_map (μ := ν) L
  have hm : (∫ h, h ∂μ) = 0 := by
    change (∫ h, h ∂ν.map L) = 0
    rw [L.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
  have var : variance (fun h ↦ h i) μ = A⁻¹ i i := by
    rw [show μ = ν.map e from rfl, variance_map_equiv]
    exact variance_eval_multivariateGaussian hA.inv.posSemidef i
  refine ⟨μ, hg, hm, var ▸ hA.inv.diag_pos,
    ((√(2 * Real.pi)) ^ Fintype.card ι)⁻¹ * (√A⁻¹.det)⁻¹, ?_, ?_⟩
  · have hd := hA.inv.det_pos; positivity
  · change (multivariateGaussian 0 A⁻¹).map e = _
    rw [MetaMathlibExt.multivariateGaussian_eq_withDensity 0 hA.inv,
      MetaMathlibExt.map_withDensity_measurableEquiv,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).map_eq]
    congr 1; funext h
    simp [MetaMathlibExt.multivariateGaussianPDFReal, e,
      Matrix.nonsing_inv_nonsing_inv A hA.det_pos.ne'.isUnit]

/-- **Discrete Gaussian free field with zero boundary.** On a finite connected graph with
symmetric positive edge conductances and a nonempty proper boundary, the Dirichlet energy of
a field vanishing on the boundary is the quadratic form of the interior negative Laplacian.
That matrix is symmetric positive definite, and its action is the restriction of the negative
Laplacian applied after extending by zero. The centered Gaussian law on the interior has
density proportional to $\exp(-\mathcal E(h)/2)$ relative to product Lebesgue measure, with
$\mathcal E(h)=\tfrac12\sum_{x,y}c_{xy}(h(x)-h(y))^2$ and conductances taken as zero off edges.
The extended field is centered Gaussian and vanishes on the boundary.

Sources:
- S. Sheffield, *Gaussian free fields for mathematicians*,
  [§4.1, pp. 20–21](https://arxiv.org/pdf/math/0312099#page=20), for the weighted graph,
  prescribed zero boundary and energy density.
- N. Berestycki and E. Powell, *Gaussian free field and Liouville quantum gravity*,
  [§1.1, Proposition 1.2, Definition 1.5, Theorem 1.8 and (1.7), pp. 12–18](https://arxiv.org/pdf/2404.16642v2#page=12),
  for the interior matrix, centering and the ordered-pair normalization. -/
public theorem discreteGaussianFreeField {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconnected : G.Connected)
    (c : V → V → ℝ) (hsymm : ∀ x y, G.Adj x y → c x y = c y x)
    (hpos : ∀ x y, G.Adj x y → 0 < c x y) (boundary : Finset V)
    (hboundary : boundary.Nonempty) (hproper : boundary ≠ Finset.univ) :
    (∀ f : V → ℝ, (∀ x ∈ boundary, f x = 0) →
      energy G c f = ∑ x : Interior boundary, f x * (-laplacian G c f x)) ∧
    (∀ h : Interior boundary → ℝ,
      dirichletLaplacian G c boundary *ᵥ h =
        fun x : Interior boundary => -laplacian G c (zeroExtension boundary h) x) ∧
    (dirichletLaplacian G c boundary).IsSymm ∧
    (dirichletLaplacian G c boundary).PosDef ∧
    ∃ μ : Measure (Interior boundary → ℝ),
      IsProbabilityMeasure μ ∧ IsGaussian μ ∧ Integrable id μ ∧
      (∫ h, h ∂μ) = 0 ∧
      HasGaussianLaw (zeroExtension boundary) μ ∧
      Integrable (zeroExtension boundary) μ ∧
      (∫ h, zeroExtension boundary h ∂μ) = 0 ∧
      (∀ h : Interior boundary → ℝ, ∀ x ∈ boundary, zeroExtension boundary h x = 0) ∧
      ∃ a : ℝ, 0 < a ∧
        μ = volume.withDensity (fun h =>
          ENNReal.ofReal (a * Real.exp (-energy G c (zeroExtension boundary h) / 2))) := by
  have pos := dirichlet_pos G c boundary hsymm hpos hconnected hboundary
  obtain ⟨v, hv⟩ : ∃ v, v ∉ boundary := by
    by_contra! h; exact hproper (Finset.eq_univ_of_forall h)
  -- A proper boundary leaves at least one genuinely fluctuating coordinate.
  obtain ⟨μ, hg, hm, _, a, ha, dens⟩ := precision_law _ pos (⟨v, hv⟩ : Interior boundary)
  let Z := extendCLM boundary
  have eqZ : zeroExtension boundary = Z := funext fun h ↦ (extendCLM_apply boundary h).symm
  have he : HasGaussianLaw (zeroExtension boundary) μ := by
    rw [eqZ]; exact IsGaussian.hasGaussianLaw_id.map Z
  refine ⟨energy_boundary G c boundary hsymm, boundary_action G c boundary,
    isHermitian_iff_isSymm.mp pos.isHermitian, pos, μ, inferInstance, hg,
    IsGaussian.integrable_id, hm, he, he.integrable, ?_, ?_, a, ha, ?_⟩
  · rw [eqZ, Z.integral_comp_id_comm IsGaussian.integrable_id, hm, map_zero]
  · intro h x hx; simp [zeroExtension, hx]
  · simpa only [energy_quadratic G c boundary hsymm] using dens

end WantedExt.Probability.DiscreteGaussianFreeField
