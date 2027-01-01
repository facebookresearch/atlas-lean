/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.LDScore
public import Domains.Biology.StatisticalGenetics.SparseCanonicalCorrelation.Update
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-! # Sparse canonical correlation cross-tissue features -/

@[expose] public section

namespace WantedExt.Biology.SparseCanonicalCorrelationWanted

open Matrix Finset
open Cslib.MachineLearning.LeastSquares

/-- Alternating maximization until convergence to weights optimal in both coordinates.
The limit is a coordinatewise fixed point, with no assertion of global joint optimality. -/
structure AlternatingRun {p₁ p₂ : ℕ} (C : Matrix (Fin p₁) (Fin p₂) ℝ)
    (c : ℝ × ℝ) where
  u : ℕ → Fin p₁ → ℝ
  v : ℕ → Fin p₂ → ℝ
  initial_unit : squareLength (v 0) = 1
  genotype_update : ∀ s : ℕ, IsSparseUpdate (C *ᵥ v s) c.1 (u (s + 1))
  tissue_update : ∀ s : ℕ, IsSparseUpdate (Cᵀ *ᵥ u (s + 1)) c.2 (v (s + 1))
  weights : (Fin p₁ → ℝ) × (Fin p₂ → ℝ)
  genotype_limit : Filter.Tendsto u Filter.atTop (nhds weights.1)
  tissue_limit : Filter.Tendsto v Filter.atTop (nhds weights.2)
  genotype_optimal : IsSparseUpdate (C *ᵥ weights.2) c.1 weights.1
  tissue_optimal : IsSparseUpdate (Cᵀ *ᵥ weights.1) c.2 weights.2

/-- The converged weights maximize the CCA objective in each coordinate separately. -/
theorem AlternatingRun.coordinate_optimal {p₁ p₂ : ℕ}
    {C : Matrix (Fin p₁) (Fin p₂) ℝ} {c : ℝ × ℝ} (run : AlternatingRun C c) :
    (∀ u', Feasible c.1 u' →
      objective C u' run.weights.2 ≤ objective C run.weights.1 run.weights.2) ∧
    (∀ v', Feasible c.2 v' →
      objective C run.weights.1 v' ≤ objective C run.weights.1 run.weights.2) := by
  refine ⟨run.genotype_optimal.2.1, ?_⟩
  intro v' hv'
  simpa only [objective, dotProduct_transpose_mulVec] using run.tissue_optimal.2.1 v' hv'

/-- Least squares for a rank one component of the cross product matrix. -/
noncomputable def componentRSS {p₁ p₂ : ℕ} (C : Matrix (Fin p₁) (Fin p₂) ℝ)
    (u : Fin p₁ → ℝ) (v : Fin p₂ → ℝ) (d : ℝ) : ℝ :=
  ∑ j, rss (fun i (_ : Fin 1) => u i) (fun i => C i j) (fun _ => d * v j)

/-- Regress out a fitted rank one component before fitting the next pair. For unit vectors
the minimizing coefficient is the cross product objective, as in penalized matrix decomposition. -/
def IsResidual {p₁ p₂ : ℕ} (C C' : Matrix (Fin p₁) (Fin p₂) ℝ)
    (u : Fin p₁ → ℝ) (v : Fin p₂ → ℝ) : Prop :=
  ∃ d : ℝ, (∀ d', componentRSS C u v d ≤ componentRSS C u v d') ∧
    ∀ i j, C' i j = C i j - d * u i * v j

/-- The first three converged alternating fits, with successive residual cross products. -/
structure ThreePairs {p₁ p₂ : ℕ} (C : Matrix (Fin p₁) (Fin p₂) ℝ)
    (c : ℝ × ℝ) where
  cross : Fin 3 → Matrix (Fin p₁) (Fin p₂) ℝ
  initial_cross : cross 0 = C
  run : (r : Fin 3) → AlternatingRun (cross r) c
  residual : ∀ r : Fin 2,
    IsResidual (cross r.castSucc) (cross r.succ)
      (run r.castSucc).weights.1 (run r.castSucc).weights.2

/-- Row permutations preserve the pairing of tissues within each individual. -/
def permuteRows {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin p) ℝ :=
  fun i j => X (σ i) j

/-- Center a finite sample before computing Pearson correlation. -/
noncomputable def centered {n : ℕ} (a : Fin n → ℝ) : Fin n → ℝ :=
  fun i => a i - (∑ j, a j) / n

/-- The Pearson formula; scientific use is restricted by `FisherDefined`. -/
noncomputable def correlation {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  (centered a ⬝ᵥ centered b) /
    (Real.sqrt (squareLength (centered a)) * Real.sqrt (squareLength (centered b)))

/-- Fisher's transformation requires nonconstant samples and correlation strictly inside
`(-1, 1)`. Grid points violating these conditions are excluded from selection. -/
def FisherDefined {n : ℕ} (a b : Fin n → ℝ) : Prop :=
  0 < squareLength (centered a) ∧ 0 < squareLength (centered b) ∧
    -1 < correlation a b ∧ correlation a b < 1

/-- Original and permuted fits over a list of penalty pairs, in its given order. -/
structure TuningRuns {n p₁ p₂ m k : ℕ} (G : Matrix (Fin n) (Fin p₁) ℝ)
    (X : Matrix (Fin n) (Fin p₂) ℝ) (grid : Fin m → ℝ × ℝ)
    (permutations : Fin k → Equiv.Perm (Fin n)) where
  original : (q : Fin m) → ThreePairs (Gᵀ * X) (grid q)
  permuted : (q : Fin m) → (r : Fin k) →
    AlternatingRun (Gᵀ * permuteRows X (permutations r)) (grid q)

/-- Every correlation used to evaluate one grid point has a defined Fisher transformation. -/
def TuningRuns.Valid {n p₁ p₂ m k : ℕ} {G : Matrix (Fin n) (Fin p₁) ℝ}
    {X : Matrix (Fin n) (Fin p₂) ℝ} {grid : Fin m → ℝ × ℝ}
    {permutations : Fin k → Equiv.Perm (Fin n)}
    (fits : TuningRuns G X grid permutations) (q : Fin m) : Prop :=
  FisherDefined (G *ᵥ ((fits.original q).run 0).weights.1)
      (X *ᵥ ((fits.original q).run 0).weights.2) ∧
    ∀ r, FisherDefined (G *ᵥ (fits.permuted q r).weights.1)
      (permuteRows X (permutations r) *ᵥ (fits.permuted q r).weights.2)

/-- Absolute difference between the original Fisher correlation and its permutation mean;
used only on valid grid points with a positive permutation count. -/
noncomputable def TuningRuns.score {n p₁ p₂ m k : ℕ}
    {G : Matrix (Fin n) (Fin p₁) ℝ} {X : Matrix (Fin n) (Fin p₂) ℝ}
    {grid : Fin m → ℝ × ℝ} {permutations : Fin k → Equiv.Perm (Fin n)}
    (fits : TuningRuns G X grid permutations) (q : Fin m) : ℝ :=
  |Real.artanh (correlation (G *ᵥ ((fits.original q).run 0).weights.1)
      (X *ᵥ ((fits.original q).run 0).weights.2)) -
    (∑ r, Real.artanh (correlation (G *ᵥ (fits.permuted q r).weights.1)
      (permuteRows X (permutations r) *ᵥ (fits.permuted q r).weights.2))) / k|

/-- Select the first score maximizer among valid grid points. There is no selection exactly
when no grid point is valid. -/
structure Workflow {n p₁ p₂ m k : ℕ} (G : Matrix (Fin n) (Fin p₁) ℝ)
    (X : Matrix (Fin n) (Fin p₂) ℝ) (grid : Fin m → ℝ × ℝ)
    (permutations : Fin k → Equiv.Perm (Fin n)) where
  fits : TuningRuns G X grid permutations
  selected : Option (Fin m)
  selection_spec : match selected with
    | none => ∀ q, ¬ fits.Valid q
    | some q => fits.Valid q ∧ (∀ j, fits.Valid j → fits.score j ≤ fits.score q) ∧
        ∀ j, fits.Valid j → fits.score j = fits.score q → q ≤ j

/-- The three expression features `X *ᵥ ω₂⁽ʳ⁾`, `r = 1, 2, 3`, of the selected grid point's fits, in
canonical-pair order; `none` when no grid point is valid. -/
noncomputable def Workflow.features {n p₁ p₂ m k : ℕ}
    {G : Matrix (Fin n) (Fin p₁) ℝ} {X : Matrix (Fin n) (Fin p₂) ℝ}
    {grid : Fin m → ℝ × ℝ} {permutations : Fin k → Equiv.Perm (Fin n)}
    (result : Workflow G X grid permutations) : Option (Fin 3 → Fin n → ℝ) :=
  result.selected.map fun q r => X *ᵥ ((result.fits.original q).run r).weights.2

end WantedExt.Biology.SparseCanonicalCorrelationWanted

end

namespace WantedExt.Biology.SparseCanonicalCorrelationWanted

open Matrix Finset
open Cslib.MachineLearning.LeastSquares

section Construction

open Filter NormedSpace SoftThresholdBlock WithLp
open scoped InnerProductSpace

variable {p₁ p₂ : ℕ} (C : Matrix (Fin p₁) (Fin p₂) ℝ) {c : ℝ × ℝ}

local notation "E" p => EuclideanSpace ℝ (Fin p)

private lemma compact_feasible (p : ℕ) (b : ℝ) : IsCompact (feasible (ι := Fin p) b) := by
  have h : Continuous (mass (ι := Fin p)) :=
    continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) i).abs
  apply (isCompact_closedBall (0 : E p) 1).of_isClosed_subset
  · exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le h continuous_const)
  · intro x hx
    simpa [Metric.mem_closedBall] using hx.1

private lemma exists_joint (hc : 0 ≤ c.1 ∧ 0 ≤ c.2) :
    ∃ u : E p₁, ∃ v : E p₂, u ∈ feasible c.1 ∧ v ∈ feasible c.2 ∧
      ∀ x ∈ feasible c.1, ∀ y ∈ feasible c.2,
        objective C x.ofLp y.ofLp ≤ objective C u.ofLp v.ofLp := by
  have hu₀ : (0 : E p₁) ∈ feasible c.1 := by simpa [feasible, mass] using hc.1
  have hv₀ : (0 : E p₂) ∈ feasible c.2 := by simpa [feasible, mass] using hc.2
  have hcont : Continuous fun z : (E p₁) × (E p₂) => objective C z.1.ofLp z.2.ofLp :=
    ((PiLp.continuous_ofLp 2 _).comp continuous_fst).dotProduct
      (continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hm⟩ := ((compact_feasible p₁ c.1).prod
    (compact_feasible p₂ c.2)).exists_isMaxOn ⟨(0, 0), hu₀, hv₀⟩ hcont.continuousOn
  exact ⟨u, v, hu, hv, fun x hx y hy => @hm (x, y) ⟨hx, hy⟩⟩

-- Choose the initial direction together with the maximizer. Retain joint optimality in the
-- choice predicate: an arbitrary coordinatewise fixed point need not maximize the objective.
private lemma exists_start (hp₂ : 0 < p₂) (hc : 0 ≤ c.1 ∧ 0 ≤ c.2) :
    ∃ u : E p₁, ∃ v e : E p₂, u ∈ feasible c.1 ∧ v ∈ feasible c.2 ∧ ‖e‖ = 1 ∧
      IsMaxOn (inner ℝ (toLp 2 (C *ᵥ e.ofLp))) (feasible c.1) u ∧
      ∀ x ∈ feasible c.1, ∀ y ∈ feasible c.2,
        objective C x.ofLp y.ofLp ≤ objective C u.ofLp v.ofLp := by
  obtain ⟨u, v, hu, hv, hmax⟩ := exists_joint C hc
  by_cases hz : objective C u.ofLp v.ofLp = 0
  · -- This also handles a zero tissue budget: the first update still sees a unit vector.
    let e : E p₂ := PiLp.single 2 ⟨0, hp₂⟩ 1
    let b := min 1 c.2
    have hb : 0 ≤ b := le_min zero_le_one hc.2
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hbfeas : b • e ∈ feasible c.2 := by
      constructor
      · rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hb]
        exact min_le_left ..
      · have hm : mass e = 1 := by simp [e, mass, PiLp.single_apply, apply_ite abs]
        rw [show mass (b • e) = |b| * mass e by
          simp only [mass, PiLp.smul_apply, smul_eq_mul, abs_mul, mul_sum], hm, mul_one,
          abs_of_nonneg hb]
        exact min_le_right ..
    let a : E p₁ := toLp 2 (C *ᵥ e.ofLp)
    have hu₀ : (0 : E p₁) ∈ feasible c.1 := by simpa [feasible, mass] using hc.1
    obtain ⟨hx, hs⟩ := block_optimal a hc.1
    refine ⟨block a c.1, b • e, e, hx, hbfeas, he, hs, fun x hx' y hy => ?_⟩
    have hnonneg : 0 ≤ objective C (block a c.1).ofLp e.ofLp := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, a, objective] using hs hu₀
    refine (hmax x hx' y hy).trans ?_
    rw [hz, objective, ofLp_smul, mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hb hnonneg
  · have hvne : v ≠ 0 := by intro h; apply hz; simp [h, objective]
    refine ⟨u, v, normalize v, hu, hv, norm_normalize hvne, ?_, hmax⟩
    intro x hx
    simpa [EuclideanSpace.inner_eq_star_dotProduct, NormedSpace.normalize, mulVec_smul,
      dotProduct_smul, objective] using
      mul_le_mul_of_nonneg_left (hmax x hx v hv) (inv_nonneg.mpr (norm_nonneg v))

private noncomputable def fit (hp₂ : 0 < p₂) (hc : 0 ≤ c.1 ∧ 0 ≤ c.2) : AlternatingRun C c := by
  let start := exists_start C hp₂ hc
  let u := start.choose
  let v := start.choose_spec.choose
  let e := start.choose_spec.choose_spec.choose
  obtain ⟨hu, hv, he, hfirst, hm⟩ := start.choose_spec.choose_spec.choose_spec
  have hleft : IsSparseUpdate (C *ᵥ v.ofLp) c.1 u.ofLp := by
    apply IsSparseUpdate.of_isMaxOn (a := toLp 2 (C *ᵥ v.ofLp)) (u := u) hc.1 hu
    intro x hx
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hm x hx v hv
  have hright : IsSparseUpdate (Cᵀ *ᵥ u.ofLp) c.2 v.ofLp := by
    apply IsSparseUpdate.of_isMaxOn (a := toLp 2 (Cᵀ *ᵥ u.ofLp)) (u := v) hc.2 hv
    intro y hy
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_transpose_mulVec]
    exact hm u hu y hy
  exact {
    u := fun _ => u.ofLp
    v := fun s => if s = 0 then e.ofLp else v.ofLp
    initial_unit := by
      rw [ite_eq_left rfl, squareLength, ← EuclideanSpace.real_norm_sq_eq, he, one_pow]
    genotype_update := fun s => by
      split
      · exact IsSparseUpdate.of_isMaxOn hc.1 hu hfirst
      · exact hleft
    tissue_update := fun _ => hright
    weights := (u.ofLp, v.ofLp)
    genotype_limit := tendsto_const_nhds
    tissue_limit := tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun _ hs =>
      (ite_eq_right hs).symm
    genotype_optimal := hleft
    tissue_optimal := hright }

-- Stack the entries column by column into one regression with a single coefficient.
-- Existence of a least-squares solution does not require a nonzero design column.
private lemma exists_residual (u : Fin p₁ → ℝ) (v : Fin p₂ → ℝ) :
    ∃ C', IsResidual C C' u v := by
  let e := Fintype.equivFin (Fin p₂ × Fin p₁)
  let A : Matrix (Fin (Fintype.card (Fin p₂ × Fin p₁))) (Fin 1) ℝ :=
    fun k _ => u (e.symm k).2 * v (e.symm k).1
  let y := fun k => C (e.symm k).2 (e.symm k).1
  have heq (θ : Fin 1 → ℝ) : rss A y θ = componentRSS C u v (θ 0) := by
    rw [rss_eq_sum, ← e.sum_comp, Fintype.sum_prod_type, componentRSS]
    refine sum_congr rfl fun j _ => ?_
    erw [rss_eq_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [A, y, Equiv.symm_apply_apply, mulVec, dotProduct, Fin.sum_univ_one]
    ring
  obtain ⟨θ, hθ⟩ := exists_rss_le A y
  refine ⟨fun i j => C i j - θ 0 * u i * v j, θ 0, fun d => ?_, fun _ _ => rfl⟩
  simpa only [heq] using hθ (fun _ => d)

private noncomputable def threeFits (hp₂ : 0 < p₂) (hc : 0 ≤ c.1 ∧ 0 ≤ c.2) :
    ThreePairs C c := by
  let r₀ := fit C hp₂ hc
  let s₀ := exists_residual C r₀.weights.1 r₀.weights.2
  let r₁ := fit s₀.choose hp₂ hc
  let s₁ := exists_residual s₀.choose r₁.weights.1 r₁.weights.2
  let r₂ := fit s₁.choose hp₂ hc
  refine { cross := ![C, s₀.choose, s₁.choose]
           initial_cross := rfl
           run := Fin.cases r₀ (Fin.cases r₁ (Fin.cases r₂ fun i => i.elim0))
           residual := ?_ }
  intro i
  fin_cases i
  · exact s₀.choose_spec
  · exact s₁.choose_spec

end Construction

private noncomputable def fitWorkflow (n p₁ p₂ m k : ℕ)
    (G : Matrix (Fin n) (Fin p₁) ℝ) (X : Matrix (Fin n) (Fin p₂) ℝ)
    (_hG : MathlibExt.Biology.StatisticalGenetics.LDScore.IsStandardized G)
    (_hX : MathlibExt.Biology.StatisticalGenetics.LDScore.IsStandardized X)
    (_hn : 2 ≤ n) (_hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (_hm : 0 < m) (_hk : 0 < k)
    (grid : Fin m → ℝ × ℝ)
    (hgrid : ∀ q, 0 ≤ (grid q).1 ∧ 0 ≤ (grid q).2)
    (permutations : Fin k → Equiv.Perm (Fin n)) :
    Workflow G X grid permutations := by
  classical
  -- Standardization, sample counts and positive dimensions specify the application. Only the
  -- initial unit direction needs a positive dimension; selection also works on an empty grid.
  let fits : TuningRuns G X grid permutations := {
    original := fun q => threeFits (Gᵀ * X) hp₂ (hgrid q)
    permuted := fun q r => fit (Gᵀ * permuteRows X (permutations r)) hp₂ (hgrid q) }
  let valid := univ.filter fits.Valid
  by_cases h : valid.Nonempty
  · let best := valid.exists_max_image fits.score h
    let ties := valid.filter fun j => fits.score j = fits.score best.choose
    have ht : ties.Nonempty := ⟨best.choose, mem_filter.mpr ⟨best.choose_spec.1, rfl⟩⟩
    refine ⟨fits, some (ties.min' ht), ?_⟩
    obtain ⟨hv, he⟩ := mem_filter.mp (ties.min'_mem ht)
    refine ⟨(mem_filter.mp hv).2, fun j hj => ?_, fun j hj hj' => ?_⟩
    · rw [he]
      exact best.choose_spec.2 j (mem_filter.mpr ⟨mem_univ _, hj⟩)
    · exact ties.min'_le j (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hj⟩, hj'.trans he⟩)
  · exact ⟨fits, none, fun j hj => h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩⟩

/-- **Sparse canonical correlation cross-tissue features.** Construct the diagonal penalized
CCA workflow for standardized cis-genotypes and expression, with cross product `Gᵀ * X` and
objective `uᵀ (Gᵀ * X) v`. Replace classical Gram normalization by Euclidean squared lengths
at most one and impose the two `ℓ₁` bounds. Each coordinate update maximizes this objective
with the other weight fixed, has a soft threshold certificate, and has zero strictly
subthreshold coordinates. Small penalties promote sparsity, without a universal support-size
claim or a claim about every tied maximizer.

Start every fit with unit Euclidean tissue weights and alternate until convergence. Each
returned pair is the limit of the alternating updates and is optimal in both coordinates;
coordinatewise optimality does not assert global joint maximality. Fit three pairs by
successive rank one least-squares residualization. Evaluate the first pair on the original
data and each of `k` row permutations over the given ordered grid. Select the first valid
maximizer of the absolute difference between the original Fisher-transformed correlation and
its permutation mean. An invalid grid point does not discard valid alternatives; there is
no selection exactly when no grid point is valid.

The returned `Workflow.features` is precisely the three vectors `Xω₂⁽¹⁾, Xω₂⁽²⁾, Xω₂⁽³⁾`,
linear combinations across tissues, with no positivity or sum-to-one requirement. Sample
size at least two, positive dimensions, a nonempty grid, positive permutation count, and
nonnegative penalties are explicit. Fisher scores require positive centered sums of squares
and correlations in `(-1, 1)`; nonnegative penalties alone do not ensure these conditions.
The first-entry tie rule is a deterministic convention. This wanted construction records
converged fits; it supplies no proof that arbitrary initializations converge.

Sources: H. Feng et al., PLoS Genetics 17 (2021), e1008973, Methods “sCCA” and “sCCA-TWAS”,
https://doi.org/10.1371/journal.pgen.1008973; D. M. Witten, R. Tibshirani and T. Hastie,
Biostatistics 10 (2009), 515–534, https://doi.org/10.1093/biostatistics/kxp008. -/
public noncomputable def sparseCanonicalCorrelationFeatures (n p₁ p₂ m k : ℕ)
    (G : Matrix (Fin n) (Fin p₁) ℝ) (X : Matrix (Fin n) (Fin p₂) ℝ)
    (hG : MathlibExt.Biology.StatisticalGenetics.LDScore.IsStandardized G)
    (hX : MathlibExt.Biology.StatisticalGenetics.LDScore.IsStandardized X)
    (hn : 2 ≤ n) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hm : 0 < m) (hk : 0 < k)
    (grid : Fin m → ℝ × ℝ)
    (hgrid : ∀ q, 0 ≤ (grid q).1 ∧ 0 ≤ (grid q).2)
    (permutations : Fin k → Equiv.Perm (Fin n)) :
    Workflow G X grid permutations :=
  fitWorkflow n p₁ p₂ m k G X hG hX hn hp₁ hp₂ hm hk grid hgrid permutations

end WantedExt.Biology.SparseCanonicalCorrelationWanted
