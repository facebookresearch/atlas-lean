/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultilayerSISThreshold.Model
public import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Entries
public import MathlibExt.LinearAlgebra.Matrix.Irreducible
import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Comparison
import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Equilibrium
import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Infection
import Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal.Population
import Domains.Biology.Neuroscience.PerronHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The threshold dichotomy on the occupied pairs

For finite classes and patches, assume `Occupied P π e`: the parameters are admissible, `e` is an
injection `S → Class × Patch`, the stationary population `π` is positive on its range and `0`
elsewhere, and every pair has a path to an occupied pair of its class. The infected fractions on `S`
solve the abstract SIS system of the principal submatrices of `B F(π) - D - L(π)` and `B F(π)`,
perturbed by the distance of the population to `π` and by the infection carried by the emptying
pairs. Taking `S` to be all pairs gives the dichotomy for strongly connected layers, and taking `S`
to be the sink nodes gives the reduced one.

Solutions start at feasible states. The limit of the residual requires that `S` is finite and that
the population converges to `π`. Positivity requires that `subA P e π` is irreducible, and the
threshold results require this for a finite nonempty `S`. Stability, distances and attraction are
those of the observation `observe e`, which keeps the occupied fractions and all population counts.
Attraction and instability assume that the population converges to `π` from every state of the
domain. Instability also requires states of the domain with nonzero full infection whose
observations are arbitrarily close to `(0, π)`.

## Main results

* `Occupied.tendsto_residual`: the observed infection field approaches the limiting one.
* `Occupied.occupied_pos`: nonzero full initial infection gives positivity at every occupied pair
  for every `t > 0`.
* `Occupied.stable_zero`, `Occupied.basin_zero`: the disease-free state at nonpositive threshold.
* `Occupied.exists_endemic`: the endemic state at positive threshold.
* `Occupied.not_stable_zero`: instability of the disease-free state at positive threshold.
* `Occupied.pos_of_endemic`: a positive equilibrium forces a positive threshold.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal

open Matrix Filter Set
open scoped Topology
open MetaMathlibExt.Matrix (IsSupportIrreducible)
open WantedExt.Biology.MultilayerSISThresholdWanted

variable {Class Patch : Type*} [Fintype Class] [Fintype Patch] [DecidableEq Class]
  [DecidableEq Patch] {P : Params Class Patch} {S : Type*}

/-- Admissible parameters `P` and a stationary population `π` that is positive exactly on the range
of the injection `e` and `0` elsewhere, such that from every patch each class can reach a patch
that it occupies. -/
structure Occupied (P : Params Class Patch) (π : Class × Patch → ℝ) (e : S → Class × Patch) :
    Prop where
  admissible : Admissible P
  inj : Function.Injective e
  stationary : populationField P π = 0
  pos : ∀ s, 0 < π (e s)
  zero : ∀ a, a ∉ Set.range e → π a = 0
  reach : ∀ a : Class × Patch, ∃ s, (e s).1 = a.1 ∧ Reachable P a.1 a.2 (e s).2

/-- The infected fractions on the occupied pairs together with all population counts. -/
def observe (e : S → Class × Patch) (s : (Class × Patch → ℝ) × (Class × Patch → ℝ)) :
    (S → ℝ) × (Class × Patch → ℝ) := (fun a => s.1 (e a), s.2)

/-- The linearization `B F(x) - D - L(x)` with rows and columns reindexed by `e`, a principal
submatrix when `e` is injective. -/
noncomputable def subA (P : Params Class Patch) (e : S → Class × Patch) (x : Class × Patch → ℝ) :
    Matrix S S ℝ := (linearMatrix P x).submatrix e e

/-- The infection matrix `B F(x)` with rows and columns reindexed by `e`, a principal submatrix when
`e` is injective. -/
noncomputable def subC (P : Params Class Patch) (e : S → Class × Patch) (x : Class × Patch → ℝ) :
    Matrix S S ℝ := (forceMatrix P x).submatrix e e

namespace Occupied

variable {π : Class × Patch → ℝ} {e : S → Class × Patch}

omit [Fintype Class] [DecidableEq Class] [DecidableEq Patch] in
private theorem nonneg (h : Occupied P π e) (a : Class × Patch) : 0 ≤ π a := by
  by_cases ha : a ∈ Set.range e
  · obtain ⟨s, rfl⟩ := ha
    exact (h.pos s).le
  · exact (h.zero a ha).ge

private theorem linearMatrix_eq_zero (h : Occupied P π e) (s : S) {b : Class × Patch}
    (hb : b ∉ Set.range e) : linearMatrix P π (e s) b = 0 := by
  have hne : e s ≠ b := fun h' => hb ⟨s, h'⟩
  rw [linearMatrix_apply_ne hne, forceMatrix_apply, h.zero b hb]
  simp

private theorem forceMatrix_eq_zero (h : Occupied P π e) (s : S) {b : Class × Patch}
    (hb : b ∉ Set.range e) : forceMatrix P π (e s) b = 0 := by
  rw [forceMatrix_apply, h.zero b hb]
  simp

private theorem subC_nonneg (h : Occupied P π e) (a b : S) : 0 ≤ subC P e π a b :=
  forceMatrix_nonneg h.admissible h.nonneg _ _

private theorem subC_diag_pos (h : Occupied P π e) (a : S) : 0 < subC P e π a a :=
  forceMatrix_pos h.admissible h.nonneg rfl (h.pos a)

private theorem subC_le_subA (h : Occupied P π e) {a b : S} (hab : a ≠ b) :
    subC P e π a b ≤ subA P e π a b :=
  forceMatrix_le_linearMatrix h.admissible h.nonneg (h.inj.ne hab)

private theorem subA_nonneg (h : Occupied P π e) {a b : S} (hab : a ≠ b) : 0 ≤ subA P e π a b :=
  linearMatrix_nonneg h.admissible h.nonneg (h.inj.ne hab)

/-! ### Positivity on the occupied pairs -/

variable {z : ℝ → (Class × Patch → ℝ) × (Class × Patch → ℝ)}

/-- If the linearization on the occupied pairs is irreducible, a solution from a feasible state with
nonzero infection has positive infected fractions at every occupied pair at every positive time. -/
theorem occupied_pos (h : Occupied P π e) (hirr : IsSupportIrreducible (subA P e π))
    (hz : Solution (field P) z) (h0 : z 0 ∈ feasible Class Patch) (hne : (z 0).1 ≠ 0) {t : ℝ}
    (ht : 0 < t) (s : S) : 0 < (z t).1 (e s) := by
  have hP := h.admissible
  have hf := solution_feasible hP hz h0 ht.le
  have hx : ∀ a, 0 ≤ (z t).2 a := fun a => (hf.2 a).le
  refine lt_of_le_of_ne (hf.1 (e s)).1 fun hs => ?_
  -- a zero spreads to all occupied pairs
  have h1 : ∀ s', (z t).1 (e s') = 0 := by
    intro s'
    induction hirr s s' with
    | refl => exact hs.symm
    | @tail k l _ hkl ih =>
      have hne' : e k ≠ e l := h.inj.ne hkl.1
      exact infected_eq_zero_of_linearMatrix_pos hP hz h0 ht ih
        (linearMatrix_pos hP hx hne' (hf.2 _) (hf.2 _)
          (of_linearMatrix_ne_zero hP hne' hkl.2))
  -- and backwards along the movement rates to all pairs
  refine infected_ne_zero hP hz h0 hne ht.le (funext fun a => ?_)
  obtain ⟨s', hs1, hs2⟩ := h.reach a
  have h2 : (z t).1 (a.1, (e s').2) = 0 := by
    rw [← hs1]
    exact h1 s'
  have h3 : ∀ k, Relation.ReflTransGen (fun u v => u ≠ v ∧ 0 < P.move a.1 u v) k (e s').2 →
      (z t).1 (a.1, k) = 0 := by
    intro k hk
    induction hk using Relation.ReflTransGen.head_induction_on with
    | refl => exact h2
    | @head k l hkl _ ih =>
      have hne' : ((a.1, l) : Class × Patch) ≠ (a.1, k) := fun h' =>
        hkl.1 (congrArg Prod.snd h').symm
      exact infected_eq_zero_of_linearMatrix_pos hP hz h0 ht ih
        (linearMatrix_pos hP hx hne' (hf.2 _) (hf.2 _) (Or.inr ⟨rfl, hkl.2⟩))
  exact h3 a.2 hs2

end Occupied

private theorem close_mono {A₀ C₀ A C : Matrix S S ℝ} {i : S → ℝ} {ε ε' : ℝ}
    (hc : Close A₀ C₀ A C i ε) (hε : ε ≤ ε') : Close A₀ C₀ A C i ε' :=
  ⟨fun a b => (hc.1 a b).trans hε, fun a b => (hc.2.1 a b).trans hε,
    fun a => (hc.2.2 a).trans hε⟩

variable [Fintype S]

-- `PerronHamiltonian.perron_eigenvalue` for the spectral abscissa and entries in `(0, 1]`.
private theorem exists_perron [Nonempty S] [DecidableEq S] {A₀ : Matrix S S ℝ}
    (hirr : IsSupportIrreducible A₀) (hoff : ∀ a b, a ≠ b → 0 ≤ A₀ a b) :
    ∃ v : S → ℝ, (∀ a, 0 < v a) ∧ (∀ a, v a ≤ 1) ∧
      ∀ a, (A₀ *ᵥ v) a = spectralAbscissa A₀ * v a := by
  obtain ⟨q, hq, hsum, hAq, -⟩ :=
    Domains.Biology.Neuroscience.PerronHamiltonian.perron_eigenvalue hoff hirr 0 (M := A₀) (by simp)
  refine ⟨q, hq, fun a => ?_, fun a => ?_⟩
  · rw [← hsum]
    exact Finset.single_le_sum (fun b _ => (hq b).le) (Finset.mem_univ a)
  · rw [hAq, Domains.Biology.Neuroscience.PerronHamiltonian.perronEigenvalue_eq]
    rfl

-- The infection input from the pairs outside the range of `e`.
private noncomputable def input (P : Params Class Patch) (e : S → Class × Patch)
    (x : Class × Patch → ℝ) (s : S) : ℝ :=
  ∑ b ∈ (Finset.univ.image e)ᶜ, linearMatrix P x (e s) b

private theorem sum_split {e : S → Class × Patch} (he : Function.Injective e)
    (f : Class × Patch → ℝ) : ∑ b, f b = ∑ s, f (e s) + ∑ b ∈ (Finset.univ.image e)ᶜ, f b := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.image e) f,
    Finset.sum_image fun a _ b _ h => he h]

private theorem mem_compl_image {e : S → Class × Patch} {b : Class × Patch} :
    b ∈ (Finset.univ.image e)ᶜ ↔ b ∉ Set.range e := by simp

namespace Occupied

variable {π : Class × Patch → ℝ} {e : S → Class × Patch}

private theorem sum_subA_le (h : Occupied P π e) (a : S) :
    ∑ b, subA P e π a b ≤ ∑ b, subC P e π a b := by
  have h1 := sum_linearMatrix (P := P) (x := π) (e a)
  rw [sum_split h.inj, sum_split h.inj,
    Finset.sum_eq_zero fun b hb => h.linearMatrix_eq_zero a (mem_compl_image.1 hb),
    Finset.sum_eq_zero fun b hb => h.forceMatrix_eq_zero a (mem_compl_image.1 hb),
    add_zero, add_zero] at h1
  have h2 := h.admissible.2.2.2 (e a)
  change ∑ b, linearMatrix P π (e a) (e b) ≤ ∑ b, forceMatrix P π (e a) (e b)
  linarith

/-! ### The perturbed system -/

variable {z : ℝ → (Class × Patch → ℝ) × (Class × Patch → ℝ)}

private theorem isPerturbed (h : Occupied P π e) (hz : Solution (field P) z)
    (h0 : z 0 ∈ feasible Class Patch) :
    IsPerturbed (fun t => subA P e (z t).2) (fun t => subC P e (z t).2)
      (fun t => input P e (z t).2) (fun t s => (z t).1 (e s))
      (fun t s => (field P (z t)).1 (e s)) := by
  have hP := h.admissible
  have hf : ∀ t, 0 ≤ t → z t ∈ feasible Class Patch := fun t ht => solution_feasible hP hz h0 ht
  -- the field splits into the occupied part and a small nonnegative rest
  have hsplit : ∀ t s, (field P (z t)).1 (e s) =
      (subA P e (z t).2 *ᵥ fun s => (z t).1 (e s)) s -
        (z t).1 (e s) * (subC P e (z t).2 *ᵥ fun s => (z t).1 (e s)) s +
      ∑ b ∈ (Finset.univ.image e)ᶜ, (linearMatrix P (z t).2 (e s) b -
        (z t).1 (e s) * forceMatrix P (z t).2 (e s) b) * (z t).1 b := by
    intro t s
    rw [field_fst]
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_split h.inj, sum_split h.inj (fun b => forceMatrix P (z t).2 (e s) b * (z t).1 b)]
    simp only [subA, subC, Matrix.submatrix_apply, sub_mul, Finset.sum_sub_distrib, mul_add,
      Finset.mul_sum, mul_assoc]
    ring
  have hrest : ∀ t, 0 ≤ t → ∀ s, ∀ b ∈ (Finset.univ.image e)ᶜ,
      0 ≤ (linearMatrix P (z t).2 (e s) b - (z t).1 (e s) * forceMatrix P (z t).2 (e s) b) *
        (z t).1 b ∧
      (linearMatrix P (z t).2 (e s) b - (z t).1 (e s) * forceMatrix P (z t).2 (e s) b) *
        (z t).1 b ≤ linearMatrix P (z t).2 (e s) b := by
    intro t ht s b hb
    have hx : ∀ a, 0 ≤ (z t).2 a := fun a => ((hf t ht).2 a).le
    have hne : e s ≠ b := fun h' => mem_compl_image.1 hb ⟨s, h'⟩
    have h1 := forceMatrix_le_linearMatrix hP hx hne
    have h2 := forceMatrix_nonneg hP hx (e s) b
    have h3 := (hf t ht).1 (e s)
    have h4 := (hf t ht).1 b
    have h5 : 0 ≤ linearMatrix P (z t).2 (e s) b -
        (z t).1 (e s) * forceMatrix P (z t).2 (e s) b := by nlinarith [h3.1, h3.2]
    have h6 : 0 ≤ (z t).1 (e s) * forceMatrix P (z t).2 (e s) b := mul_nonneg h3.1 h2
    exact ⟨mul_nonneg h5 h4.1, by nlinarith [h4.1, h4.2]⟩
  refine ⟨fun s t ht => ?_, fun t ht s => ?_, fun t ht s => (hf t ht).1 (e s),
    fun t ht a b => forceMatrix_nonneg hP (fun a => ((hf t ht).2 a).le) _ _,
    fun t ht a b hab => forceMatrix_le_linearMatrix hP (fun a => ((hf t ht).2 a).le)
      (h.inj.ne hab), fun t ht s => ?_, fun t ht s => ?_⟩
  · exact (hasDerivWithinAt_pi.1 (solution_fst hz ht) (e s)).continuousWithinAt
  · exact (hasDerivWithinAt_pi.1 (solution_fst hz ht.le) (e s)).hasDerivAt (Ici_mem_nhds ht)
  · rw [hsplit]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun b hb => (hrest t ht s b hb).1)
  · rw [hsplit]
    exact add_le_add le_rfl (Finset.sum_le_sum fun b hb => (hrest t ht s b hb).2)

private theorem eventually_close (h : Occupied P π e) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 π, Close (subA P e π) (subC P e π) (subA P e x) (subC P e x) (input P e x) ε := by
  have hN : ∀ s, ∑ α, π (α, (e s).2) ≠ 0 := fun s => (sum_patch_pos h.nonneg (h.pos s)).ne'
  have hcA : ∀ s b, ContinuousAt (fun x => linearMatrix P x (e s) b) π := fun s b =>
    continuousAt_linearMatrix (hN s) (h.pos s).ne' b
  have hcC : ∀ s b, ContinuousAt (fun x => forceMatrix P x (e s) b) π := fun s b =>
    continuousAt_forceMatrix (hN s) b
  have h1 : ∀ᶠ x in 𝓝 π, ∀ a b, |subA P e x a b - subA P e π a b| ≤ ε :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      (hcA a (e b)).eventually (Metric.closedBall_mem_nhds _ hε)
  have h2 : ∀ᶠ x in 𝓝 π, ∀ a b, |subC P e x a b - subC P e π a b| ≤ ε :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      (hcC a (e b)).eventually (Metric.closedBall_mem_nhds _ hε)
  have h3 : ∀ᶠ x in 𝓝 π, ∀ s, input P e x s ≤ ε := by
    refine eventually_all.2 fun s => ?_
    have hc : Tendsto (fun x => input P e x s) (𝓝 π) (𝓝 (input P e π s)) :=
      tendsto_finsetSum _ fun b _ => hcA s b
    have h0 : input P e π s = 0 := Finset.sum_eq_zero fun b hb =>
      h.linearMatrix_eq_zero s (mem_compl_image.1 hb)
    rw [h0] at hc
    exact (hc.eventually (gt_mem_nhds hε)).mono fun x hx => hx.le
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 using ⟨hx1, hx2, hx3⟩

private theorem close_of_tendsto (h : Occupied P π e)
    (hlim : Tendsto (fun t => (z t).2) atTop (𝓝 π)) :
    ∀ ε > 0, ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → Close (subA P e π) (subC P e π) (subA P e (z t).2)
      (subC P e (z t).2) (input P e (z t).2) ε := by
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (h.eventually_close hε))
  exact ⟨max T 0, le_max_right _ _, fun t ht => hT t ((le_max_left _ _).trans ht)⟩

/-- Along a solution from a feasible state whose population converges to `π`, the infection field
at an occupied pair approaches that of the limiting system of `subA P e π` and `subC P e π`. -/
theorem tendsto_residual (h : Occupied P π e) (hz : Solution (field P) z)
    (h0 : z 0 ∈ feasible Class Patch) (hlim : Tendsto (fun t => (z t).2) atTop (𝓝 π)) (a : S) :
    Tendsto (fun t => (field P (z t)).1 (e a) -
      ((subA P e π *ᵥ (observe e (z t)).1) a -
        (observe e (z t)).1 a * (subC P e π *ᵥ (observe e (z t)).1) a)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set N : ℝ := 2 * Fintype.card S + 1 with hN
  have hN0 : 0 < N := by positivity
  obtain ⟨T, hT, hT'⟩ := h.close_of_tendsto hlim (ε / (2 * N)) (by positivity)
  refine ⟨T, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero]
  refine ((h.isPerturbed hz h0).abs_sub_le (hT.trans ht) (hT' t ht) a).trans_lt ?_
  rw [← hN]
  have : N * (ε / (2 * N)) = ε / 2 := by field_simp
  rw [this]
  exact half_lt_self hε

/-! ### Stability -/

variable {D : Set ((Class × Patch → ℝ) × (Class × Patch → ℝ))}

-- Barriers for the abstract system around `w` give Lyapunov stability of `(w, π)`.
private theorem projectedStable (h : Occupied P π e) (hD : D ⊆ feasible Class Patch) {w : S → ℝ}
    (hbar : ∀ θ > 0, ∃ ε > 0, ∃ η > 0, ∀ {A C : ℝ → Matrix S S ℝ} {i : ℝ → S → ℝ}
      {q q' : ℝ → S → ℝ}, IsPerturbed A C i q q' →
      (∀ t, 0 ≤ t → Close (subA P e π) (subC P e π) (A t) (C t) (i t) ε) →
      (∀ a, |q 0 a - w a| < η) → ∀ t, 0 ≤ t → ∀ a, |q t a - w a| ≤ θ) :
    ProjectedStable (field P) D (observe e) (w, π) := by
  intro ε hε
  obtain ⟨ε₀, hε₀, η₀, hη₀, hb⟩ := hbar (ε / 2) (half_pos hε)
  obtain ⟨η₁, hη₁, hclose⟩ := Metric.eventually_nhds_iff.1 (h.eventually_close hε₀)
  set N : ℝ := (Fintype.card Patch : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set δ := min η₁ ε with hδ
  have hδ0 : 0 < δ := lt_min hη₁ hε
  refine ⟨min η₀ (δ / (N + 1)), lt_min hη₀ (by positivity), fun z hz hz0 hdist t ht => ?_⟩
  have hf := hD hz0
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hd1 : dist (observe e (z 0)).1 w < η₀ := hdist.1.trans_le (min_le_left _ _)
  have hd2 : dist (z 0).2 π < δ / (N + 1) := hdist.2.trans_le (min_le_right _ _)
  have hx : ∀ s, 0 ≤ s → dist (z s).2 π < δ := fun s hs => by
    refine (dist_population_le h.admissible (solution_snd hz) h.stationary hs).trans_lt ?_
    have h1 : N * dist (z 0).2 π ≤ N * (δ / (N + 1)) := mul_le_mul_of_nonneg_left hd2.le hN0
    refine h1.trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hq := hb (h.isPerturbed hz hf)
    (fun s hs => hclose ((hx s hs).trans_le (min_le_left _ _)))
    (fun a => (dist_le_pi_dist (observe e (z 0)).1 w a).trans_lt hd1) t ht
  rw [Prod.dist_eq]
  refine max_lt ?_ ((hx t ht).trans_le (min_le_right _ _))
  exact ((dist_pi_le_iff (half_pos hε).le).2 hq).trans_lt (half_lt_self hε)

/-- Let `S` be finite and nonempty. If the linearization on the occupied pairs is irreducible with
nonpositive spectral abscissa, the disease-free state `(0, π)` is Lyapunov stable under `observe e`
relative to any set of feasible states. -/
theorem stable_zero [Nonempty S] [DecidableEq S] (h : Occupied P π e)
    (hirr : IsSupportIrreducible (subA P e π)) (hD : D ⊆ feasible Class Patch)
    (hμ : spectralAbscissa (subA P e π) ≤ 0) :
    ProjectedStable (field P) D (observe e) (0, π) := by
  obtain ⟨v, hv, hv1, hAv⟩ := exists_perron hirr fun a b hab => h.subA_nonneg hab
  obtain ⟨i, hi⟩ := Finite.exists_min v
  refine h.projectedStable hD fun θ hθ => ?_
  obtain ⟨ε, hε, κ, -, hb⟩ := exists_upper_barrier hv hv1 h.subC_nonneg h.subC_diag_pos le_rfl
    (fun a => by rw [zero_mul, hAv]; exact mul_nonpos_of_nonpos_of_nonneg hμ (hv a).le) hθ le_rfl
  refine ⟨ε, hε, θ * v i, mul_pos hθ (hv i), fun hpert hclose hq0 t ht a => ?_⟩
  have h1 := hb hpert 0 le_rfl hclose (fun a => by
    have h2 := (abs_lt.1 (hq0 a)).2
    have h3 := mul_le_mul_of_nonneg_left (hi a) hθ.le
    simp only [Pi.zero_apply, sub_zero] at h2
    linarith) t ht a
  have h4 := (hpert.box t ht a).1
  simp only [Pi.zero_apply, sub_zero, abs_of_nonneg h4]
  nlinarith [hv1 a]

/-- Let `S` be finite and nonempty. If the linearization on the occupied pairs is irreducible with
nonpositive spectral abscissa, the disease-free state `(0, π)` attracts, under `observe e`, every
state of a set of feasible states whose populations converge to `π`. -/
theorem basin_zero [Nonempty S] [DecidableEq S] (h : Occupied P π e)
    (hirr : IsSupportIrreducible (subA P e π)) (hD : D ⊆ feasible Class Patch)
    (hlim : ∀ s ∈ D, s.2 ∈ basin (populationField P) {x | ∀ a, 0 < x a} π)
    (hμ : spectralAbscissa (subA P e π) ≤ 0) :
    projectedBasin (field P) D (observe e) (0, π) = D := by
  obtain ⟨v, hv, hv1, hAv⟩ := exists_perron hirr fun a b hab => h.subA_nonneg hab
  refine Set.Subset.antisymm (fun s hs => hs.1) fun s hs => ⟨hs, fun z hz hz0 => ?_⟩
  have hx : Tendsto (fun t => (z t).2) atTop (𝓝 π) :=
    (hlim s hs).2 _ (solution_snd hz) (by rw [hz0])
  have hf : z 0 ∈ feasible Class Patch := by rw [hz0]; exact hD hs
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun a => ?_) hx
  exact tendsto_zero (h.isPerturbed hz hf) (h.close_of_tendsto hx) hv hv1 h.subC_nonneg
    h.subC_diag_pos (fun a => by rw [hAv]; exact mul_nonpos_of_nonpos_of_nonneg hμ (hv a).le) a

/-- Let `S` be finite and nonempty. If the linearization on the occupied pairs is irreducible with
positive spectral abscissa, the limiting system has an equilibrium `p` with entries in `(0, 1]`.
Relative to any set of feasible states whose populations converge to `π`, the state `(p, π)` is
Lyapunov stable under `observe e` and attracts exactly the states with nonzero full infection. -/
theorem exists_endemic [Nonempty S] [DecidableEq S] (h : Occupied P π e)
    (hirr : IsSupportIrreducible (subA P e π)) (hD : D ⊆ feasible Class Patch)
    (hlim : ∀ s ∈ D, s.2 ∈ basin (populationField P) {x | ∀ a, 0 < x a} π)
    (hμ : 0 < spectralAbscissa (subA P e π)) :
    ∃ p : S → ℝ, (∀ a, 0 < p a) ∧ p ∈ box S ∧
      (∀ a, (subA P e π *ᵥ p) a = p a * (subC P e π *ᵥ p) a) ∧
      ProjectedStable (field P) D (observe e) (p, π) ∧
      projectedBasin (field P) D (observe e) (p, π) = {s | s ∈ D ∧ s.1 ≠ 0} := by
  obtain ⟨v, hv, hv1, hAv⟩ := exists_perron hirr fun a b hab => h.subA_nonneg hab
  obtain ⟨p, hp, hp1, hpeq⟩ := exists_equilibrium h.subC_nonneg (fun a b hab => h.subC_le_subA hab)
    h.sum_subA_le hμ hv hv1 hAv
  obtain ⟨i, hi⟩ := Finite.exists_min p
  refine ⟨p, hp, fun a => ⟨(hp a).le, hp1 a⟩, hpeq, h.projectedStable hD fun θ hθ => ?_, ?_⟩
  · -- constant barriers on both sides
    set θ' := min θ (1 / 2) with hθ'
    have hθ'0 : 0 < θ' := lt_min hθ (by norm_num)
    have hθ'1 : θ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hθ'θ : θ' ≤ θ := min_le_left _ _
    obtain ⟨ε₁, hε₁, κ₁, -, hb₁⟩ := exists_upper_barrier hp hp1 h.subC_nonneg h.subC_diag_pos
      zero_le_one (fun a => by rw [one_mul]; exact (hpeq a).le) hθ'0 le_rfl
    obtain ⟨ε₂, hε₂, hb₂⟩ := exists_lower_barrier hp hp1 h.subC_nonneg h.subC_diag_pos
      (fun a => (hpeq a).ge) hθ'0
    obtain ⟨κ₂, -, hb₂⟩ := hb₂ (1 - θ') (by linarith) le_rfl
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, θ' * p i, mul_pos hθ'0 (hp i),
      fun hpert hclose hq0 t ht a => ?_⟩
    have hm' : ∀ a, θ' * p i ≤ θ' * p a := fun a => mul_le_mul_of_nonneg_left (hi a) hθ'0.le
    have h1 := hb₁ hpert 0 le_rfl (fun t ht => close_mono (hclose t ht) (min_le_left _ _))
      (fun a => by linarith [(abs_lt.1 (hq0 a)).2, hm' a]) t ht a
    have h2 := hb₂ hpert 0 le_rfl (fun t ht => close_mono (hclose t ht) (min_le_right _ _))
      (fun a => by linarith [(abs_lt.1 (hq0 a)).1, hm' a]) t ht a
    have h3 : θ' * p a ≤ θ := by nlinarith [hp1 a, hp a]
    simp only [zero_mul, add_zero, sub_self, sub_zero] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine Set.Subset.antisymm (fun s hs => ⟨hs.1, fun hs0 => ?_⟩) fun s hs =>
      ⟨hs.1, fun z hz hz0 => ?_⟩
    · -- without infection the disease-free solution does not tend to the endemic state
      obtain ⟨x, hx0, hx⟩ := exists_population P s.2
      have hz : Solution (field P) fun t => ((0 : Class × Patch → ℝ), x t) := fun t _ => by
        have h1 : field P ((0 : Class × Patch → ℝ), x t) = (0, populationField P (x t)) := by
          simp [field]
        change HasDerivWithinAt _ (field P ((0 : Class × Patch → ℝ), x t)) (Ici 0) t
        rw [h1]
        exact ((hasDerivAt_const t (0 : Class × Patch → ℝ)).prodMk (hx t)).hasDerivWithinAt
      have h2 := hs.2 _ hz (Prod.ext hs0.symm hx0)
      obtain ⟨a⟩ := ‹Nonempty S›
      have h3 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 (p a)) :=
        (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp h2)) a
      exact (hp a).ne (tendsto_nhds_unique tendsto_const_nhds h3)
    · have hx : Tendsto (fun t => (z t).2) atTop (𝓝 π) :=
        (hlim s hs.1).2 _ (solution_snd hz) (by rw [hz0])
      have hf : z 0 ∈ feasible Class Patch := by rw [hz0]; exact hD hs.1
      refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun a => ?_) hx
      exact tendsto_equilibrium (h.isPerturbed hz hf) (h.close_of_tendsto hx) hp hp1
        h.subC_nonneg h.subC_diag_pos hpeq
        (fun t ht a => h.occupied_pos hirr hz hf (by rw [hz0]; exact hs.2) ht a) a

/-- Let `S` be finite and nonempty. If the linearization on the occupied pairs is irreducible with
positive spectral abscissa, the disease-free state `(0, π)` is not Lyapunov stable under `observe e`
relative to a set of feasible states whose populations converge to `π`, provided that the set has
states with nonzero full infection and observations arbitrarily close to `(0, π)`. -/
theorem not_stable_zero [Nonempty S] [DecidableEq S] (h : Occupied P π e)
    (hirr : IsSupportIrreducible (subA P e π)) (hD : D ⊆ feasible Class Patch)
    (hlim : ∀ s ∈ D, s.2 ∈ basin (populationField P) {x | ∀ a, 0 < x a} π)
    (hsmall : ∀ η > 0, ∃ s ∈ D, s.1 ≠ 0 ∧ dist (observe e s) (0, π) < η)
    (hμ : 0 < spectralAbscissa (subA P e π)) :
    ¬ ProjectedStable (field P) D (observe e) (0, π) := by
  intro hst
  obtain ⟨p, hp, -, -, -, hbasin⟩ := h.exists_endemic hirr hD hlim hμ
  obtain ⟨a⟩ := ‹Nonempty S›
  obtain ⟨η, hη, hη'⟩ := hst (p a / 2) (half_pos (hp a))
  obtain ⟨s, hsD, hs0, hsη⟩ := hsmall η hη
  obtain ⟨z, hz0, hz⟩ := exists_solution h.admissible (hD hsD)
  have hmem : s ∈ projectedBasin (field P) D (observe e) (p, π) := by
    rw [hbasin]; exact ⟨hsD, hs0⟩
  have h1 : Tendsto (fun t => (z t).1 (e a)) atTop (𝓝 (p a)) :=
    (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp (hmem.2 z hz hz0))) a
  obtain ⟨t, ht, ht0⟩ := ((h1.eventually (lt_mem_nhds (half_lt_self (hp a)))).and
    (eventually_ge_atTop 0)).exists
  have h2 := hη' z hz (by rw [hz0]; exact hsD) (by rw [hz0]; exact hsη) t ht0
  rw [Prod.dist_eq, max_lt_iff] at h2
  have h3 := (dist_le_pi_dist (observe e (z t)).1 0 a).trans_lt h2.1
  have h4 : (z t).1 (e a) < p a / 2 := by
    have := (abs_lt.1 (by simpa [Real.dist_eq, observe] using h3)).2
    exact this
  linarith

/-- Let `S` be finite and nonempty. If the linearization on the occupied pairs is irreducible and
the limiting system has a positive equilibrium, the spectral abscissa of the linearization is
positive. -/
theorem pos_of_endemic [Nonempty S] [DecidableEq S] (h : Occupied P π e)
    (hirr : IsSupportIrreducible (subA P e π)) {p : S → ℝ} (hp : ∀ a, 0 < p a)
    (hpeq : ∀ a, (subA P e π *ᵥ p) a = p a * (subC P e π *ᵥ p) a) :
    0 < spectralAbscissa (subA P e π) := by
  obtain ⟨v, hv, -, hAv⟩ := exists_perron hirr fun a b hab => h.subA_nonneg hab
  exact pos_of_equilibrium (fun a b hab => h.subA_nonneg hab) h.subC_nonneg h.subC_diag_pos hv hAv
    hp hpeq

end Occupied

end Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal
