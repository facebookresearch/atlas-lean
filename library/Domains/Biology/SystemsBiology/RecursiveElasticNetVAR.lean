/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedElasticNet
public import MathlibExt.Probability.Statistics.SampleStandardize

/-!
# Recursive elastic net for lag-one gene networks

For each response gene, re-fit the weighted elastic net with penalties computed from the
previous fit. Both the naive and bias-corrected versions update from the coefficients they
actually reported. Argmin is a relation, so the zero-ridge case does not require a tie-break.
-/

@[expose] public section

namespace Domains.Biology.RecursiveElasticNetVAR

open MathlibExt.Probability.Statistics.ElasticNet Set Matrix
open scoped NNReal

noncomputable section

/-- For a positive offset `δ` and a real previously fitted coefficient `x`, the next
absolute-value penalty weight is `1 / (|x| + δ)`, including when `x = 0`.

Sources: Shimamura et al., Methods, Recursive Elastic Net, step 2 before Eq. (10),
<https://doi.org/10.1186/1752-0509-3-41>. -/
def weight (δ : {d : ℝ // 0 < d}) (x : ℝ) : ℝ := (|x| + δ.val)⁻¹

/-- For positive `δ`, every real previous coefficient gives a positive, finite update weight.

Sources: Shimamura et al., Methods, Recursive Elastic Net, step 2 before Eq. (10),
<https://doi.org/10.1186/1752-0509-3-41>. -/
theorem weight_pos (δ : {d : ℝ // 0 < d}) (x : ℝ) : 0 < weight δ x :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (abs_nonneg x) δ.property)

/-- For positive `δ` and real `x, y`, the weight at `x` is at most the weight at `y` exactly
when `|y| ≤ |x|`. In particular zero has the largest weight, not an infinite weight.

Sources: derived from Shimamura et al., Methods, Recursive Elastic Net, step 2 before Eq. (10),
<https://doi.org/10.1186/1752-0509-3-41>. -/
theorem weight_le_weight_iff (δ : {d : ℝ // 0 < d}) (x y : ℝ) :
    weight δ x ≤ weight δ y ↔ |y| ≤ |x| := by
  unfold weight
  rw [inv_le_inv₀ (add_pos_of_nonneg_of_pos (abs_nonneg x) δ.property)
    (add_pos_of_nonneg_of_pos (abs_nonneg y) δ.property), add_le_add_iff_right]

/-- For a finite real design and response, nonnegative penalties `l₁, l₂` and positive `δ`, a
coefficient path starts from a minimizer of the unit-weight elastic net. At each successor it
uses weights `1 / (|previous k| + δ)` in the same objective. Both at initialization and at
every successor it reports the minimizer itself if `corrected = false`, and `(1+l₂)` times
the minimizer if `corrected = true`. A finite run uses the desired prefix of this path.

Sources: Shimamura et al., Methods, Eqs. (3)–(8), (10)–(11),
<https://doi.org/10.1186/1752-0509-3-41>. -/
def IsRecursiveFit {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (z : τ → ℝ) (l₁ l₂ : ℝ≥0) (δ : {d : ℝ // 0 < d})
    (corrected : Bool) (path : ℕ → ι → ℝ) : Prop :=
  let c : ℝ := if corrected then 1 + (l₂ : ℝ) else 1
  (∃ b, IsMinOn (weightedObjective X z l₁ l₂ 1) univ b ∧ path 0 = c • b) ∧
    ∀ n, ∃ b, IsMinOn (weightedObjective X z l₁ l₂ (fun k => weight δ (path n k))) univ b ∧
      path (n + 1) = c • b

/-- For a finite real design and response, nonnegative `l₁`, strictly positive `l₂` and positive
`δ`, there is exactly one infinite recursive fit path, for either choice of bias correction.
No rank assumption is needed, and a finite run reads a prefix of the unique path.

Sources: derived here for the recursion of Shimamura et al., Methods, Eqs. (10)–(11),
<https://doi.org/10.1186/1752-0509-3-41>. -/
theorem existsUnique_recursiveFit {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (z : τ → ℝ) (l₁ l₂ : ℝ≥0)
    (h₂ : 0 < (l₂ : ℝ)) (δ : {d : ℝ // 0 < d}) (corrected : Bool) :
    ∃! path, IsRecursiveFit X z l₁ l₂ δ corrected path := by
  let c : ℝ := if corrected then 1 + (l₂ : ℝ) else 1
  have hi := existsUnique_isMinOn_weightedObjective X z l₁.coe_nonneg h₂
    (w := (1 : ι → ℝ)) (fun _ => zero_le_one)
  have hs (prev : ι → ℝ) : ∃! b,
      IsMinOn (weightedObjective X z l₁ l₂ (fun k => weight δ (prev k))) univ b :=
    existsUnique_isMinOn_weightedObjective X z l₁.coe_nonneg h₂
      (fun k => (weight_pos δ (prev k)).le)
  let start := hi.exists.choose
  let step (v : ι → ℝ) := (hs v).exists.choose
  let path : ℕ → ι → ℝ := Nat.rec (c • start) (fun _ prev => c • step prev)
  refine ⟨path, ⟨⟨start, hi.exists.choose_spec, rfl⟩,
    fun n => ⟨step (path n), (hs _).exists.choose_spec, rfl⟩⟩, ?_⟩
  intro q hq
  funext n
  induction n with
  | zero =>
    obtain ⟨b, hb, he⟩ := hq.1
    exact he.trans (congrArg (c • ·) (hi.unique hb hi.exists.choose_spec))
  | succ n ih =>
    obtain ⟨b, hb, he⟩ := hq.2 n
    rw [ih] at hb
    exact he.trans (congrArg (c • ·) ((hs _).unique hb (hs _).exists.choose_spec))

/-- Along an uncorrected recursive fit on a finite real design, with nonnegative `l₁`, positive
`l₂, δ`, the next support is contained in the previous support **if**, at every previously zero
coordinate, the absolute column score against the next fit's residual excluding that coordinate
is at most `l₁ / δ`. The other fitted coordinates enter the score; finite weights alone do not
exclude a coordinate from future fits.

Sources: derived here from the weighted criterion and update of Shimamura et al., Eqs. (6), (10),
<https://doi.org/10.1186/1752-0509-3-41>. -/
theorem support_succ_subset_of_score_le {τ ι : Type*} [Fintype τ] [Fintype ι]
    (X : Matrix τ ι ℝ) (z : τ → ℝ) {l₁ l₂ : ℝ≥0}
    (h₂ : 0 < (l₂ : ℝ)) (δ : {d : ℝ // 0 < d}) {path : ℕ → ι → ℝ}
    (hp : IsRecursiveFit X z l₁ l₂ δ false path) (n : ℕ)
    (h : ∀ k, path n k = 0 → |∑ t, X t k *
      (z t - X t ⬝ᵥ path (n + 1) + X t k * path (n + 1) k)| ≤ (l₁ : ℝ) / δ.val) :
    Function.support (path (n + 1)) ⊆ Function.support (path n) := by
  obtain ⟨b, hb, he⟩ := hp.2 n
  have he' : path (n + 1) = b := by simpa using he
  intro k hk
  change path (n + 1) k ≠ 0 at hk
  change path n k ≠ 0
  intro h0
  apply hk
  rw [he']
  apply eq_zero_of_partial_score_le X z h₂ hb k
  simpa only [he', h0, weight, abs_zero, zero_add, div_eq_mul_inv] using h k h0

/-- For real expression data at `N+1` times on finitely many genes, a matrix path is a lag-one
VAR network fit when column `j` is a recursive fit predicting gene `j` at the next time from
all genes at the preceding time. The supplied lag centers `μX`, positive scales `sX` and
response centers `μZ` give design `(y[t,k]−μX[k])/sX[k]` and response `y[t+1,j]−μZ[j]`.
`l₁ j, l₂ j` are nonnegative fixed penalties, `δ` is positive, and `corrected` selects the
bias correction. At iteration `n`, row `i`, column `j` is the coefficient for `i → j`.

Sources: Shimamura et al., Methods, Eqs. (1)–(2), (10)–(11),
<https://doi.org/10.1186/1752-0509-3-41>. -/
def IsVARNetworkFit {ι : Type*} [Fintype ι] {N : ℕ} (y : Fin (N + 1) → ι → ℝ) (μX μZ : ι → ℝ)
    (sX : ι → {s : ℝ // 0 < s}) (l₁ l₂ : ι → ℝ≥0) (δ : {d : ℝ // 0 < d})
    (corrected : Bool) (B : ℕ → Matrix ι ι ℝ) : Prop :=
  ∀ j, IsRecursiveFit (fun t k => (y t.castSucc k - μX k) / (sX k).val : Matrix (Fin N) ι ℝ)
    (fun t => y t.succ j - μZ j) (l₁ j) (l₂ j) δ corrected (fun n i => B n i j)

/-- For a real lag-one coefficient matrix on any gene index type, the inferred directed edges
are exactly the ordered pairs `(i, j)` with `B i j ≠ 0`. Diagonal coefficients are not excluded.

Sources: Shimamura et al., Methods, Vector Autoregressive Model, after Eq. (1),
<https://doi.org/10.1186/1752-0509-3-41>. -/
def networkEdges {ι : Type*} (B : Matrix ι ι ℝ) : Set (ι × ι) := {e | B e.1 e.2 ≠ 0}

/-- For `N+1` real expression observations on a finite gene type, given real lag and response
centers, positive lag scales, nonnegative absolute penalties, strictly positive ridge penalties
at every response gene, positive `δ`, and either bias-correction choice, there is exactly one
matrix path satisfying the columnwise lag-one recursive fit.

Sources: derived here from Shimamura et al., Methods, Eqs. (2), (10)–(11),
<https://doi.org/10.1186/1752-0509-3-41>. -/
theorem existsUnique_VARNetworkFit {ι : Type*} [Fintype ι] {N : ℕ} (y : Fin (N + 1) → ι → ℝ)
    (μX μZ : ι → ℝ) (sX : ι → {s : ℝ // 0 < s}) (l₁ l₂ : ι → ℝ≥0)
    (h₂ : ∀ j, 0 < (l₂ j : ℝ)) (δ : {d : ℝ // 0 < d}) (corrected : Bool) :
    ∃! B, IsVARNetworkFit y μX μZ sX l₁ l₂ δ corrected B := by
  let X : Matrix (Fin N) ι ℝ := fun t k => (y t.castSucc k - μX k) / (sX k).val
  let z (j : ι) (t : Fin N) := y t.succ j - μZ j
  have h (j : ι) : ∃! p, IsRecursiveFit X (z j) (l₁ j) (l₂ j) δ corrected p :=
    existsUnique_recursiveFit X (z j) (l₁ j) (l₂ j) (h₂ j) δ corrected
  refine ⟨fun n i j => (h j).exists.choose n i, fun j => (h j).exists.choose_spec, ?_⟩
  intro B hB
  funext n i j
  have he := (h j).unique (hB j) (h j).exists.choose_spec
  exact congrFun (congrFun he n) i

open MathlibExt.Probability.FiniteProbability

/-- An expression series with `N+1` times admits empirical column standardization when there
are at least two lag rows and every lag column has strictly positive sample variance (sum of
squared deviations divided by `N−1`). Constant predictors are excluded, not scaled by zero.

Sources: Shimamura et al., Methods, after Eq. (2), <https://doi.org/10.1186/1752-0509-3-41>.
This states the domain of the reported unit-standard-deviation normalization. -/
def AdmitsStandardization {ι : Type*} {N : ℕ} (y : Fin (N + 1) → ι → ℝ) : Prop :=
  1 < N ∧ ∀ k, 0 < sampleVarUnbiased (fun t : Fin N => y t.castSucc k)

/-- From `N+1` observations, center each lag column using the first `N` observations and divide
by its sample standard deviation (divisor `N−1`). The array is total: a zero-deviation column
is mapped to zero, but does not satisfy the domain of the empirical fit.

Sources: Shimamura et al., Methods, after Eq. (2), <https://doi.org/10.1186/1752-0509-3-41>. -/
def lagDesign {ι : Type*} {N : ℕ} (y : Fin (N + 1) → ι → ℝ) : Matrix (Fin N) ι ℝ :=
  fun t k => sampleZScore (fun s : Fin N => y s.castSucc k) t

/-- From `N+1` real observations, the response for gene `j` in lag row `t` is `y[t+1,j]`
minus its own sample mean over the last `N` observations, without standard-deviation scaling.
There are no response entries if `N=0`.

Sources: Shimamura et al., Methods, Eq. (2) and the centering convention following it,
<https://doi.org/10.1186/1752-0509-3-41>. -/
def centeredResponse {ι : Type*} {N : ℕ} (y : Fin (N + 1) → ι → ℝ) (j : ι) (t : Fin N) : ℝ :=
  y t.succ j - sampleMean (fun s : Fin N => y s.succ j)

/-- For a series on finitely many genes, nonnegative gene-specific fixed penalties, positive
`δ` and either correction choice, the empirical VAR fit requires at least two lag observations
and positive sample variance in every lag column. Each response column of the matrix path is
a recursive fit using the sample-standardized lag columns and the centered next-time response.

Sources: Shimamura et al., Methods, Eqs. (2), (10)–(11), <https://doi.org/10.1186/1752-0509-3-41>.
-/
def IsEmpiricalVARFit {ι : Type*} [Fintype ι] {N : ℕ} (y : Fin (N + 1) → ι → ℝ)
    (l₁ l₂ : ι → ℝ≥0) (δ : {d : ℝ // 0 < d}) (corrected : Bool) (B : ℕ → Matrix ι ι ℝ) : Prop :=
  AdmitsStandardization y ∧ ∀ j, IsRecursiveFit (lagDesign y) (centeredResponse y j)
    (l₁ j) (l₂ j) δ corrected (fun n i => B n i j)

/-- For admissible real observations on finitely many genes, nonnegative gene-specific `l₁`,
strictly positive `l₂` for every gene, a positive offset and either correction choice, exactly
one fixed-penalty matrix path fits the empirically standardized design and centered responses.

Sources: derived for Shimamura et al., Methods, Eqs. (2), (10)–(11),
<https://doi.org/10.1186/1752-0509-3-41>. -/
theorem existsUnique_empiricalVARFit {ι : Type*} [Fintype ι] {N : ℕ} (y : Fin (N + 1) → ι → ℝ)
    (hy : AdmitsStandardization y) (l₁ l₂ : ι → ℝ≥0) (h₂ : ∀ j, 0 < (l₂ j : ℝ))
    (δ : {d : ℝ // 0 < d}) (corrected : Bool) : ∃! B, IsEmpiricalVARFit y l₁ l₂ δ corrected B := by
  let μX (k : ι) := sampleMean (fun t : Fin N => y t.castSucc k)
  let μZ (j : ι) := sampleMean (fun t : Fin N => y t.succ j)
  let s (k : ι) : {s : ℝ // 0 < s} :=
    ⟨_, Real.sqrt_pos.mpr (hy.2 k)⟩
  obtain ⟨B, hB, hu⟩ := existsUnique_VARNetworkFit y μX μZ s l₁ l₂ h₂ δ corrected
  exact ⟨B, ⟨hy, hB⟩, fun C hC => hu C hC.2⟩

end

end Domains.Biology.RecursiveElasticNetVAR
