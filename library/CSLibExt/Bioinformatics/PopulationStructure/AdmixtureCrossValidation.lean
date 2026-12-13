/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.PopulationStructure.AdmixtureEM
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cross-validation in the admixture model

ADMIXTURE (Alexander and Lange 2011) chooses the number of ancestral populations of the admixture
model by $v$-fold cross-validation. The observed entries of the genotype matrix are split into $v$
folds. Each fold in turn is masked, the likelihood of the remaining entries is maximized over the
admixture parameters, and every masked genotype $g_{ij}$ is predicted by
$\hat\mu_{ij} = 2\sum_l \tilde q_{il} \tilde f_{lj}$ from the fitted parameters. The prediction
error is the mean binomial deviance $d(g_{ij}, \hat\mu_{ij})$ over all masked entries of all folds,
and the number of populations is chosen to minimize it over a grid.

## Main definitions

* `IsCrossValidatedChoice`: given folds, a finite grid of numbers of populations and fits that
  maximize the likelihood of the entries left when each fold is masked, a number on the grid whose
  prediction error is smallest. The admixture parameters (`closedParams`), the likelihood
  (`maskedLik`), the binomial deviance (`deviance`) and the prediction error (`predictionError`)
  are helpers that its docstring states in full.

## Main results

* `deviance_eq_zero_iff_and_eq_top_iff`: for $0 \le \mu \le 2$, $d(n, \mu) = 0$ exactly at
  $\mu = n$, $d(n, \mu) = \infty$ exactly when $\mu \in \{0, 2\}$ and $\mu \ne n$, and
  $d(n, \mu)$ is the source's formula for $0 < \mu < 2$.
* `log_maskedLik`: where every $p_{ij}$ lies in $(0, 1)$, the logarithm of the likelihood is the
  log-likelihood `maskedLogLik`.
* `maskedLogLik_univ`: with no entry masked, the log-likelihood is `admixtureLogLik`.
* `concaveOn_maskedLogLik`: the log-likelihood of any set of entries is concave in $Q$ for fixed $F$
  and in $F$ for fixed $Q$ (biconcave), on the interior parameters of `AdmixtureEM`.
* `exists_isCrossValidatedChoice`: for a nonempty finite grid of numbers $k \ge 1$, maximizing fits
  exist, and for any maximizing fits some number on the grid is a cross-validated choice.

## Implementation notes

* The parameters are the source's: $q_{il} \ge 0$, $\sum_l q_{il} = 1$ and $0 \le f_{lj} \le 1$.
  Every prediction $\hat\mu_{ij}$ then lies in $[0, 2]$. `AdmixtureEM`'s `Params`, with
  $q_{ik} > 0$ and $0 < f_{kj} < 1$, are the interior of this set; the log-likelihood statements
  are made there.
* The fits maximize the likelihood $\Lambda_S = \prod p_{ij}^{g_{ij}}(1 - p_{ij})^{2 - g_{ij}}$,
  which has no logarithm. The likelihood is positive at some parameters ($q_{i\cdot}$ a unit vector
  and $f = 1/2$), so its maximizers are those of the source's log-likelihood, read with
  $\ln 0 = -\infty$. The likelihood is continuous and the parameter set compact, which gives the
  maximizers of `exists_isCrossValidatedChoice`.
* The folds are any assignment of the entries to $v$ folds; their sizes are not constrained.
* A fold that holds every observed entry leaves an empty training set, whose likelihood is $1$ at
  every parameter, and every parameter maximizes it.
* For $k = 0$ and a nonempty set of individuals there are no admixture parameters, and no fit
  exists: the existence theorem takes $k \ge 1$ on the grid.
* Every number of the grid with the smallest prediction error is a cross-validated choice; a tie
  gives several.

## References

* D. H. Alexander and K. Lange, *Enhancements to the ADMIXTURE algorithm for individual ancestry
  estimation*, BMC Bioinformatics 12 (2011), 246, <https://doi.org/10.1186/1471-2105-12-246>,
  read as the Europe PMC full text (PMC3146885), with the equations from the publisher's page:
  "1 Background", Equation (1) and the biconcavity of the log-likelihood; "2 Implementation",
  "Cross-validation", the prediction $\hat\mu_{ij}$ and Equation (3).

## Cost model

None: the subject is the selection criterion, over the reals.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.PopulationStructure.AdmixtureEM

open Real
open scoped ENNReal

variable {I J K : Type*}

-- The admixture log-likelihood of the entries of `S` only; the genotypes of the other entries
-- are treated as missing.
@[nolint docBlame]
noncomputable def maskedLogLik [Fintype K] (g : I → J → Fin 3) (S : Finset (I × J))
    (Q : I → K → ℝ) (F : K → J → ℝ) : ℝ :=
  ∑ x ∈ S, (((g x.1 x.2).val : ℝ) * log (∑ k, Q x.1 k * F k x.2) +
    (2 - ((g x.1 x.2).val : ℝ)) * log (1 - ∑ k, Q x.1 k * F k x.2))

-- The admixture parameters with ancestry fractions `q ≥ 0` summing to `1` over the populations and
-- frequencies `0 ≤ f ≤ 1`.
@[nolint docBlame]
def closedParams (I J K : Type*) [Fintype K] : Set ((I → K → ℝ) × (K → J → ℝ)) :=
  {θ | (∀ i k, 0 ≤ θ.1 i k) ∧ (∀ i, ∑ k, θ.1 i k = 1) ∧ ∀ k j, 0 ≤ θ.2 k j ∧ θ.2 k j ≤ 1}

-- The admixture likelihood `∏ p ^ g * (1 - p) ^ (2 - g)` of the entries of `S` only.
@[nolint docBlame]
noncomputable def maskedLik [Fintype K] (g : I → J → Fin 3) (S : Finset (I × J))
    (Q : I → K → ℝ) (F : K → J → ℝ) : ℝ :=
  ∏ x ∈ S, (∑ k, Q x.1 k * F k x.2) ^ (g x.1 x.2).val *
    (1 - ∑ k, Q x.1 k * F k x.2) ^ (2 - (g x.1 x.2).val)

-- The binomial deviance of a genotype `n` predicted by `μ`, in `[0, ∞]`: infinite when `μ = 0`
-- and `n ≠ 0` or `μ = 2` and `n ≠ 2`, and otherwise the larger of `0` and
-- `n log (n / μ) + (2 - n) log ((2 - n) / (2 - μ))`, where a term with coefficient `0` is `0`.
@[nolint docBlame]
noncomputable def deviance (n : Fin 3) (μ : ℝ) : ℝ≥0∞ :=
  if (μ = 0 ∧ n ≠ 0) ∨ (μ = 2 ∧ n ≠ 2) then ⊤ else
    ENNReal.ofReal ((n.val : ℝ) * log ((n.val : ℝ) / μ) +
      (2 - (n.val : ℝ)) * log ((2 - (n.val : ℝ)) / (2 - μ)))

-- The mean deviance over the observed entries `O`, each predicted by the fit of its own fold.
@[nolint docBlame]
noncomputable def predictionError [Fintype K] {v : ℕ} (g : I → J → Fin 3) (O : Finset (I × J))
    (fold : I × J → Fin v) (fit : Fin v → (I → K → ℝ) × (K → J → ℝ)) : ℝ≥0∞ :=
  (∑ x ∈ O, deviance (g x.1 x.2) (2 * ∑ k, (fit (fold x)).1 x.1 k * (fit (fold x)).2 k x.2)) /
    O.card

/-- **Cross-validated number of ancestral populations in the admixture model.** Let $g$ be a
genotype matrix whose entry $g_{ij} \in \{0, 1, 2\}$ counts the reference alleles of individual
$i \in I$ at SNP $j \in J$, and let $O \subseteq I \times J$ be a finite set of observed entries
(the other genotypes are missing). Admixture parameters with $k$ ancestral populations are pairs
$(Q, F)$ of ancestry fractions $q_{il} \ge 0$ with $\sum_{l=1}^{k} q_{il} = 1$ and reference-allele
frequencies $0 \le f_{lj} \le 1$. With $p_{ij} = \sum_l q_{il} f_{lj}$, the likelihood of a finite
set $S$ of entries is

$$\Lambda_S(Q, F) = \prod_{(i, j) \in S} p_{ij}^{\,g_{ij}}\,(1 - p_{ij})^{2 - g_{ij}},$$

with $0^0 = 1$, and $\Lambda_S = 1$ for $S$ empty. Let $\phi$ assign every entry to one of $v$
folds, let $G$ be a finite set of numbers of populations, and for each $k \in G$ and each fold $m$
let $(\tilde Q^{k, m}, \tilde F^{k, m})$ be a pair of real matrices with $k$ populations. The
binomial deviance of a genotype $n \in \{0, 1, 2\}$ predicted by $\mu$ is $d(n, \mu) = \infty$ when
$\mu = 0$ and $n \ne 0$, or $\mu = 2$ and $n \ne 2$, and otherwise

$$d(n, \mu) = \max\Bigl\{0,\ n \ln \frac{n}{\mu} + (2 - n) \ln \frac{2 - n}{2 - \mu}\Bigr\},$$

where a term with coefficient $0$ is $0$. The prediction error of $k \in G$ is

$$\mathrm{PE}(k) = \frac{1}{|O|} \sum_{(i, j) \in O} d\bigl(g_{ij}, \hat\mu^k_{ij}\bigr)
  \in [0, \infty], \qquad
  \hat\mu^k_{ij} = 2 \sum_l \tilde q^{k, \phi(i, j)}_{il} \tilde f^{k, \phi(i, j)}_{lj},$$

the mean of the deviance over all masked entries of all folds, with $\mathrm{PE}(k) = 0$ when $O$ is
empty. A number $k_0 \in G$ is a cross-validated choice when

* for every $k \in G$ and every fold $m$, $(\tilde Q^{k, m}, \tilde F^{k, m})$ is an admixture
  parameter with $k$ populations that maximizes $\Lambda_{O_m}$ over all of them, where
  $O_m = \{x \in O : \phi(x) \ne m\}$ are the entries left when fold $m$ is masked; and
* $\mathrm{PE}(k_0) \le \mathrm{PE}(k)$ for every $k \in G$.

Each observed entry is masked in exactly its own fold and predicted by that fold's fit, and a fold
with no entries contributes nothing to the prediction error.

Source: D. H. Alexander and K. Lange, "Enhancements to the ADMIXTURE algorithm for individual
ancestry estimation", BMC Bioinformatics 12 (2011), 246, https://doi.org/10.1186/1471-2105-12-246,
"1 Background", Equation (1), and "2 Implementation", "Cross-validation", the prediction
$\hat\mu_{ij}$ and Equation (3), which are stated there for ancestry fractions $q_{ik} \ge 0$,
allele frequencies $f_{kj} \in [0, 1]$, folds of roughly equal size and the maximization of the
log-likelihood (1); here the folds are any assignment of the entries, and the fits maximize the
likelihood $\Lambda$, whose logarithm is (1).
-/
def IsCrossValidatedChoice {v : ℕ} (g : I → J → Fin 3) (O : Finset (I × J))
    (fold : I × J → Fin v) (grid : Finset ℕ)
    (fit : (k : grid) → Fin v → (I → Fin k → ℝ) × (Fin k → J → ℝ)) (k₀ : grid) : Prop :=
  (∀ (k : grid) (m : Fin v), fit k m ∈ closedParams I J (Fin k) ∧
      ∀ θ ∈ closedParams I J (Fin k),
        maskedLik g (O.filter fun x => fold x ≠ m) θ.1 θ.2 ≤
          maskedLik g (O.filter fun x => fold x ≠ m) (fit k m).1 (fit k m).2) ∧
    ∀ k : grid, predictionError g O fold (fit k₀) ≤ predictionError g O fold (fit k)

-- The real expression of the deviance.
private noncomputable def devianceFormula (n : Fin 3) (μ : ℝ) : ℝ :=
  (n.val : ℝ) * log ((n.val : ℝ) / μ) + (2 - (n.val : ℝ)) * log ((2 - (n.val : ℝ)) / (2 - μ))

private theorem deviance_eq_ite (n : Fin 3) (μ : ℝ) :
    deviance n μ = if (μ = 0 ∧ n ≠ 0) ∨ (μ = 2 ∧ n ≠ 2) then ⊤ else
      ENNReal.ofReal (devianceFormula n μ) := rfl

/-- The deviance formula is nonnegative on `(0, 2)` and vanishes only at the genotype. -/
private theorem devianceFormula_nonneg_and_eq_zero_iff (n : Fin 3) {μ : ℝ} (h0 : 0 < μ)
    (h2 : μ < 2) : 0 ≤ devianceFormula n μ ∧ (devianceFormula n μ = 0 ↔ μ = n.val) := by
  fin_cases n
  · change 0 ≤ devianceFormula 0 μ ∧ (devianceFormula 0 μ = 0 ↔ μ = ((0 : Fin 3).val : ℝ))
    have hd : devianceFormula 0 μ = 2 * log (2 / (2 - μ)) := by simp [devianceFormula]
    have hpos : 0 < log (2 / (2 - μ)) :=
      log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
    rw [hd, Fin.val_zero, Nat.cast_zero]
    exact ⟨by positivity, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · change 0 ≤ devianceFormula 1 μ ∧ (devianceFormula 1 μ = 0 ↔ μ = ((1 : Fin 3).val : ℝ))
    have hd : devianceFormula 1 μ = -log (μ * (2 - μ)) := by
      simp only [devianceFormula, Fin.val_one, Nat.cast_one, one_mul]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, one_div, one_div, log_inv, log_inv,
        log_mul h0.ne' (by linarith)]
      ring
    have hprod : 0 < μ * (2 - μ) := mul_pos h0 (by linarith)
    have hle : μ * (2 - μ) ≤ 1 := by nlinarith [sq_nonneg (μ - 1)]
    rw [hd, Fin.val_one, Nat.cast_one, neg_eq_zero]
    refine ⟨neg_nonneg.2 (log_nonpos hprod.le hle), ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h1 : μ * (2 - μ) = 1 := by
        rcases log_eq_zero.1 h with h' | h' | h'
        · linarith
        · exact h'
        · linarith
      nlinarith [sq_nonneg (μ - 1)]
    · subst h
      norm_num
  · change 0 ≤ devianceFormula 2 μ ∧ (devianceFormula 2 μ = 0 ↔ μ = ((2 : Fin 3).val : ℝ))
    have hd : devianceFormula 2 μ = 2 * log (2 / μ) := by simp [devianceFormula]
    have hpos : 0 < log (2 / μ) := log_pos (by rw [lt_div_iff₀ h0]; linarith)
    rw [hd, Fin.val_two, Nat.cast_ofNat]
    exact ⟨by positivity, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Zeros and infinite values of the binomial deviance of a genotype.** For a genotype
$n \in \{0, 1, 2\}$ and a prediction $\mu$ with $0 \le \mu \le 2$, let the binomial deviance be
$d(n, \mu) = \infty$ when $\mu = 0$ and $n \ne 0$, or $\mu = 2$ and $n \ne 2$, and otherwise

$$d(n, \mu) = \max\Bigl\{0,\ n \ln \frac{n}{\mu} + (2 - n) \ln \frac{2 - n}{2 - \mu}\Bigr\},$$

where a term with coefficient $0$ is $0$. Then:

* $d(n, \mu) = 0$ if and only if $\mu = n$;
* $d(n, \mu) = \infty$ if and only if $\mu = 0$ and $n \ne 0$, or $\mu = 2$ and $n \ne 2$;
* for $0 < \mu < 2$, $d(n, \mu) = n \ln(n/\mu) + (2 - n) \ln((2 - n)/(2 - \mu))$.

Source: D. H. Alexander and K. Lange, "Enhancements to the ADMIXTURE algorithm for individual
ancestry estimation", BMC Bioinformatics 12 (2011), 246, https://doi.org/10.1186/1471-2105-12-246,
"2 Implementation", "Cross-validation", Equation (3), which is stated there for the genotypes and
predictions of cross-validation, as the square of the binomial deviance residual; the zeros, the
infinite values and the proofs are derived here. -/
theorem deviance_eq_zero_iff_and_eq_top_iff (n : Fin 3) {μ : ℝ} (h0 : 0 ≤ μ) (h2 : μ ≤ 2) :
    (deviance n μ = 0 ↔ μ = n.val) ∧
      (deviance n μ = ⊤ ↔ (μ = 0 ∧ n ≠ 0) ∨ (μ = 2 ∧ n ≠ 2)) ∧
      (0 < μ → μ < 2 → (deviance n μ).toReal = (n.val : ℝ) * log ((n.val : ℝ) / μ) +
        (2 - (n.val : ℝ)) * log ((2 - (n.val : ℝ)) / (2 - μ))) := by
  rw [deviance_eq_ite]
  rcases h0.eq_or_lt with rfl | h0'
  · refine ⟨?_, ?_, fun h => absurd h (lt_irrefl 0)⟩ <;>
      fin_cases n <;> simp [devianceFormula]
  rcases h2.lt_or_eq with h2' | rfl
  · have hc : ¬((μ = 0 ∧ n ≠ 0) ∨ (μ = 2 ∧ n ≠ 2)) := by
      rintro (⟨h, -⟩ | ⟨h, -⟩) <;> linarith
    obtain ⟨hnn, hz⟩ := devianceFormula_nonneg_and_eq_zero_iff n h0' h2'
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    refine ⟨?_, ⟨fun h => absurd h ENNReal.ofReal_ne_top, fun h => absurd h hc⟩,
      fun _ _ => ENNReal.toReal_ofReal hnn⟩
    rw [ENNReal.ofReal_eq_zero, ← hz]
    exact ⟨fun h => le_antisymm h hnn, fun h => h.le⟩
  · refine ⟨?_, ?_, fun _ h => absurd h (lt_irrefl 2)⟩ <;>
      fin_cases n <;> norm_num [devianceFormula]

/-- **The logarithm of the admixture likelihood of a set of entries is its log-likelihood.** For a
finite set $K$ of ancestral populations, a genotype matrix $g$ with entries $g_{ij} \in \{0, 1, 2\}$
for individuals $i \in I$ and SNPs $j \in J$, a finite set $S$ of entries and real matrices
$Q = (q_{ik})$ and $F = (f_{kj})$ such that $p_{ij} = \sum_k q_{ik} f_{kj}$ satisfies
$0 < p_{ij} < 1$ for every $(i, j) \in S$,

$$\ln \prod_{(i, j) \in S} p_{ij}^{\,g_{ij}}\,(1 - p_{ij})^{2 - g_{ij}}
  = \sum_{(i, j) \in S} \bigl[g_{ij} \ln p_{ij} + (2 - g_{ij}) \ln(1 - p_{ij})\bigr].$$

Source: D. H. Alexander and K. Lange, "Enhancements to the ADMIXTURE algorithm for individual
ancestry estimation", BMC Bioinformatics 12 (2011), 246, https://doi.org/10.1186/1471-2105-12-246,
"1 Background", Equation (1), the log-likelihood of the binomial model, which is stated there for
ancestry fractions $q_{ik} \ge 0$ and allele frequencies $f_{kj} \in [0, 1]$; here
$0 < p_{ij} < 1$, and the identity and its proof are derived here. -/
theorem log_maskedLik [Fintype K] (g : I → J → Fin 3) (S : Finset (I × J)) (Q : I → K → ℝ)
    (F : K → J → ℝ)
    (hp : ∀ x ∈ S, 0 < ∑ k, Q x.1 k * F k x.2 ∧ ∑ k, Q x.1 k * F k x.2 < 1) :
    Real.log (maskedLik g S Q F) = maskedLogLik g S Q F := by
  unfold maskedLik maskedLogLik
  rw [Real.log_prod fun x hx => ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h0, h1⟩ := hp x hx
    have h1' : (1 : ℝ) - ∑ k, Q x.1 k * F k x.2 ≠ 0 := sub_ne_zero.2 (ne_of_gt h1)
    rw [Real.log_mul (pow_ne_zero _ h0.ne') (pow_ne_zero _ h1'), Real.log_pow, Real.log_pow]
    have hg : (g x.1 x.2).val ≤ 2 := Nat.lt_succ_iff.1 (g x.1 x.2).isLt
    rw [Nat.cast_sub hg]
    push_cast
    ring
  · obtain ⟨h0, h1⟩ := hp x hx
    exact mul_ne_zero (pow_ne_zero _ h0.ne') (pow_ne_zero _ (sub_ne_zero.2 (ne_of_gt h1)))

/-- **With no entry masked, the masked admixture log-likelihood is the admixture
log-likelihood.** For finite sets $I$ of individuals, $J$ of SNPs and $K$ of ancestral
populations, a genotype matrix $g$ with entries $g_{ij} \in \{0, 1, 2\}$ and admixture parameters
$q_{ik} > 0$ with $\sum_k q_{ik} = 1$ and $0 < f_{kj} < 1$, the log-likelihood of the set
$S = I \times J$ of all entries,

$$\mathcal L_S(Q, F) = \sum_{(i, j) \in S} \Bigl[g_{ij} \ln \Bigl(\sum_k q_{ik} f_{kj}\Bigr)
  + (2 - g_{ij}) \ln \Bigl(1 - \sum_k q_{ik} f_{kj}\Bigr)\Bigr],$$

is the admixture log-likelihood
$\ell_g(Q, F) = \sum_{i \in I} \sum_{j \in J} \bigl(g_{ij} \ln \phi_{ij} + (2 - g_{ij})
\ln(1 - \phi_{ij})\bigr)$ with $\phi_{ij} = \sum_k q_{ik} f_{kj}$.

Source: D. H. Alexander and K. Lange, "Enhancements to the ADMIXTURE algorithm for individual
ancestry estimation", BMC Bioinformatics 12 (2011), 246, https://doi.org/10.1186/1471-2105-12-246,
"1 Background", Equation (1), and "2 Implementation", "Cross-validation", where the entries with
missing values are left out of the log-likelihood, which are stated there for ancestry fractions
$q_{ik} \ge 0$ and allele frequencies $f_{kj} \in [0, 1]$; here $q_{ik} > 0$ and $0 < f_{kj} < 1$,
and the identity and its proof are derived here. -/
theorem maskedLogLik_univ [Fintype I] [Fintype J] [Fintype K] (g : I → J → Fin 3)
    (θ : Params I J K) : maskedLogLik g Finset.univ θ.Q θ.F = admixtureLogLik g θ := by
  simp only [maskedLogLik, admixtureLogLik, qf]
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- A finite sum of nonnegative multiples of logarithms of affine functions that are positive on
a convex set is concave on it. -/
private theorem concaveOn_sum_log {E ι : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (S : Finset ι) (c d : ι → ℝ) (hc : ∀ x, 0 ≤ c x) (hd : ∀ x, 0 ≤ d x)
    (A B : ι → E → ℝ)
    (hA : ∀ x p q (a b : ℝ), a + b = 1 → A x (a • p + b • q) = a * A x p + b * A x q)
    (hB : ∀ x p q (a b : ℝ), a + b = 1 → B x (a • p + b • q) = a * B x p + b * B x q)
    (hApos : ∀ x ∈ S, ∀ p ∈ s, 0 < A x p) (hBpos : ∀ x ∈ S, ∀ p ∈ s, 0 < B x p) :
    ConcaveOn ℝ s (fun p => ∑ x ∈ S, (c x * log (A x p) + d x * log (B x p))) := by
  refine ⟨hs, fun p hp q hq a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  have hl := strictConcaveOn_log_Ioi.concaveOn
  have h1 := hl.2 (Set.mem_Ioi.2 (hApos x hx p hp)) (Set.mem_Ioi.2 (hApos x hx q hq)) ha hb hab
  have h2 := hl.2 (Set.mem_Ioi.2 (hBpos x hx p hp)) (Set.mem_Ioi.2 (hBpos x hx q hq)) ha hb hab
  simp only [smul_eq_mul] at h1 h2
  rw [hA x p q a b hab, hB x p q a b hab]
  calc a * (c x * log (A x p) + d x * log (B x p)) + b * (c x * log (A x q) + d x * log (B x q))
      = c x * (a * log (A x p) + b * log (A x q)) + d x * (a * log (B x p) + b * log (B x q)) := by
        ring
    _ ≤ c x * log (a * A x p + b * A x q) + d x * log (a * B x p + b * B x q) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (hc x)) (mul_le_mul_of_nonneg_left h2 (hd x))

/-- $a x + b y > 0$ for $x, y > 0$, $a, b \ge 0$ and $a + b = 1$. -/
private theorem combo_pos {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 0 < a * x + b * y := by
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]
  · subst ha'
    have : b = 1 := by linarith
    subst this
    linarith

/-- **Biconcavity of the admixture log-likelihood of a set of entries.** For a finite set $K$ of
ancestral populations, a genotype matrix $g$ with entries $g_{ij} \in \{0, 1, 2\}$ for individuals
$i \in I$ and SNPs $j \in J$, and a finite set $S$ of entries, let

$$\mathcal L_S(Q, F) = \sum_{(i, j) \in S} \Bigl[g_{ij} \ln \Bigl(\sum_k q_{ik} f_{kj}\Bigr)
  + (2 - g_{ij}) \ln \Bigl(1 - \sum_k q_{ik} f_{kj}\Bigr)\Bigr]$$

for real matrices $Q = (q_{ik})$ and $F = (f_{kj})$. Then:

* for every $F$ with $0 < f_{kj} < 1$, the map $Q \mapsto \mathcal L_S(Q, F)$ is concave on the
  convex set of matrices with $q_{ik} > 0$ and $\sum_k q_{ik} = 1$ for every $i$;
* for every such $Q$, the map $F \mapsto \mathcal L_S(Q, F)$ is concave on the convex set of
  matrices with $0 < f_{kj} < 1$.

Source: D. H. Alexander and K. Lange, "Enhancements to the ADMIXTURE algorithm for individual
ancestry estimation", BMC Bioinformatics 12 (2011), 246, https://doi.org/10.1186/1471-2105-12-246,
"1 Background", the biconcavity of the log-likelihood (1), which is stated there for ancestry
fractions $q_{ik} \ge 0$ and allele frequencies $f_{kj} \in [0, 1]$; here $q_{ik} > 0$ and
$0 < f_{kj} < 1$, any set of entries may be left out, and the proof is derived here. -/
theorem concaveOn_maskedLogLik [Fintype K] (g : I → J → Fin 3) (S : Finset (I × J)) :
    (∀ F : K → J → ℝ, (∀ k j, 0 < F k j ∧ F k j < 1) →
      ConcaveOn ℝ {Q : I → K → ℝ | (∀ i k, 0 < Q i k) ∧ ∀ i, ∑ k, Q i k = 1}
        (fun Q => maskedLogLik g S Q F)) ∧
    (∀ Q : I → K → ℝ, (∀ i k, 0 < Q i k) → (∀ i, ∑ k, Q i k = 1) →
      ConcaveOn ℝ {F : K → J → ℝ | ∀ k j, 0 < F k j ∧ F k j < 1}
        (fun F => maskedLogLik g S Q F)) := by
  have hc : ∀ x : I × J, (0 : ℝ) ≤ (g x.1 x.2).val := fun x => Nat.cast_nonneg _
  have hd : ∀ x : I × J, (0 : ℝ) ≤ 2 - (g x.1 x.2).val := fun x => by
    have := (g x.1 x.2).isLt
    have : ((g x.1 x.2).val : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 this
    linarith
  -- positivity of `∑ k, Q i k * F k j` and of `1 - ∑ k, Q i k * F k j`
  have hpos : ∀ (Q : I → K → ℝ) (F : K → J → ℝ) (i : I) (j : J), (∀ k, 0 < Q i k) →
      ∑ k, Q i k = 1 → (∀ k, 0 < F k j ∧ F k j < 1) →
      0 < ∑ k, Q i k * F k j ∧ 0 < 1 - ∑ k, Q i k * F k j := by
    intro Q F i j hQ hQs hF
    have hne : (Finset.univ : Finset K).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hQs
      exact zero_ne_one hQs
    refine ⟨Finset.sum_pos (fun k _ => mul_pos (hQ k) (hF k).1) hne, ?_⟩
    have : 1 - ∑ k, Q i k * F k j = ∑ k, Q i k * (1 - F k j) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hQs]
    rw [this]
    exact Finset.sum_pos (fun k _ => mul_pos (hQ k) (by linarith [(hF k).2])) hne
  refine ⟨fun F hF => ?_, fun Q hQ hQs => ?_⟩
  · have hs : Convex ℝ {Q : I → K → ℝ | (∀ i k, 0 < Q i k) ∧ ∀ i, ∑ k, Q i k = 1} := by
      intro Q hQ Q' hQ' a b ha hb hab
      refine ⟨fun i k => ?_, fun i => ?_⟩
      · simpa using combo_pos (hQ.1 i k) (hQ'.1 i k) ha hb hab
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hQ.2 i, hQ'.2 i, mul_one, hab]
    exact concaveOn_sum_log hs S _ _ hc hd
      (fun x Q => ∑ k, Q x.1 k * F k x.2) (fun x Q => 1 - ∑ k, Q x.1 k * F k x.2)
      (fun x Q Q' a b _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          mul_assoc, ← Finset.mul_sum])
      (fun x Q Q' a b hab => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          mul_assoc, ← Finset.mul_sum]
        linear_combination -hab)
      (fun x _ Q hQ => (hpos Q F x.1 x.2 (hQ.1 x.1) (hQ.2 x.1) (fun k => hF k x.2)).1)
      (fun x _ Q hQ => (hpos Q F x.1 x.2 (hQ.1 x.1) (hQ.2 x.1) (fun k => hF k x.2)).2)
  · have hs : Convex ℝ {F : K → J → ℝ | ∀ k j, 0 < F k j ∧ F k j < 1} := by
      intro F hF F' hF' a b ha hb hab k j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨combo_pos (hF k j).1 (hF' k j).1 ha hb hab, ?_⟩
      have := combo_pos (by linarith [(hF k j).2] : 0 < 1 - F k j)
        (by linarith [(hF' k j).2] : 0 < 1 - F' k j) ha hb hab
      nlinarith
    exact concaveOn_sum_log hs S _ _ hc hd
      (fun x F => ∑ k, Q x.1 k * F k x.2) (fun x F => 1 - ∑ k, Q x.1 k * F k x.2)
      (fun x F F' a b _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum])
      (fun x F F' a b hab => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum]
        linear_combination -hab)
      (fun x _ F hF => (hpos Q F x.1 x.2 (hQ x.1) (hQs x.1) (fun k => hF k x.2)).1)
      (fun x _ F hF => (hpos Q F x.1 x.2 (hQ x.1) (hQs x.1) (fun k => hF k x.2)).2)

private theorem isCompact_closedParams [Fintype K] : IsCompact (closedParams I J K) := by
  have hbox : IsCompact ((Set.univ.pi fun _ : I => Set.univ.pi fun _ : K => Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : K => Set.univ.pi fun _ : J => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset ?_ ?_
  · unfold closedParams
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_iInter fun k => isClosed_le continuous_const ?_).inter
      ((isClosed_iInter fun i => isClosed_eq ?_ continuous_const).inter
        (isClosed_iInter fun k => isClosed_iInter fun j =>
          (isClosed_le continuous_const ?_).inter (isClosed_le ?_ continuous_const))) <;>
      fun_prop
  · rintro ⟨Q, F⟩ ⟨hQ0, hQ1, hF⟩
    refine ⟨fun i _ k _ => ⟨hQ0 i k, ?_⟩, fun k _ j _ => hF k j⟩
    calc Q i k ≤ ∑ l, Q i l := Finset.single_le_sum (fun l _ => hQ0 i l) (Finset.mem_univ k)
      _ = 1 := hQ1 i

private theorem closedParams_nonempty [Fintype K] [Nonempty K] :
    (closedParams I J K).Nonempty := by
  classical
  obtain ⟨l₀⟩ := ‹Nonempty K›
  refine ⟨(fun _ l => if l = l₀ then 1 else 0, fun _ _ => 0), fun i l => ?_, fun i => ?_,
    fun k j => ⟨le_rfl, zero_le_one⟩⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp

private theorem continuous_maskedLik [Fintype K] (g : I → J → Fin 3) (S : Finset (I × J)) :
    Continuous fun θ : (I → K → ℝ) × (K → J → ℝ) => maskedLik g S θ.1 θ.2 := by
  unfold maskedLik
  fun_prop

/-- **A nonempty finite grid has a cross-validated number of ancestral populations.** Let $g$ be a
genotype matrix whose entry $g_{ij} \in \{0, 1, 2\}$ counts the reference alleles of individual
$i \in I$ at SNP $j \in J$, let $O$ be a finite set of observed entries, let $\phi$ assign every
entry to one of $v$ folds, and let $G$ be a nonempty finite set of numbers $k \ge 1$ of
populations. Admixture parameters with $k$ populations are pairs $(Q, F)$ with $q_{il} \ge 0$,
$\sum_{l=1}^{k} q_{il} = 1$ and $0 \le f_{lj} \le 1$, and the likelihood of a finite set $S$ of
entries is $\Lambda_S(Q, F) = \prod_{(i, j) \in S} p_{ij}^{\,g_{ij}}(1 - p_{ij})^{2 - g_{ij}}$, with
$p_{ij} = \sum_l q_{il} f_{lj}$ and $0^0 = 1$. Let $O_m = \{x \in O : \phi(x) \ne m\}$. Then:

* for every $k \in G$ and every fold $m$ there are admixture parameters with $k$ populations that
  maximize $\Lambda_{O_m}$ over all admixture parameters with $k$ populations;
* for any such maximizers $(\tilde Q^{k, m}, \tilde F^{k, m})$, some $k_0 \in G$ is a
  cross-validated choice: it minimizes over $G$ the prediction error
  $\mathrm{PE}(k) = |O|^{-1} \sum_{(i, j) \in O} d(g_{ij}, \hat\mu^k_{ij})$, with
  $\hat\mu^k_{ij} = 2 \sum_l \tilde q^{k, \phi(i, j)}_{il} \tilde f^{k, \phi(i, j)}_{lj}$ and the
  binomial deviance $d$ of `IsCrossValidatedChoice`, valued in $[0, \infty]$, and
  $\mathrm{PE}(k) = 0$ when $O$ is empty.

Source: D. H. Alexander and K. Lange, "Enhancements to the ADMIXTURE algorithm for individual
ancestry estimation", BMC Bioinformatics 12 (2011), 246, https://doi.org/10.1186/1471-2105-12-246,
"2 Implementation", "Cross-validation", the maximization of the log-likelihood with each fold
masked and the choice of the number of populations by minimizing the estimated prediction error on
a grid, which are stated there for ancestry fractions $q_{ik} \ge 0$, allele frequencies
$f_{kj} \in [0, 1]$ and folds of roughly equal size; here the folds are any assignment of the
entries, the fits maximize the likelihood $\Lambda$, and the existence of the maximizers and of a
minimizer and their proofs are derived here. -/
theorem exists_isCrossValidatedChoice {v : ℕ} (g : I → J → Fin 3) (O : Finset (I × J))
    (fold : I × J → Fin v) (grid : Finset ℕ) (hgrid : grid.Nonempty)
    (hpos : ∀ k ∈ grid, 1 ≤ k) :
    (∃ fit : (k : grid) → Fin v → (I → Fin k → ℝ) × (Fin k → J → ℝ),
        ∀ (k : grid) (m : Fin v), fit k m ∈ closedParams I J (Fin k) ∧
          ∀ θ ∈ closedParams I J (Fin k),
            maskedLik g (O.filter fun x => fold x ≠ m) θ.1 θ.2 ≤
              maskedLik g (O.filter fun x => fold x ≠ m) (fit k m).1 (fit k m).2) ∧
      ∀ fit : (k : grid) → Fin v → (I → Fin k → ℝ) × (Fin k → J → ℝ),
        (∀ (k : grid) (m : Fin v), fit k m ∈ closedParams I J (Fin k) ∧
          ∀ θ ∈ closedParams I J (Fin k),
            maskedLik g (O.filter fun x => fold x ≠ m) θ.1 θ.2 ≤
              maskedLik g (O.filter fun x => fold x ≠ m) (fit k m).1 (fit k m).2) →
        ∃ k₀, IsCrossValidatedChoice g O fold grid fit k₀ := by
  refine ⟨?_, fun fit hfit => ?_⟩
  · have h : ∀ (k : grid) (m : Fin v), ∃ θ ∈ closedParams I J (Fin k),
        IsMaxOn (fun θ : (I → Fin k → ℝ) × (Fin k → J → ℝ) =>
          maskedLik g (O.filter fun x => fold x ≠ m) θ.1 θ.2) (closedParams I J (Fin k)) θ := by
      intro k m
      have : Nonempty (Fin k) := ⟨⟨0, hpos k k.2⟩⟩
      exact isCompact_closedParams.exists_isMaxOn closedParams_nonempty
        (continuous_maskedLik _ _).continuousOn
    choose fit hfit hmax using h
    exact ⟨fit, fun k m => ⟨hfit k m, fun θ hθ => isMaxOn_iff.1 (hmax k m) θ hθ⟩⟩
  · have : Nonempty grid := hgrid.to_subtype
    obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k : grid => predictionError g O fold (fit k)
    exact ⟨k₀, hfit, hk₀⟩

end Cslib.Bioinformatics.PopulationStructure.AdmixtureEM
