/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic.FinCases

/-!
# Case-only admixture association

At one candidate locus, case `i` has genome-wide ancestry fraction `θ i` and `N i` chromosomes
of that ancestry. Under the null, `N i` is binomial with two trials and probability `θ i`.
The alternative multiplies the null mass of `k` chromosomes by `Ω ^ k` and renormalizes it.
For `n` cases whose local counts are conditionally independent given the fractions and common odds
ratio, `admStat` compares the resulting product likelihood with its value at `Ω = 1`. No controls
enter.

The supremum over positive odds ratios need not be attained: for one case with interior ancestry
and two observed chromosomes it is approached as `Ω` tends to infinity. An endpoint ancestry
fraction permits only its deterministic count. Outside this support *every* likelihood is zero;
the real-valued statistic then returns zero by convention, not as a likelihood-ratio test.
The paper's one-degree-of-freedom chi-square calibration under the null is asymptotic, not a
finite-sample identity. It and the separately variance-corrected score are not asserted here.

## References

* B. Pasaniuc, N. Zaitlen, G. Lettre et al., *Enhanced statistical tests for GWAS in admixed
  populations*, PLoS Genetics 7 (2011), e1001371, Methods, “ADM: admixture association using
  cases only”, pp. 10–11. <https://doi.org/10.1371/journal.pgen.1001371>.
-/

@[expose] public section

open ProbabilityTheory Set
open scoped unitInterval

namespace Domains.Biology.StatisticalGenetics.AdmixtureAssociation

/-- At genome-wide ancestry fraction `θ ∈ [0,1]`, the case probability of `k ∈ {0,1,2}` local
chromosomes is its `Binomial(2, θ)` mass times `Ω^k / (1 - θ + θ Ω)^2` for odds ratio `Ω > 0`.
For other real `Ω` this is only the algebraic expression, with division by zero equal to zero.

Sources: Pasaniuc et al. (2011), Methods, “ADM: admixture association using cases only”. -/
noncomputable def admProb (θ : I) (Ω : ℝ) (k : Fin 3) : ℝ :=
  (binomial 2 θ).real {(k : ℕ)} * Ω ^ (k : ℕ) / (1 - (θ : ℝ) + θ * Ω) ^ 2

private lemma tiltDen_pos (θ : I) {Ω : ℝ} (hΩ : 0 < Ω) : 0 < 1 - (θ : ℝ) + θ * Ω := by
  rcases lt_or_eq_of_le θ.2.2 with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg θ.2.1 hΩ.le)
  · simpa [h] using hΩ

/-- Unit odds recover the `Binomial(2, θ)` null mass for every `θ ∈ [0,1]` and local chromosome
count `k ∈ {0, 1, 2}`.

Sources: Pasaniuc et al. (2011), Methods, ADM; derived here by setting `Ω = 1`. -/
@[simp] theorem admProb_one (θ : I) (k : Fin 3) :
    admProb θ 1 k = (binomial 2 θ).real {(k : ℕ)} := by
  simp [admProb]

/-- For every `θ ∈ [0,1]` and `Ω > 0`, the three case probabilities sum to one.

Sources: Pasaniuc et al. (2011), Methods, ADM; normalization derived here. -/
theorem sum_admProb (θ : I) {Ω : ℝ} (hΩ : 0 < Ω) : ∑ k, admProb θ Ω k = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [admProb, binomial_real_singleton, Nat.choose]
  field_simp [(tiltDen_pos θ hΩ).ne']
  ring

/-- For each genome-wide fraction `θ ∈ [0,1]`, positive odds ratio `Ω`, and local count
`k ∈ {0,1,2}`, the case probability belongs to `[0,1]`.

Sources: Pasaniuc et al. (2011), Methods, ADM; bounds derived here. -/
theorem admProb_mem_Icc (θ : I) {Ω : ℝ} (hΩ : 0 < Ω) (k : Fin 3) :
    admProb θ Ω k ∈ Icc (0 : ℝ) 1 := by
  have hn (j : Fin 3) : 0 ≤ admProb θ Ω j := by unfold admProb; positivity
  refine ⟨hn k, ?_⟩
  rw [← sum_admProb θ hΩ]
  exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ k)

/-- The likelihood at one locus for `n` cases whose local counts are conditionally independent
given the fractions and common odds ratio, with genome-wide ancestry fractions `θ i ∈ [0,1]` and
local counts `N i ∈ {0,1,2}`, is the product of the case probabilities at common odds `Ω > 0`.
The empty product is one; outside positive odds the factors are only algebraic expressions.

Sources: Pasaniuc et al. (2011), Methods, “ADM: admixture association using cases only”. -/
noncomputable def admLikelihood {n : ℕ} (θ : Fin n → I) (N : Fin n → Fin 3) (Ω : ℝ) : ℝ :=
  ∏ i, admProb (θ i) Ω (N i)

/-- For any `n` cases with genome-wide fractions `θ i ∈ [0,1]` and local counts `N i ∈ {0,1,2}`,
the likelihood at `Ω` equals its null value times `Ω^(∑ i, N i) / ∏ i, (1 - θ i + θ i Ω)^2`.
The model uses `Ω > 0`; the algebraic factorization also holds with totalized real division.

Sources: Pasaniuc et al. (2011), Methods, ADM; single-locus factorization derived here. -/
theorem admLikelihood_factorization {n : ℕ} (θ : Fin n → I) (N : Fin n → Fin 3) (Ω : ℝ) :
    admLikelihood θ N Ω = admLikelihood θ N 1 * Ω ^ (∑ i, (N i : ℕ)) /
      ∏ i, (1 - (θ i : ℝ) + θ i * Ω) ^ 2 := by
  simp [admLikelihood, admProb, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- For `n` cases with fractions `θ i ∈ [0,1]`, counts `N i ∈ {0,1,2}`, and odds `Ω > 0`,
the likelihood lies in `[0,1]`, also for the empty sample.

Sources: Pasaniuc et al. (2011), Methods, ADM; product bounds derived here. -/
theorem admLikelihood_mem_Icc {n : ℕ} (θ : Fin n → I) (N : Fin n → Fin 3) {Ω : ℝ}
    (hΩ : 0 < Ω) : admLikelihood θ N Ω ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (admProb_mem_Icc (θ i) hΩ (N i)).1),
    Finset.prod_le_one₀ (fun i _ => (admProb_mem_Icc (θ i) hΩ (N i)).1)
      (fun i _ => (admProb_mem_Icc (θ i) hΩ (N i)).2)⟩

private lemma nullProb_pos_iff (θ : I) (k : Fin 3) :
    0 < admProb θ 1 k ↔ ((θ : ℝ) = 0 → k = 0) ∧ ((θ : ℝ) = 1 → k = 2) := by
  by_cases hz : θ = 0
  · subst θ
    fin_cases k <;> norm_num [binomial_real_singleton, Nat.choose]
  by_cases ho : θ = 1
  · subst θ
    fin_cases k <;> norm_num [binomial_real_singleton, Nat.choose]
  have ht : 0 < (θ : ℝ) := lt_of_le_of_ne θ.2.1 (fun e => hz (Subtype.ext e.symm))
  have hc : 0 < 1 - (θ : ℝ) := sub_pos.mpr (lt_of_le_of_ne θ.2.2 (fun e => ho (Subtype.ext e)))
  refine iff_of_true ?_ ⟨fun e => (hz (Subtype.ext e)).elim, fun e => (ho (Subtype.ext e)).elim⟩
  fin_cases k <;> norm_num [binomial_real_singleton, Nat.choose] <;> positivity

/-- For `n` cases with genome-wide fractions `θ i ∈ [0,1]`, local counts `N i ∈ {0,1,2}` and
`Ω > 0`, the likelihood is positive exactly when each `θ i = 0` has count zero and each
`θ i = 1` has count two. Interior fractions impose no restriction on the observed count.

Sources: Pasaniuc et al. (2011), Methods, ADM; support characterized here. -/
theorem admLikelihood_pos_iff {n : ℕ} (θ : Fin n → I) (N : Fin n → Fin 3) {Ω : ℝ}
    (hΩ : 0 < Ω) : 0 < admLikelihood θ N Ω ↔
      ∀ i, ((θ i : ℝ) = 0 → N i = 0) ∧ ((θ i : ℝ) = 1 → N i = 2) := by
  rw [admLikelihood_factorization]
  have hd : 0 < ∏ i, (1 - (θ i : ℝ) + θ i * Ω) ^ 2 :=
    Finset.prod_pos fun i _ => pow_pos (tiltDen_pos (θ i) hΩ) _
  rw [div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_right (pow_pos hΩ _)]
  constructor
  · intro h i
    apply (nullProb_pos_iff _ _).mp
    have hne := (Finset.prod_ne_zero_iff.mp (ne_of_gt h)) i (Finset.mem_univ i)
    exact lt_of_le_of_ne (admProb_mem_Icc (θ i) one_pos (N i)).1 hne.symm
  · intro h
    exact Finset.prod_pos fun i _ => (nullProb_pos_iff _ _).mpr (h i)

/-- For `n` cases with fractions `θ i ∈ [0,1]` and counts `N i ∈ {0,1,2}`, the profiled
likelihood is the supremum of `L(Ω)` over positive odds, whether or not it is attained.

Sources: Pasaniuc et al. (2011), Methods, ADM; supremum convention as in the SNP1 statistic. -/
noncomputable def admProfile {n : ℕ} (θ : Fin n → I) (N : Fin n → Fin 3) : ℝ :=
  sSup (admLikelihood θ N '' Ioi 0)

/-- With `n` cases, fractions `θ i ∈ [0,1]` and counts `N i ∈ {0,1,2}`, the supremum over
positive odds is at least the null likelihood and at most one.

Sources: Pasaniuc et al. (2011), Methods, ADM; finite bounds derived here. -/
theorem admProfile_mem_Icc {n : ℕ} (θ : Fin n → I) (N : Fin n → Fin 3) :
    admProfile θ N ∈ Icc (admLikelihood θ N 1) 1 := by
  have hmem : admLikelihood θ N 1 ∈ admLikelihood θ N '' Ioi 0 := ⟨1, one_pos, rfl⟩
  have hub : 1 ∈ upperBounds (admLikelihood θ N '' Ioi 0) :=
    fun _ ⟨Ω, hΩ, e⟩ => e ▸ (admLikelihood_mem_Icc θ N hΩ).2
  exact ⟨le_csSup ⟨1, hub⟩ hmem, csSup_le ⟨_, hmem⟩ hub⟩

/-- For `n` cases with fractions `θ i ∈ [0,1]` and counts `N i ∈ {0,1,2}`, the supremum
of the likelihood over positive odds is positive exactly when each observed count is possible:
`θ i = 0` requires `N i = 0` and `θ i = 1` requires `N i = 2`.

Sources: Pasaniuc et al. (2011), Methods, ADM; profile support derived here. -/
theorem admProfile_pos_iff {n : ℕ} (θ : Fin n → I) (N : Fin n → Fin 3) :
    0 < admProfile θ N ↔ ∀ i, ((θ i : ℝ) = 0 → N i = 0) ∧ ((θ i : ℝ) = 1 → N i = 2) := by
  refine ⟨fun h => ?_, fun h => ((admLikelihood_pos_iff θ N one_pos).mpr h).trans_le
    (admProfile_mem_Icc θ N).1⟩
  by_contra hs
  have hub : 0 ∈ upperBounds (admLikelihood θ N '' Ioi 0) := by
    rintro _ ⟨Ω, hΩ, rfl⟩
    exact le_of_not_gt (fun hp => hs ((admLikelihood_pos_iff θ N hΩ).mp hp))
  exact h.not_ge (csSup_le ⟨_, ⟨1, one_pos, rfl⟩⟩ hub)

/-- **Case-only admixture association.** For `n` cases, let `θ i ∈ [0,1]` be the genome-wide
ancestry fraction and `N i ∈ {0,1,2}` the number of chromosomes of that ancestry at a candidate
locus. With `L(Ω)` the product of the `Binomial(2, θ i)` masses tilted by the factors
`Ω^(N i) / (1 - θ i + θ i Ω)^2`, the statistic is `2 log ((sup_{Ω > 0} L(Ω)) / L(1))`.
It uses no controls. If an observed count is impossible at an endpoint then the quotient is
`0 / 0`; totalized real division and logarithm return zero, not a statistical test on such data.

Sources: Pasaniuc et al. (2011), Methods, “ADM: admixture association using cases only”. -/
noncomputable def admStat {n : ℕ} (θ : Fin n → I) (N : Fin n → Fin 3) : ℝ :=
  2 * Real.log (admProfile θ N / admLikelihood θ N 1)

/-- For `n` cases with fractions `θ i ∈ [0,1]` and counts `N i ∈ {0,1,2}`, the ADM statistic
is nonnegative. On the support the profiled likelihood dominates the positive null likelihood;
outside it the totalized statistic is zero.

Sources: Pasaniuc et al. (2011), Methods, ADM; nonnegativity derived here. -/
theorem admStat_nonneg {n : ℕ} (θ : Fin n → I) (N : Fin n → Fin 3) : 0 ≤ admStat θ N := by
  rcases (admLikelihood_mem_Icc θ N one_pos).1.eq_or_lt with h | h
  · simp [admStat, ← h]
  · exact mul_nonneg two_pos.le (Real.log_nonneg ((one_le_div h).mpr (admProfile_mem_Icc θ N).1))

/-- At one locus with `n` cases, genome-wide fractions `θ i ∈ [0,1]`, counts `N i ∈ {0,1,2}`
and positive null likelihood, the statistic depends on the counts only through their sum `K`:
it is twice the log of the supremum of `Ω^K / ∏ i, (1 - θ i + θ i Ω)^2` over positive odds.

Sources: Pasaniuc et al. (2011), Methods, ADM; null factors cancelled here. -/
theorem admStat_eq_profileRatio {n : ℕ} (θ : Fin n → I) (N : Fin n → Fin 3)
    (h : 0 < admLikelihood θ N 1) : admStat θ N = 2 * Real.log (sSup
      ((fun Ω : ℝ => Ω ^ (∑ i, (N i : ℕ)) / ∏ i, (1 - (θ i : ℝ) + θ i * Ω) ^ 2) '' Ioi 0)) := by
  let e := OrderIso.divRight₀ (admLikelihood θ N 1) h
  have hb : BddAbove (admLikelihood θ N '' Ioi 0) :=
    ⟨1, fun _ ⟨Ω, hΩ, hx⟩ => hx ▸ (admLikelihood_mem_Icc θ N hΩ).2⟩
  unfold admStat admProfile
  apply congrArg (fun x : ℝ => 2 * Real.log x)
  change e (sSup (admLikelihood θ N '' Ioi 0)) = sSup _
  rw [e.map_csSup' ((nonempty_Ioi (a := (0 : ℝ))).image _) hb, image_image]
  apply congrArg sSup
  apply image_congr
  intro Ω _
  change admLikelihood θ N Ω / admLikelihood θ N 1 = _
  rw [admLikelihood_factorization θ N Ω, div_right_comm, mul_div_cancel_left₀ _ h.ne']

private lemma admProb_eq_tiltMass (θ : I) {Ω p : ℝ} (hΩ : 0 < Ω)
    (hp : p * (1 - (θ : ℝ) + θ * Ω) = θ * Ω) (k : Fin 3) :
    admProb θ Ω k = (Nat.choose 2 k : ℝ) * p ^ (k : ℕ) * (1 - p) ^ (2 - (k : ℕ)) := by
  let d := 1 - (θ : ℝ) + θ * Ω
  have hd : d ≠ 0 := (tiltDen_pos θ hΩ).ne'
  have ht : (θ : ℝ) * Ω = p * d := hp.symm
  have hc : 1 - (θ : ℝ) = (1 - p) * d := by dsimp [d]; nlinarith only [hp]
  calc
    _ = (Nat.choose 2 k : ℝ) * ((θ : ℝ) * Ω) ^ (k : ℕ) * (1 - θ) ^ (2 - (k : ℕ)) / d ^ 2 := by
      rw [admProb, binomial_real_singleton, mul_pow]
      dsimp [d]
      ring
    _ = _ := by
      rw [ht, hc, div_eq_iff (pow_ne_zero 2 hd)]
      fin_cases k <;> norm_num [Nat.choose] <;> ring

/-- For one case with interior genome-wide ancestry `0 < θ < 1` and count `k ∈ {0,1,2}`,
the supremum over positive odds is `1/2` for one chromosome and `1` for zero or two.

Sources: Pasaniuc et al. (2011), Methods, ADM; single-case optimum derived here. -/
theorem admProfile_single (θ : I) (h₀ : 0 < (θ : ℝ)) (h₁ : (θ : ℝ) < 1) (k : Fin 3) :
    admProfile (n := 1) (fun _ => θ) (fun _ => k) = if k = 1 then 1 / 2 else 1 := by
  let f (p : ℝ) := (Nat.choose 2 k : ℝ) * p ^ (k : ℕ) * (1 - p) ^ (2 - (k : ℕ))
  have hub (Ω : ℝ) (hΩ : 0 < Ω) : admProb θ Ω k ≤ if k = 1 then 1 / 2 else 1 := by
    split_ifs with hk
    · subst k
      let p := (θ : ℝ) * Ω / (1 - θ + θ * Ω)
      have hp : p * (1 - (θ : ℝ) + θ * Ω) = θ * Ω := div_mul_cancel₀ _ (tiltDen_pos θ hΩ).ne'
      rw [admProb_eq_tiltMass θ hΩ hp]
      norm_num [Nat.choose]
      nlinarith only [sq_nonneg (2 * p - 1)]
    · exact (admProb_mem_Icc θ hΩ k).2
  have hsingle (Ω : ℝ) : admLikelihood (n := 1) (fun _ => θ) (fun _ => k) Ω = admProb θ Ω k := by
    simp [admLikelihood]
  unfold admProfile
  apply csSup_eq_of_is_forall_le_of_forall_le_imp_ge ((nonempty_Ioi (a := (0 : ℝ))).image _)
  · rintro _ ⟨Ω, hΩ, rfl⟩
    rw [hsingle]
    exact hub Ω hΩ
  · intro b hb
    have hsub : Ioo (0 : ℝ) 1 ⊆ {p | f p ≤ b} := by
      intro p hp
      let Ω := p * (1 - θ) / (θ * (1 - p))
      have hΩ : 0 < Ω := div_pos (mul_pos hp.1 (sub_pos.mpr h₁)) (mul_pos h₀ (sub_pos.mpr hp.2))
      have htilt : p * (1 - (θ : ℝ) + θ * Ω) = θ * Ω := by
        dsimp [Ω]
        field_simp [h₀.ne', (sub_pos.mpr hp.2).ne']
        ring
      have h := hb _ ⟨Ω, hΩ, rfl⟩
      rw [hsingle, admProb_eq_tiltMass θ hΩ htilt] at h
      exact h
    have hcont : Continuous f := by unfold f; fun_prop
    have hclosed := closure_minimal hsub (isClosed_le hcont continuous_const)
    rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at hclosed
    have hAt (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : f p ≤ b := hclosed hp
    fin_cases k
    · simpa [f, Nat.choose] using hAt 0 (by norm_num)
    · convert hAt (1 / 2) (by norm_num) using 1
      norm_num [f, Nat.choose]
    · simpa [f, Nat.choose] using hAt 1 (by norm_num)

end Domains.Biology.StatisticalGenetics.AdmixtureAssociation
