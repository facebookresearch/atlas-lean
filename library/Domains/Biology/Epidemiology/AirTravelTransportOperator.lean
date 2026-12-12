/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Notation
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multinomial air-travel transport operator

Cities `j : Fin V` have populations `N j > 0` and `w j l ≥ 0` is the number of
passengers per unit time travelling on the direct connection `j → l`
(`w j j = 0`). For a time step `dt > 0` with `∑ l, w j l * dt ≤ N j` for every
`j`, the per-step travel probability is `p j l = w j l * dt / N j`.

For a compartment `m` (susceptible, latent, infectious, recovered, …) let
`X j m` be its size in city `j`, with `∑ m, X j m = N j`. In one step, each of
the `X j m` individuals independently travels to city `l` with probability
`p j l` or stays with probability `1 - ∑ l, p j l`, so the outgoing counts
`(ξ j m l) l` are multinomial with `X j m` trials. The stochastic transport
operator is the net balance `Ω j m = ∑ l, (ξ l m j - ξ j m l)`.

The multinomial law is stated here as an explicit probability mass function on
`Fin V → ℕ` (destination counts, with the staying count `n - ∑ l, k l` left
implicit), following the `Measure.sum` of Dirac measures pattern of
`ProbabilityTheory.geometricMeasure`; Mathlib has no multinomial distribution.
Finiteness of the compartment index and measurability of the counts are the
source's standard conditions, supplied via `Fintype M` and `HasLaw`.

The moment formulas follow from the multinomial generating polynomial and its
first two derivatives, transferred through `HasLaw`. Finite sums then give the
transport expectations and pointwise conservation.

Sources: V. Colizza, A. Barrat, M. Barthélemy, A.-J. Valleron, A. Vespignani,
"Modeling the worldwide spread of pandemic influenza: baseline case and
containment interventions", PLoS Medicine 4(1) (2007) e13, Methods, "The Model",
https://doi.org/10.1371/journal.pmed.0040013.
-/
@[expose] public section

namespace WantedExt.Biology.Epidemiology.AirTravelTransportOperatorWanted

open MeasureTheory ProbabilityTheory

open scoped ProbabilityTheory

/-- Per-step travel probability `p j l = w j l * dt / N j`. -/
noncomputable def travelProb {V : ℕ} (w : Fin V → Fin V → ℝ) (N : Fin V → ℕ)
    (dt : ℝ) (j l : Fin V) : ℝ :=
  w j l * dt / (N j : ℝ)

/-- Multinomial probability mass function on destination counts `k : Fin V → ℕ`
for `n` trials with destination probabilities `p`, with the staying count
`n - ∑ l, k l` and staying probability `1 - ∑ l, p l` left implicit. -/
noncomputable def multinomialPMF {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (k : Fin V → ℕ) : ℝ :=
  let s := ∑ l, k l
  let stay := 1 - ∑ l, p l
  if s ≤ n then (n.factorial : ℝ) / (((n - s).factorial : ℝ) * ∏ l, ((k l).factorial : ℝ))
    * stay ^ (n - s) * ∏ l, p l ^ k l
  else 0

/-- Multinomial law on `Fin V → ℕ` for `n` trials with destination probabilities
`p`, as a sum of Dirac measures weighted by `multinomialPMF`. -/
noncomputable def multinomialLaw {V : ℕ} (n : ℕ) (p : Fin V → ℝ) :
    Measure (Fin V → ℕ) :=
  Measure.sum (fun k => ENNReal.ofReal (multinomialPMF n p k) • Measure.dirac k)

/-- Stochastic transport operator: the net balance
`Ω j m ω = ∑ l, (ξ l m j ω - ξ j m l ω)` of incoming minus outgoing travellers
of compartment `m` for city `j`. -/
noncomputable def transportOperator {V : ℕ} {M Ω : Type*}
    (xi : Fin V → M → Fin V → Ω → ℕ) (j : Fin V) (m : M) (ω : Ω) : ℝ :=
  ∑ l, ((xi l m j ω : ℝ) - (xi j m l ω : ℝ))

open Finset Polynomial
private noncomputable def weight {D : ℕ} (p : Fin D → ℝ) (k : Fin D → ℕ) : ℝ :=
  (Nat.multinomial univ k : ℝ) * ∏ i, p i ^ k i
private theorem generating {D : ℕ} (p : Fin D → ℝ) (A : Finset (Fin D)) (n : ℕ) :
    (∑ i, C (p i) * X ^ (if i ∈ A then 1 else 0)) ^ n =
      ∑ k ∈ piAntidiag univ n, C (weight p k) * X ^ (∑ i ∈ A, k i) := by
  rw [sum_pow_eq_sum_piAntidiag]
  apply sum_congr rfl
  intro k hk
  simp only [mul_pow, ← map_pow, prod_mul_distrib, ← map_prod, ← pow_mul,
    ← prod_pow_eq_pow_sum, ite_mul, one_mul, zero_mul]
  simp [weight, mul_assoc]
private theorem lin_eval {D : ℕ} (p : Fin D → ℝ) (A : Finset (Fin D)) :
    (∑ i, C (p i) * X ^ (if i ∈ A then 1 else 0) : ℝ[X]).eval 1 = ∑ i, p i := by
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro i hi
  by_cases h : i ∈ A <;> simp [h]
private theorem lin_derivative {D : ℕ} (p : Fin D → ℝ) (A : Finset (Fin D)) :
    derivative (∑ i, C (p i) * X ^ (if i ∈ A then 1 else 0) : ℝ[X]) =
      C (∑ i ∈ A, p i) := by
  rw [derivative_sum]
  calc
    _ = ∑ i, if i ∈ A then C (p i) else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases h : i ∈ A <;> simp [h]
    _ = _ := by simp [← map_sum, sum_ite_mem]
private theorem first_moment {D : ℕ} (p : Fin D → ℝ) (A : Finset (Fin D))
    (n : ℕ) (hp : ∑ i, p i = 1) :
    (∑ k ∈ piAntidiag univ n, weight p k * (∑ i ∈ A, k i : ℕ)) =
      (n : ℝ) * ∑ i ∈ A, p i := by
  have h := congrArg (fun f : ℝ[X] => (derivative f).eval 1) (generating p A n)
  rw [derivative_pow, lin_derivative, eval_mul, eval_mul, eval_pow, lin_eval, hp] at h
  simpa [derivative_sum, eval_finsetSum, derivative_C_mul_X_pow, derivative_X_pow] using h.symm
private theorem second_factorial_moment {D : ℕ} (p : Fin D → ℝ) (A : Finset (Fin D))
    (n : ℕ) (hp : ∑ i, p i = 1) :
    (∑ k ∈ piAntidiag univ n, weight p k * (∑ i ∈ A, k i : ℕ) *
      ((∑ i ∈ A, k i : ℕ) - 1 : ℕ)) =
      (n : ℝ) * (n - 1 : ℕ) * (∑ i ∈ A, p i) ^ 2 := by
  have h := congrArg (fun f : ℝ[X] => (derivative (derivative f)).eval 1)
    (generating p A n)
  conv_lhs at h =>
    rw [derivative_pow, lin_derivative, derivative_mul, derivative_C, mul_zero,
      add_zero, derivative_C_mul, derivative_pow, lin_derivative]
  simp only [derivative_sum, derivative_C_mul_X_pow] at h
  simp only [eval_mul, eval_C, eval_pow, hp, one_pow, mul_one,
    eval_finsetSum, eval_X] at h
  have hm : (n : ℝ) * (((n - 1 : ℕ) : ℝ) * ∑ i ∈ A, p i) * ∑ i ∈ A, p i =
      (n : ℝ) * (n - 1 : ℕ) * (∑ i ∈ A, p i) ^ 2 := by ring
  exact h.symm.trans hm

private noncomputable def countSupport {V : ℕ} (n : ℕ) : Finset (Fin V → ℕ) :=
  (Finset.piAntidiag (Finset.univ : Finset (Fin (V + 1))) n).image Fin.tail
private theorem mem_countSupport {V : ℕ} (n : ℕ) (k : Fin V → ℕ) :
    k ∈ countSupport n ↔ ∑ l, k l ≤ n := by
  classical
  constructor
  · rintro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    have hs := (Finset.mem_piAntidiag.mp ha).1
    rw [Fin.sum_univ_succ] at hs
    change a 0 + ∑ l, Fin.tail a l = n at hs
    omega
  · intro h
    refine Finset.mem_image.mpr ⟨Fin.cons (n - ∑ l, k l) k, ?_, ?_⟩
    · simp [Finset.mem_piAntidiag, Fin.sum_univ_succ, Nat.sub_add_cancel h]
    · simp
private theorem tail_injOn {V : ℕ} (n : ℕ) :
    Set.InjOn (Fin.tail : (Fin (V + 1) → ℕ) → Fin V → ℕ)
      (↑(Finset.piAntidiag (Finset.univ : Finset (Fin (V + 1))) n) : Set (Fin (V + 1) → ℕ)) := by
  intro a ha b hb hab
  have ha' := (Finset.mem_piAntidiag.mp ha).1
  have hb' := (Finset.mem_piAntidiag.mp hb).1
  rw [Fin.sum_univ_succ] at ha' hb'
  change a 0 + ∑ l, Fin.tail a l = n at ha'
  change b 0 + ∑ l, Fin.tail b l = n at hb'
  have hz : a 0 = b 0 := by rw [hab] at ha'; omega
  ext i
  refine Fin.cases hz (fun l => congrFun hab l) i
private theorem pmf_eq_weight {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (k : Fin (V + 1) → ℕ) (hk : k ∈ Finset.piAntidiag Finset.univ n) :
    multinomialPMF n p (Fin.tail k) = weight (Fin.cons (1 - ∑ l, p l) p) k := by
  classical
  have hs := (Finset.mem_piAntidiag.mp hk).1
  rw [Fin.sum_univ_succ] at hs
  change k 0 + ∑ l, Fin.tail k l = n at hs
  have hle : ∑ l, Fin.tail k l ≤ n := by omega
  have hstay : n - ∑ l, Fin.tail k l = k 0 := by omega
  have hm := congrArg (fun a : ℕ => (a : ℝ)) (Nat.multinomial_spec Finset.univ k)
  simp only [Nat.cast_mul, Nat.cast_prod] at hm
  rw [(Finset.mem_piAntidiag.mp hk).1] at hm
  have hp : (∏ l, ((k l).factorial : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l hl
    exact_mod_cast Nat.factorial_ne_zero (k l)
  have hc : (n.factorial : ℝ) / (∏ l, ((k l).factorial : ℝ)) =
      (Nat.multinomial Finset.univ k : ℝ) := by
    apply (div_eq_iff hp).mpr
    simpa [mul_comm] using hm.symm
  simp only [multinomialPMF, ite_eq_left hle, hstay, weight]
  simp only [Fin.tail]
  rw [← Fin.prod_univ_succ (fun l => ((k l).factorial : ℝ)), hc, Fin.prod_univ_succ]
  simp [mul_assoc]
private theorem pmf_nonneg {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l ≤ 1) (k : Fin V → ℕ) :
    0 ≤ multinomialPMF n p k := by
  dsimp only [multinomialPMF]
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · exact pow_nonneg (sub_nonneg.mpr hs) _
    · exact Finset.prod_nonneg (fun l hl => pow_nonneg (hp l) _)
  · rfl
private theorem law_integrable {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (f : (Fin V → ℕ) → ℝ) : Integrable f (multinomialLaw n p) := by
  classical
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  apply summable_of_ne_finset_zero (s := countSupport n)
  intro k hk
  have hs : ¬ ∑ l, k l ≤ n := by simpa only [mem_countSupport] using hk
  simp [multinomialPMF, hs]
private theorem law_integral {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l ≤ 1) (f : (Fin V → ℕ) → ℝ) :
    (∫ k, f k ∂multinomialLaw n p) =
      ∑ k ∈ Finset.piAntidiag Finset.univ n,
        weight (Fin.cons (1 - ∑ l, p l) p) k * f (Fin.tail k) := by
  classical
  rw [multinomialLaw, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (pmf_nonneg n p hp hs _), smul_eq_mul]
  rw [tsum_eq_sum (s := countSupport n)]
  · rw [countSupport, Finset.sum_image (tail_injOn n)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [pmf_eq_weight n p k hk]
  · intro k hk
    have hnot : ¬ ∑ l, k l ≤ n := by simpa only [mem_countSupport] using hk
    simp [multinomialPMF, hnot]
private theorem law_count_moments {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l ≤ 1) (A : Finset (Fin V)) :
    (∫ k, ((∑ i ∈ A, k i : ℕ) : ℝ) ∂multinomialLaw n p) = (n : ℝ) * ∑ i ∈ A, p i ∧
    (∫ k, ((∑ i ∈ A, k i : ℕ) : ℝ) ^ 2 ∂multinomialLaw n p) =
      (n : ℝ) * ((n : ℝ) - 1) * (∑ i ∈ A, p i) ^ 2 + (n : ℝ) * ∑ i ∈ A, p i := by
  classical
  let q : Fin (V + 1) → ℝ := Fin.cons (1 - ∑ l, p l) p
  let B : Finset (Fin (V + 1)) := A.image Fin.succ
  have hq : ∑ i, q i = 1 := by simp [q, Fin.sum_univ_succ]
  have hsum (k : Fin (V + 1) → ℕ) : ∑ i ∈ B, k i = ∑ l ∈ A, Fin.tail k l := by
    dsimp only [B]
    rw [Finset.sum_image]
    · rfl
    · intro a ha b hb h
      exact Fin.succ_inj.mp h
  have hprob : ∑ i ∈ B, q i = ∑ l ∈ A, p l := by
    dsimp only [B]
    rw [Finset.sum_image]
    · simp [q]
    · intro a ha b hb h
      exact Fin.succ_inj.mp h
  have hfirst := first_moment q B n hq
  have hsecond := second_factorial_moment q B n hq
  simp only [hsum, hprob] at hfirst hsecond
  have hnat (a : ℕ) : (a : ℝ) * (a - 1 : ℕ) = (a : ℝ) * ((a : ℝ) - 1) := by
    cases a with
    | zero => simp
    | succ a => simp
  constructor
  · rw [law_integral n p hp hs]
    exact hfirst
  · rw [law_integral n p hp hs]
    calc
      _ = (∑ k ∈ Finset.piAntidiag Finset.univ n,
          weight q k * ((∑ i ∈ A, Fin.tail k i : ℕ) : ℝ) *
            ((∑ i ∈ A, Fin.tail k i : ℕ) - 1 : ℕ)) +
          ∑ k ∈ Finset.piAntidiag Finset.univ n,
            weight q k * (∑ i ∈ A, Fin.tail k i : ℕ) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [mul_assoc, hnat]
        ring
      _ = _ := by rw [hsecond, hfirst, hnat]

private theorem law_memLp {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (f : (Fin V → ℕ) → ℝ) : MemLp f 2 (multinomialLaw n p) := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable f).aestronglyMeasurable).mpr
  exact law_integrable n p _
private theorem law_coordinate_moments {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l ≤ 1) :
    (∀ l, (∫ k, (k l : ℝ) ∂multinomialLaw n p) = (n : ℝ) * p l) ∧
    (∀ l, (∫ k, (k l : ℝ) ^ 2 ∂multinomialLaw n p) =
      (n : ℝ) * ((n : ℝ) - 1) * p l ^ 2 + (n : ℝ) * p l) ∧
    (∀ l t, l ≠ t → (∫ k, (k l : ℝ) * (k t : ℝ) ∂multinomialLaw n p) =
      (n : ℝ) * ((n : ℝ) - 1) * p l * p t) := by
  classical
  have hsingle (l : Fin V) := law_count_moments n p hp hs {l}
  simp only [Finset.sum_singleton] at hsingle
  refine ⟨fun l => (hsingle l).1, fun l => (hsingle l).2, ?_⟩
  intro l t hlt
  have hpair := (law_count_moments n p hp hs {l, t}).2
  simp only [Finset.sum_pair hlt, Nat.cast_add] at hpair
  have hsq : (∫ k, ((k l : ℝ) + (k t : ℝ)) ^ 2 ∂multinomialLaw n p) =
      (∫ k, (k l : ℝ) ^ 2 ∂multinomialLaw n p) +
      2 * (∫ k, (k l : ℝ) * (k t : ℝ) ∂multinomialLaw n p) +
      (∫ k, (k t : ℝ) ^ 2 ∂multinomialLaw n p) := by
    calc
      _ = ∫ k, ((k l : ℝ) ^ 2 + 2 * ((k l : ℝ) * (k t : ℝ))) + (k t : ℝ) ^ 2
          ∂multinomialLaw n p := by
        apply integral_congr_ae
        filter_upwards [] with k
        ring
      _ = _ := by
        rw [integral_add (law_integrable n p _) (law_integrable n p _),
          integral_add (law_integrable n p _) (law_integrable n p _), integral_const_mul]
  rw [(hsingle l).2, (hsingle t).2] at hsq
  nlinarith [hpair]
private theorem law_variance {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l ≤ 1) [IsProbabilityMeasure (multinomialLaw n p)]
    (l : Fin V) : Var[fun k => (k l : ℝ); multinomialLaw n p] =
      (n : ℝ) * p l * (1 - p l) := by
  rw [variance_eq_sub (law_memLp n p _)]
  change (∫ k, (k l : ℝ) ^ 2 ∂multinomialLaw n p) -
    (∫ k, (k l : ℝ) ∂multinomialLaw n p) ^ 2 = _
  rw [(law_coordinate_moments n p hp hs).1 l, (law_coordinate_moments n p hp hs).2.1 l]
  ring
private theorem law_covariance {V : ℕ} (n : ℕ) (p : Fin V → ℝ)
    (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l ≤ 1) [IsProbabilityMeasure (multinomialLaw n p)]
    (l t : Fin V) (hlt : l ≠ t) :
    cov[fun k => (k l : ℝ), fun k => (k t : ℝ); multinomialLaw n p] =
      -((n : ℝ) * p l * p t) := by
  rw [covariance_eq_sub (law_memLp n p _) (law_memLp n p _)]
  change (∫ k, (k l : ℝ) * (k t : ℝ) ∂multinomialLaw n p) -
    (∫ k, (k l : ℝ) ∂multinomialLaw n p) *
    (∫ k, (k t : ℝ) ∂multinomialLaw n p) = _
  rw [(law_coordinate_moments n p hp hs).1 l, (law_coordinate_moments n p hp hs).1 t,
    (law_coordinate_moments n p hp hs).2.2 l t hlt]
  ring

/-- **Multinomial air-travel transport operator.** With the setup above, and each
outgoing-count vector multinomial with `X j m` trials: the outgoing counts have
mean `w j l * dt * X j m / N j` (travellers carry the prevalence of their city
of origin), variance `X j m * p * (1 - p)` and covariance `-X j m * p l * p k`
for `l ≠ k`; the expected transport operator is
`dt * ∑ l, (w l j * X l m / N l - w j l * X j m / N j)`; summing over
compartments, the expected population change of city `j` is
`dt * ∑ l, (w l j - w j l)`; under symmetric traffic every city is conserved in
expectation; and the total population is conserved exactly, pointwise in `ω`.

Source: Colizza et al. (2007), Methods, "The Model". -/
public theorem transport_moments {V : ℕ} {M Ω : Type*} [Fintype M]
    [MeasurableSpace Ω] (N : Fin V → ℕ) (w : Fin V → Fin V → ℝ) (dt : ℝ)
    (X : Fin V → M → ℕ) (hN : ∀ j, 0 < N j)
    (hw_nonneg : ∀ j l, 0 ≤ w j l) (hw_diag : ∀ j, w j j = 0)
    (hdt : 0 < dt) (hcap : ∀ j, ∑ l, w j l * dt ≤ (N j : ℝ))
    (hX : ∀ j, ∑ m, X j m = N j) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (xi : Fin V → M → Fin V → Ω → ℕ)
    (hlaw : ∀ j m, HasLaw (fun ω l => xi j m l ω)
      (multinomialLaw (X j m) (fun l => travelProb w N dt j l)) μ) :
    (∀ j m l, μ[fun ω => ((xi j m l ω : ℕ) : ℝ)]
        = w j l * dt * (X j m : ℝ) / (N j : ℝ))
    ∧ (∀ j m l, Var[fun ω => ((xi j m l ω : ℕ) : ℝ); μ]
        = (X j m : ℝ) * travelProb w N dt j l * (1 - travelProb w N dt j l))
    ∧ (∀ j m l k, l ≠ k →
        cov[fun ω => ((xi j m l ω : ℕ) : ℝ), fun ω => ((xi j m k ω : ℕ) : ℝ); μ]
        = -((X j m : ℝ) * travelProb w N dt j l * travelProb w N dt j k))
    ∧ (∀ j m, μ[transportOperator xi j m]
        = dt * ∑ l, (w l j * (X l m : ℝ) / (N l : ℝ)
          - w j l * (X j m : ℝ) / (N j : ℝ)))
    ∧ (∀ j, (∑ m, μ[transportOperator xi j m])
        = dt * ∑ l, (w l j - w j l))
    ∧ ((∀ j l, w j l = w l j) →
        ∀ j, (∑ m, μ[transportOperator xi j m]) = 0)
    ∧ (∀ ω, (∑ j, ∑ m, transportOperator xi j m ω) = 0)
    := by
  classical
  have hNreal (j : Fin V) : (0 : ℝ) < N j := by exact_mod_cast hN j
  have hp (j l : Fin V) : 0 ≤ travelProb w N dt j l := by
    by_cases h : j = l
    · subst l
      simp [travelProb, hw_diag j]
    · exact div_nonneg (mul_nonneg (hw_nonneg j l) hdt.le) (hNreal j).le
  have hs (j : Fin V) : ∑ l, travelProb w N dt j l ≤ 1 := by
    simp only [travelProb, ← Finset.sum_div]
    exact (div_le_one (hNreal j)).mpr (hcap j)
  have hint (j : Fin V) (m : M) (l : Fin V) :
      Integrable (fun ω => (xi j m l ω : ℝ)) μ :=
    (hlaw j m).integrable_fun_comp (law_integrable (X j m) _ (fun k => (k l : ℝ)))
  have hmean (j : Fin V) (m : M) (l : Fin V) :
      μ[fun ω => ((xi j m l ω : ℕ) : ℝ)] =
        w j l * dt * (X j m : ℝ) / (N j : ℝ) := by
    have he := (hlaw j m).integral_comp
      (measurable_of_countable (fun k : Fin V → ℕ => (k l : ℝ))).aestronglyMeasurable
    change μ[fun ω => (xi j m l ω : ℝ)] = _ at he
    rw [he, (law_coordinate_moments (X j m) _ (hp j) (hs j)).1 l]
    simp only [travelProb]
    ring
  have hvar (j : Fin V) (m : M) (l : Fin V) :
      Var[fun ω => ((xi j m l ω : ℕ) : ℝ); μ] =
        (X j m : ℝ) * travelProb w N dt j l * (1 - travelProb w N dt j l) := by
    let : IsProbabilityMeasure (multinomialLaw (X j m) (fun l => travelProb w N dt j l)) :=
      (hlaw j m).isProbabilityMeasure_iff.mp inferInstance
    have hv := variance_map
      (measurable_of_countable (fun k : Fin V → ℕ => (k l : ℝ))).aemeasurable
      (hlaw j m).aemeasurable
    rw [(hlaw j m).map_eq] at hv
    simp only [Function.comp_def] at hv
    rw [← hv]
    exact law_variance (X j m) _ (hp j) (hs j) l
  have hcov (j : Fin V) (m : M) (l k : Fin V) (hlk : l ≠ k) :
      cov[fun ω => ((xi j m l ω : ℕ) : ℝ), fun ω => ((xi j m k ω : ℕ) : ℝ); μ] =
        -((X j m : ℝ) * travelProb w N dt j l * travelProb w N dt j k) := by
    let : IsProbabilityMeasure (multinomialLaw (X j m) (fun l => travelProb w N dt j l)) :=
      (hlaw j m).isProbabilityMeasure_iff.mp inferInstance
    rw [(hlaw j m).covariance_fun_comp
      (measurable_of_countable (fun a : Fin V → ℕ => (a l : ℝ))).aemeasurable
      (measurable_of_countable (fun a : Fin V → ℕ => (a k : ℝ))).aemeasurable]
    exact law_covariance (X j m) _ (hp j) (hs j) l k hlk
  have htransport (j : Fin V) (m : M) : μ[transportOperator xi j m] =
      dt * ∑ l, (w l j * (X l m : ℝ) / (N l : ℝ) -
        w j l * (X j m : ℝ) / (N j : ℝ)) := by
    unfold transportOperator
    rw [integral_finsetSum (f := fun l ω => (xi l m j ω : ℝ) - (xi j m l ω : ℝ))
      Finset.univ (fun l hl => (hint l m j).sub (hint j m l))]
    simp_rw [integral_sub (hint _ _ _) (hint _ _ _), hmean]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have hXreal (j : Fin V) : ∑ m, (X j m : ℝ) = (N j : ℝ) := by
    exact_mod_cast hX j
  have hpop (j : Fin V) : (∑ m, μ[transportOperator xi j m]) =
      dt * ∑ l, (w l j - w j l) := by
    simp_rw [htransport]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hXreal]
    rw [mul_div_cancel_right₀ _ (ne_of_gt (hNreal l)),
      mul_div_cancel_right₀ _ (ne_of_gt (hNreal j))]
  refine ⟨hmean, hvar, hcov, htransport, hpop, ?_, ?_⟩
  · intro hsym j
    rw [hpop]
    simp [hsym]
  · intro ω
    simp only [transportOperator, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    exact Finset.sum_comm


end WantedExt.Biology.Epidemiology.AirTravelTransportOperatorWanted
