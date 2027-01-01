/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Cournot
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Learners in the Cournot oligopoly

$n$ firms produce outputs $q_1, \dots, q_n \ge 0$ of one good. With total output $Q = \sum_k q_k$
the price is $a - bQ$, with $b > 0$, each unit costs $c \le a$, and firm $i$ earns
$q_i (a - bQ) - c q_i$. Write $q^* = (a - c)/(b(n + 1))$; for two firms with equal costs,
$(q^*, q^*)$ is the equilibrium of `Cournot.isCournotNash_linear` (test). Can a mediator who
correlates the outputs, or firms that learn without regret, lower total output and so raise the
price?

* `variance_add_le`: a coarse correlated $\varepsilon$-equilibrium with second moments, in which
  the rivals of each firm produce at most $(a - c)/b$ in mean, satisfies
  $b\, \mathrm{Var}\, Q + (b/4) \sum_i (m_i - q^*)^2 + (b(n + 2)/4)(M - n q^*)^2 \le n \varepsilon$,
  where $m_i$ is the mean output of firm $i$ and $M$ the mean of $Q$.
* `isCCE_iff`: a law of outputs $\ge 0$ with second moments is a coarse correlated equilibrium with
  $\varepsilon = 0$ if and only if $Q = n q^*$ almost surely and every mean output is $q^*$.
* `price_eq_of_isCCE`: in such an equilibrium the price is $c + b q^*$ almost surely and each mean
  profit is $b q^{*2}$.
* `eq_of_isCorrelatedEq`: in a correlated equilibrium with outputs $\ge 0$ and second moments each
  firm produces $q^*$ almost surely.
* `learners`: in $T \ge 1$ rounds with outputs $\ge 0$ and external regret at most $0$ against
  every fixed output $x \ge 0$, total output is $n q^*$ in every round and each average output is
  $q^*$.

**Reading.** Coarse correlation cannot lower total output: in a coarse correlated equilibrium with
$\varepsilon = 0$ the firms produce $n q^*$ together almost surely, and in a history with external
regret at most $0$ they do so in every round. Their shares may still vary around $q^*$: for two
firms, the rounds $(q^* + x, q^* - x)$ and $(q^* - x, q^* + x)$ with $|x| \le q^*$ have external
regret at most $0$ (test). Correlated equilibria fix the shares as well. The price $a - bQ$ is not
truncated at $0$: it is negative when $Q > a/b$.

## References

* L. Liu, *Correlated equilibrium of Cournot oligopoly competition*, Journal of Economic Theory
  68 (1996).
* A. Neyman, *Correlated equilibrium and potential games*, International Journal of Game
  Theory 26 (1997).
* T. Harks and P. von Falkenhausen, *Robust quantitative comparative statics for a multimarket
  paradox*, arXiv preprint (2013).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Domains.Economics.CournotLearners

open MathlibExt.Economics

variable {n : ℕ} {a b c : ℝ}

/-! ### Algebra -/

-- The sum of the best deviation values, minus the total profit at the means, as a sum of squares.
private theorem sum_sq_identity {A b : ℝ} (hb : b ≠ 0) (m : Fin n → ℝ) :
    ∑ j, (A - b * (∑ k, m k - m j)) ^ 2 / (4 * b) - A * ∑ k, m k + b * (∑ k, m k) ^ 2 =
      b / 4 * ∑ j, (m j - A / (b * (n + 1))) ^ 2 +
        b * (n + 2) / 4 * (∑ k, m k - n * (A / (b * (n + 1)))) ^ 2 := by
  set M := ∑ k, m k with hM
  set S := ∑ k, m k ^ 2 with hS
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1 : ∑ j, (A - b * (M - m j)) ^ 2 / (4 * b) =
      (n * (A - b * M) ^ 2 + 2 * b * (A - b * M) * M + b ^ 2 * S) / (4 * b) := by
    rw [← Finset.sum_div]
    congr 1
    calc ∑ j, (A - b * (M - m j)) ^ 2
        = ∑ j, ((A - b * M) ^ 2 + 2 * b * (A - b * M) * m j + b ^ 2 * m j ^ 2) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = n * (A - b * M) ^ 2 + 2 * b * (A - b * M) * M + b ^ 2 * S := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp [hM, hS]
  have h2 : ∑ j, (m j - A / (b * (n + 1))) ^ 2 =
      S - 2 * (A / (b * (n + 1))) * M + n * (A / (b * (n + 1))) ^ 2 := by
    calc ∑ j, (m j - A / (b * (n + 1))) ^ 2
        = ∑ j, (m j ^ 2 - 2 * (A / (b * (n + 1))) * m j + (A / (b * (n + 1))) ^ 2) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = S - 2 * (A / (b * (n + 1))) * M + n * (A / (b * (n + 1))) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [hM, hS]
  rw [h1, h2]
  field_simp
  ring

/-! ### Mean profits -/

variable {μ : Measure (Fin n → ℝ)}

-- Integrability that follows from second moments.
private theorem integrable_of_memLp [IsProbabilityMeasure μ]
    (hL2 : ∀ j, MemLp (fun q : Fin n → ℝ => q j) 2 μ) :
    (∀ k, Integrable (fun q : Fin n → ℝ => q k) μ) ∧
      MemLp (fun q : Fin n → ℝ => ∑ k, q k) 2 μ ∧
      ∀ j, Integrable (fun q : Fin n → ℝ => q j * ∑ k, q k) μ := by
  have hQ2 : MemLp (fun q : Fin n → ℝ => ∑ k, q k) 2 μ := memLp_finsetSum _ fun k _ => hL2 k
  exact ⟨fun k => (hL2 k).integrable one_le_two, hQ2, fun j => (hL2 j).integrable_mul hQ2⟩

-- Mean profit of a fixed output `x` against the rivals' outputs.
private theorem integral_profit_const [IsProbabilityMeasure μ]
    (hint : ∀ k, Integrable (fun q : Fin n → ℝ => q k) μ) (j : Fin n) (x : ℝ) :
    ∫ q, Cournot.profit a b c x (∑ k, q k - q j) ∂μ =
      x * (a - c - b * x) - b * x * (∫ q, ∑ k, q k ∂μ - ∫ q, q j ∂μ) := by
  have hQ : Integrable (fun q : Fin n → ℝ => ∑ k, q k) μ :=
    integrable_finsetSum _ fun k _ => hint k
  have h : ∀ q : Fin n → ℝ, Cournot.profit a b c x (∑ k, q k - q j) =
      x * (a - c - b * x) - b * x * (∑ k, q k - q j) := fun q => by unfold Cournot.profit; ring
  have hr : Integrable (fun q : Fin n → ℝ => ∑ k, q k - q j) μ := hQ.sub (hint j)
  simp only [h]
  rw [integral_sub (integrable_const _) (hr.const_mul _), integral_const,
    integral_const_mul, integral_sub hQ (hint j)]
  simp

-- Mean profit of a firm that follows its own output.
private theorem integral_profit_own (hint : ∀ k, Integrable (fun q : Fin n → ℝ => q k) μ)
    (hprod : ∀ j, Integrable (fun q : Fin n → ℝ => q j * ∑ k, q k) μ) (j : Fin n) :
    ∫ q, Cournot.profit a b c (q j) (∑ k, q k - q j) ∂μ =
      (a - c) * ∫ q, q j ∂μ - b * ∫ q, q j * ∑ k, q k ∂μ := by
  have h : ∀ q : Fin n → ℝ, Cournot.profit a b c (q j) (∑ k, q k - q j) =
      (a - c) * q j - b * (q j * ∑ k, q k) := fun q => by unfold Cournot.profit; ring
  simp only [h]
  rw [integral_sub ((hint j).const_mul _) ((hprod j).const_mul _), integral_const_mul,
    integral_const_mul]

-- The products `q j * Q` add up to `Q ^ 2`.
private theorem sum_integral_mul
    (hprod : ∀ j, Integrable (fun q : Fin n → ℝ => q j * ∑ k, q k) μ) :
    ∑ j, ∫ q, q j * ∑ k, q k ∂μ = ∫ q, (∑ k, q k) ^ 2 ∂μ := by
  rw [← integral_finsetSum _ fun j _ => hprod j]
  congr 1
  funext q
  rw [← Finset.sum_mul, sq]

/-! ### Coarse correlated equilibria -/

/-- **In the Cournot oligopoly with $n$ firms, price $a - bQ$ with $b > 0$ and unit cost $c$, every
coarse correlated $\varepsilon$-equilibrium with second moments in which the rivals of each firm
produce at most $(a - c)/b$ in mean satisfies
$b\, \mathrm{Var}\, Q + (b/4) \sum_i (m_i - q^*)^2 + (b(n + 2)/4)(M - n q^*)^2 \le n \varepsilon$,
for every real $\varepsilon$.** Let $\mu$ be a probability law of the output profile
$q = (q_1, \dots, q_n)$, and let firm $i$ earn $\pi_i(x, q) = x(a - b(x + R_i)) - cx$ when it
produces $x$ and its rivals produce $R_i = \sum_{k \ne i} q_k$. Write $q^* = (a - c)/(b(n + 1))$ and
$Q = \sum_k q_k$. Assume that $\mathbb{E} q_i^2 < \infty$ and $\mathbb{E} R_i \le (a - c)/b$ for
each $i$, and that $\mu$ is a coarse correlated $\varepsilon$-equilibrium: for each firm $i$ and
every output $x \ge 0$, $\mathbb{E}\, \pi_i(x, q) \le \mathbb{E}\, \pi_i(q_i, q) + \varepsilon$. No
sign is assumed for the outputs $q_i$. Then the inequality above holds with $m_i = \mathbb{E} q_i$
and $M = \mathbb{E} Q$.

Source: derived here. -/
theorem variance_add_le (hb : 0 < b) [IsProbabilityMeasure μ] {ε : ℝ}
    (hL2 : ∀ j, MemLp (fun q : Fin n → ℝ => q j) 2 μ)
    (hriv : ∀ j, ∫ q, (∑ k, q k - q j) ∂μ ≤ (a - c) / b)
    (hcce : ∀ j x, 0 ≤ x → ∫ q, Cournot.profit a b c x (∑ k, q k - q j) ∂μ ≤
      ∫ q, Cournot.profit a b c (q j) (∑ k, q k - q j) ∂μ + ε) :
    b * ProbabilityTheory.variance (fun q => ∑ k, q k) μ +
        b / 4 * ∑ j, (∫ q, q j ∂μ - (a - c) / (b * (n + 1))) ^ 2 +
        b * (n + 2) / 4 * (∫ q, ∑ k, q k ∂μ - n * ((a - c) / (b * (n + 1)))) ^ 2 ≤ n * ε := by
  obtain ⟨hint, hQ2, hprod⟩ := integrable_of_memLp hL2
  have hQ : Integrable (fun q : Fin n → ℝ => ∑ k, q k) μ :=
    integrable_finsetSum _ fun k _ => hint k
  set m : Fin n → ℝ := fun j => ∫ q, q j ∂μ with hm
  have hM : ∫ q, ∑ k, q k ∂μ = ∑ k, m k := integral_finsetSum _ fun k _ => hint k
  -- the best deviation of each firm
  have hdev : ∀ j, (a - c - b * (∑ k, m k - m j)) ^ 2 / (4 * b) ≤
      (a - c) * m j - b * ∫ q, q j * ∑ k, q k ∂μ + ε := by
    intro j
    have hr := hriv j
    rw [integral_sub hQ (hint j), hM, le_div_iff₀ hb] at hr
    have hx : 0 ≤ (a - c - b * (∑ k, m k - m j)) / (2 * b) :=
      div_nonneg (by linarith) (by positivity)
    have h := hcce j _ hx
    rw [integral_profit_const hint, integral_profit_own hint hprod, hM] at h
    calc (a - c - b * (∑ k, m k - m j)) ^ 2 / (4 * b)
        = (a - c - b * (∑ k, m k - m j)) / (2 * b) *
            (a - c - b * ((a - c - b * (∑ k, m k - m j)) / (2 * b))) -
          b * ((a - c - b * (∑ k, m k - m j)) / (2 * b)) * (∑ k, m k - m j) := by
          field_simp; ring
      _ ≤ _ := h
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hdev j
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_integral_mul hprod] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hsq : b * ∫ q, (∑ k, q k) ^ 2 ∂μ =
      b * ProbabilityTheory.variance (fun q => ∑ k, q k) μ + b * (∑ k, m k) ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub hQ2, ← hM]
    simp only [Pi.pow_apply]
    ring
  have hid := sum_sq_identity (A := a - c) hb.ne' m
  rw [hM]
  linarith

-- With total output `n s` almost surely, the mean of `q j * Q` is `n s` times the mean of `q j`.
private theorem integral_mul_sum_eq {s : ℝ} (hQs : ∀ᵐ q ∂μ, ∑ k, q k = n * s) (j : Fin n) :
    ∫ q, q j * ∑ k, q k ∂μ = (∫ q, q j ∂μ) * (n * s) := by
  have hae : (fun q : Fin n → ℝ => q j * ∑ k, q k) =ᵐ[μ] fun q => q j * (n * s) :=
    hQs.mono fun q hq => by simp only [hq]
  rw [integral_congr_ae hae, integral_mul_const]

/-- **In the Cournot oligopoly with $n$ firms, price $a - bQ$ with $b > 0$ and unit cost $c \le a$,
a law of outputs $\ge 0$ with second moments is a coarse correlated equilibrium with
$\varepsilon = 0$ if and only if total output is $n q^*$ almost surely and every mean output is
$q^* = (a - c)/(b(n + 1))$.** Let $\mu$ be a probability law of the output profile
$q = (q_1, \dots, q_n)$, and let firm $i$ earn $\pi_i(x, q) = x(a - b(x + R_i)) - cx$ when it
produces $x$ and its rivals produce $R_i = \sum_{k \ne i} q_k$. Write $q^* = (a - c)/(b(n + 1))$ and
$Q = \sum_k q_k$. Assume that $q_i \ge 0$ almost surely and $\mathbb{E} q_i^2 < \infty$ for each
$i$. Then $\mu$ is a coarse correlated equilibrium,
$\mathbb{E}\, \pi_i(x, q) \le \mathbb{E}\, \pi_i(q_i, q)$ for each firm $i$ and every output
$x \ge 0$, if and only if $Q = n q^*$ almost surely and $\mathbb{E} q_i = q^*$ for each $i$.

Source: in substance, that the coarse correlated equilibria of Cournot competition with affine
prices and convex costs are essentially unique is in T. Harks and P. von Falkenhausen, *Robust
quantitative comparative statics for a multimarket paradox*, arXiv preprint (2013). Written here for
one market with constant unit costs, as a characterization by the total output and the mean outputs;
the proof is derived here. -/
theorem isCCE_iff (hb : 0 < b) (hca : c ≤ a) [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ q ∂μ, ∀ j, 0 ≤ q j) (hL2 : ∀ j, MemLp (fun q : Fin n → ℝ => q j) 2 μ) :
    (∀ j x, 0 ≤ x → ∫ q, Cournot.profit a b c x (∑ k, q k - q j) ∂μ ≤
        ∫ q, Cournot.profit a b c (q j) (∑ k, q k - q j) ∂μ) ↔
      (∀ᵐ q ∂μ, ∑ k, q k = n * ((a - c) / (b * (n + 1)))) ∧
        ∀ j, ∫ q, q j ∂μ = (a - c) / (b * (n + 1)) := by
  obtain ⟨hint, hQ2, hprod⟩ := integrable_of_memLp hL2
  have hQ : Integrable (fun q : Fin n → ℝ => ∑ k, q k) μ :=
    integrable_finsetSum _ fun k _ => hint k
  have hM : ∫ q, ∑ k, q k ∂μ = ∑ k, ∫ q, q k ∂μ := integral_finsetSum _ fun k _ => hint k
  set s := (a - c) / (b * (n + 1)) with hs
  have hA : a - c = b * (n + 1) * s := by rw [hs]; field_simp
  constructor
  · intro hcce
    -- deviating to `0` shows that each mean profit is nonnegative
    have h0 : ∀ j, 0 ≤ (a - c) * ∫ q, q j ∂μ - b * ∫ q, q j * ∑ k, q k ∂μ := fun j => by
      have h := hcce j 0 le_rfl
      rw [integral_profit_const hint, integral_profit_own hint hprod] at h
      linarith
    have hsum0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h0 j
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_integral_mul hprod,
      ← hM] at hsum0
    have hsq : ∫ q, (∑ k, q k) ^ 2 ∂μ =
        ProbabilityTheory.variance (fun q => ∑ k, q k) μ + (∫ q, ∑ k, q k ∂μ) ^ 2 := by
      rw [ProbabilityTheory.variance_eq_sub hQ2]
      simp only [Pi.pow_apply]
      ring
    have hvar := ProbabilityTheory.variance_nonneg (fun q : Fin n → ℝ => ∑ k, q k) μ
    have hm0 : ∀ j, 0 ≤ ∫ q, q j ∂μ := fun j => integral_nonneg_of_ae (hnn.mono fun q hq => hq j)
    have hM0 : 0 ≤ ∫ q, ∑ k, q k ∂μ := by
      rw [hM]; exact Finset.sum_nonneg fun j _ => hm0 j
    -- so the mean total output is at most `(a - c) / b`
    have hMle : ∫ q, ∑ k, q k ∂μ ≤ (a - c) / b := by
      rw [le_div_iff₀ hb]
      rcases hM0.lt_or_eq with hpos | hzero
      · have h1 : b * (∫ q, ∑ k, q k ∂μ) ^ 2 ≤ (a - c) * ∫ q, ∑ k, q k ∂μ := by
          nlinarith
        nlinarith
      · rw [← hzero]; linarith
    have hriv : ∀ j, ∫ q, (∑ k, q k - q j) ∂μ ≤ (a - c) / b := fun j => by
      rw [integral_sub hQ (hint j)]; linarith [hm0 j]
    have key := variance_add_le (ε := 0) hb hL2 hriv fun j x hx => by
      rw [add_zero]; exact hcce j x hx
    rw [mul_zero] at key
    have hd0 : 0 ≤ ∑ j, (∫ q, q j ∂μ - s) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have ht0 : 0 ≤ (∫ q, ∑ k, q k ∂μ - n * s) ^ 2 := sq_nonneg _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hVar : ProbabilityTheory.variance (fun q => ∑ k, q k) μ = 0 := by
      refine le_antisymm ?_ hvar
      by_contra hpos
      push Not at hpos
      have : 0 < b * ProbabilityTheory.variance (fun q => ∑ k, q k) μ := mul_pos hb hpos
      have : 0 ≤ b / 4 * ∑ j, (∫ q, q j ∂μ - s) ^ 2 := mul_nonneg (by positivity) hd0
      have : 0 ≤ b * (n + 2) / 4 * (∫ q, ∑ k, q k ∂μ - n * s) ^ 2 :=
        mul_nonneg (by positivity) ht0
      linarith
    have hd : ∑ j, (∫ q, q j ∂μ - s) ^ 2 = 0 := by
      refine le_antisymm ?_ hd0
      by_contra hpos
      push Not at hpos
      have : 0 < b / 4 * ∑ j, (∫ q, q j ∂μ - s) ^ 2 := mul_pos (by positivity) hpos
      have : 0 ≤ b * (n + 2) / 4 * (∫ q, ∑ k, q k ∂μ - n * s) ^ 2 :=
        mul_nonneg (by positivity) ht0
      rw [hVar, mul_zero] at key
      linarith
    have hms : ∀ j, ∫ q, q j ∂μ = s := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (∫ q, q j ∂μ - s)).1 hd j
        (Finset.mem_univ j)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    refine ⟨?_, hms⟩
    filter_upwards [ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hQ2 hVar] with q hq
    rw [hq, hM]
    simp [hms]
  · rintro ⟨hQs, hms⟩ j x hx
    rw [integral_profit_const hint, integral_profit_own hint hprod, integral_mul_sum_eq hQs,
      hms j]
    have hMs : ∫ q, ∑ k, q k ∂μ = n * s := by rw [integral_congr_ae hQs]; simp
    rw [hMs, hA]
    nlinarith [mul_nonneg hb.le (sq_nonneg (x - s))]

/-- **In the Cournot oligopoly with $n$ firms, price $a - bQ$ with $b > 0$ and unit cost $c \le a$,
every coarse correlated equilibrium with $\varepsilon = 0$ of outputs $\ge 0$ with second moments
has price $c + b q^*$ almost surely and mean profit $b q^{*2}$ for each firm, where
$q^* = (a - c)/(b(n + 1))$.** Let $\mu$ be a probability law of the output profile
$q = (q_1, \dots, q_n)$, and let firm $i$ earn $\pi_i(x, q) = x(a - b(x + R_i)) - cx$ when it
produces $x$ and its rivals produce $R_i = \sum_{k \ne i} q_k$. Write $q^* = (a - c)/(b(n + 1))$ and
$Q = \sum_k q_k$. Assume that $q_i \ge 0$ almost surely and $\mathbb{E} q_i^2 < \infty$ for each
$i$, and that $\mathbb{E}\, \pi_i(x, q) \le \mathbb{E}\, \pi_i(q_i, q)$ for each firm $i$ and every
output $x \ge 0$. Then $a - bQ = c + b q^*$ almost surely and
$\mathbb{E}\, \pi_i(q_i, q) = b q^{*2}$ for each $i$.

Source: derived here. -/
theorem price_eq_of_isCCE (hb : 0 < b) (hca : c ≤ a) [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ q ∂μ, ∀ j, 0 ≤ q j) (hL2 : ∀ j, MemLp (fun q : Fin n → ℝ => q j) 2 μ)
    (hcce : ∀ j x, 0 ≤ x → ∫ q, Cournot.profit a b c x (∑ k, q k - q j) ∂μ ≤
      ∫ q, Cournot.profit a b c (q j) (∑ k, q k - q j) ∂μ) :
    (∀ᵐ q ∂μ, a - b * ∑ k, q k = c + b * ((a - c) / (b * (n + 1)))) ∧
      ∀ j, ∫ q, Cournot.profit a b c (q j) (∑ k, q k - q j) ∂μ =
        b * ((a - c) / (b * (n + 1))) ^ 2 := by
  obtain ⟨hint, -, hprod⟩ := integrable_of_memLp hL2
  obtain ⟨hQs, hms⟩ := (isCCE_iff hb hca hnn hL2).1 hcce
  set s := (a - c) / (b * (n + 1)) with hs
  have hA : a - c = b * (n + 1) * s := by rw [hs]; field_simp
  refine ⟨hQs.mono fun q hq => ?_, fun j => ?_⟩
  · rw [hq]; linear_combination hA
  · rw [integral_profit_own hint hprod, integral_mul_sum_eq hQs, hms j]
    linear_combination s * hA

/-! ### Correlated equilibria -/

/-- **In the Cournot oligopoly with $n$ firms, price $a - bQ$ with $b > 0$ and unit cost $c \le a$,
in every correlated equilibrium of outputs $\ge 0$ with second moments each firm produces
$q^* = (a - c)/(b(n + 1))$ almost surely.** Let $\mu$ be a probability law of the output profile
$q = (q_1, \dots, q_n)$, and let firm $i$ earn $\pi_i(x, q) = x(a - b(x + R_i)) - cx$ when it
produces $x$ and its rivals produce $R_i = \sum_{k \ne i} q_k$. Write $q^* = (a - c)/(b(n + 1))$ and
$Q = \sum_k q_k$. Assume that $q_i \ge 0$ almost surely and $\mathbb{E} q_i^2 < \infty$ for each
$i$, and that $\mu$ is a correlated equilibrium: for each firm $i$ and every measurable
$\varphi : \mathbb{R} \to [0, \infty)$,
$\mathbb{E}\, \pi_i(\varphi(q_i), q) \le \mathbb{E}\, \pi_i(q_i, q)$, the integral of a profit that
is not integrable being read as $0$. Then $q_i = q^*$ almost surely for each $i$.

Source: in substance L. Liu, *Correlated equilibrium of Cournot oligopoly competition*, Journal of
Economic Theory 68 (1996), for the uniqueness of the correlated equilibrium of the linear Cournot
oligopoly. Derived here: the proof through coarse correlated equilibria and the deviation halfway to
$q^*$. Related: A. Neyman, *Correlated equilibrium and potential games*, International Journal of
Game Theory 26 (1997), for games with a concave potential. -/
theorem eq_of_isCorrelatedEq (hb : 0 < b) (hca : c ≤ a) [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ q ∂μ, ∀ j, 0 ≤ q j) (hL2 : ∀ j, MemLp (fun q : Fin n → ℝ => q j) 2 μ)
    (hce : ∀ j (φ : ℝ → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) →
      ∫ q, Cournot.profit a b c (φ (q j)) (∑ k, q k - q j) ∂μ ≤
        ∫ q, Cournot.profit a b c (q j) (∑ k, q k - q j) ∂μ) :
    ∀ j, ∀ᵐ q ∂μ, q j = (a - c) / (b * (n + 1)) := by
  obtain ⟨hint, -, -⟩ := integrable_of_memLp hL2
  obtain ⟨hQs, hms⟩ := (isCCE_iff hb hca hnn hL2).1 fun j x hx =>
    hce j (fun _ => x) measurable_const fun _ => hx
  set s := (a - c) / (b * (n + 1)) with hs
  have hA : a - c = b * (n + 1) * s := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
  intro j
  -- the firm moves halfway from its recommended output to `s`
  let φ : ℝ → ℝ := fun x => (max x 0 + s) / 2
  have hφm : Measurable φ := ((measurable_id.max measurable_const).add measurable_const).div_const 2
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => div_nonneg (add_nonneg (le_max_right _ _) hs0) zero_le_two
  have h := hce j φ hφm hφ0
  have hdev : (fun q : Fin n → ℝ => Cournot.profit a b c (φ (q j)) (∑ k, q k - q j)) =ᵐ[μ]
      fun q => b * s * q j + b / 4 * (q j - s) ^ 2 := by
    filter_upwards [hQs, hnn] with q hq hq0
    simp only [φ, max_eq_left (hq0 j), Cournot.profit, hq]
    linear_combination (q j + s) / 2 * hA
  have hown : (fun q : Fin n → ℝ => Cournot.profit a b c (q j) (∑ k, q k - q j)) =ᵐ[μ]
      fun q => b * s * q j := by
    filter_upwards [hQs] with q hq
    simp only [Cournot.profit, hq]
    linear_combination q j * hA
  have hsq : Integrable (fun q : Fin n → ℝ => (q j - s) ^ 2) μ := by
    have hm : MemLp (fun q : Fin n → ℝ => q j - s) 2 μ := (hL2 j).sub (memLp_const s)
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm
  rw [integral_congr_ae hdev, integral_congr_ae hown,
    integral_add ((hint j).const_mul _) (hsq.const_mul _), integral_const_mul] at h
  have hz : ∫ q, (q j - s) ^ 2 ∂μ = 0 := by
    have h1 : ∫ q, b / 4 * (q j - s) ^ 2 ∂μ ≤ 0 := by linarith
    rw [integral_const_mul] at h1
    have h2 : ∫ q, (q j - s) ^ 2 ∂μ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have : 0 < b / 4 * ∫ q, (q j - s) ^ 2 ∂μ := mul_pos (by positivity) hpos
      linarith
    exact le_antisymm h2 (integral_nonneg fun q => sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) hsq] at hz
  filter_upwards [hz] with q hq
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hq)

/-! ### Learners -/

/-- **In $T \ge 1$ rounds of the Cournot oligopoly with $n$ firms, price $a - bQ$ with $b > 0$ and
unit cost $c \le a$, if all outputs are $\ge 0$ and every firm has external regret at most $0$
against every fixed output $x \ge 0$, total output is $n q^*$ in every round and each average output
is $q^* = (a - c)/(b(n + 1))$.** Let firm $i$ earn $\pi_i(x, q) = x(a - b(x + R_i)) - cx$ when it
produces $x$ and its rivals produce $R_i = \sum_{k \ne i} q_k$. Let $T \ge 1$ rounds be played with
output profiles $q(t)$, all outputs $\ge 0$. The external regret of firm $i$ against an output $x$
is $\sum_t \pi_i(x, q(t)) - \sum_t \pi_i(q_i(t), q(t))$. If it is at most $0$ for each firm $i$ and
every $x \ge 0$, then $\sum_k q_k(t) = n q^*$ for each $t$ and $\frac{1}{T} \sum_t q_i(t) = q^*$ for
each $i$.

Source: derived here, from the characterization of coarse correlated equilibria applied to the
empirical law of the rounds. -/
theorem learners (hb : 0 < b) (hca : c ≤ a) {T : ℕ} [NeZero T] {play : Fin T → Fin n → ℝ}
    (hnn : ∀ t j, 0 ≤ play t j)
    (hreg : ∀ j x, 0 ≤ x → ∑ t, Cournot.profit a b c x (∑ k, play t k - play t j) -
      ∑ t, Cournot.profit a b c (play t j) (∑ k, play t k - play t j) ≤ 0) :
    (∀ t, ∑ k, play t k = n * ((a - c) / (b * (n + 1)))) ∧
      ∀ j, (∑ t, play t j) / T = (a - c) / (b * (n + 1)) := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  set μ : Measure (Fin n → ℝ) := ∑ t, (T : ℝ≥0∞)⁻¹ • Measure.dirac (play t) with hμ
  have hTinv : (T : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp [NeZero.ne T])
  have hintμ : ∀ f : (Fin n → ℝ) → ℝ, Integrable f μ := fun f =>
    integrable_finsetSum_measure.2 fun t _ => (integrable_dirac (by simp)).smul_measure hTinv
  have hav : ∀ f : (Fin n → ℝ) → ℝ, ∫ q, f q ∂μ = (∑ t, f (play t)) / T := by
    intro f
    rw [hμ, integral_finsetSum_measure fun t _ =>
      (integrable_dirac (by simp)).smul_measure hTinv]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul]
    rw [← Finset.mul_sum, inv_mul_eq_div]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [hμ, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp [NeZero.ne T]) (by simp)
  -- a set of measure zero contains no round
  have hnull : ∀ S : Set (Fin n → ℝ), μ S = 0 → ∀ t, play t ∉ S := by
    intro S hS t ht
    simp only [hμ, FunLike.coe_sum, Finset.sum_apply, smul_apply, Measure.dirac_apply] at hS
    have := (Finset.sum_eq_zero_iff.1 hS) t (Finset.mem_univ t)
    rw [Set.indicator_of_mem ht, Pi.one_apply, smul_eq_mul, mul_one] at this
    exact (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top T)) this
  have hnnμ : ∀ᵐ q ∂μ, ∀ j, 0 ≤ q j := by
    rw [ae_iff]
    simp only [hμ, FunLike.coe_sum, Finset.sum_apply, smul_apply, Measure.dirac_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Set.indicator_of_notMem, smul_zero]
    simp only [Set.mem_ofPred_eq, not_forall, not_le, not_exists, not_lt]
    exact hnn t
  have hL2 : ∀ j, MemLp (fun q : Fin n → ℝ => q j) 2 μ := fun j =>
    (memLp_two_iff_integrable_sq (measurable_pi_apply j).aestronglyMeasurable).2 (hintμ _)
  have hcce : ∀ j x, 0 ≤ x → ∫ q, Cournot.profit a b c x (∑ k, q k - q j) ∂μ ≤
      ∫ q, Cournot.profit a b c (q j) (∑ k, q k - q j) ∂μ := fun j x hx => by
    rw [hav, hav]
    exact div_le_div_of_nonneg_right (by linarith [hreg j x hx]) hT.le
  obtain ⟨hQs, hms⟩ := (isCCE_iff hb hca hnnμ hL2).1 hcce
  refine ⟨fun t => ?_, fun j => by rw [← hms j, hav]⟩
  rw [ae_iff] at hQs
  by_contra hne
  exact hnull _ hQs t hne

end Domains.Economics.CournotLearners
