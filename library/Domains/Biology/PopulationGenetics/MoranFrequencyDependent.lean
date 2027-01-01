/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Moran
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixation probability in a frequency-dependent Moran process

A birth–death chain on `{0, 1, …, N}` moves from `i` up to `i + 1` with probability `α i`, down
to `i - 1` with probability `β i`, and stays at `i` otherwise; with `α` and `β` positive at the
interior states and `0` at the endpoints, `0` and `N` absorb. With `γ i = β i / α i`, the
probability that the chain started at `1` reaches `N` is
`1 / (1 + ∑_{k=1}^{N-1} ∏_{i=1}^{k} γ i)`, and the probabilities `x i` of reaching `N` from `i`
satisfy `x (i + 1) - x i = γ i (x i - x (i - 1))`, with `x 0 = 0` and `x N = 1`.

In the Moran process with `N` individuals, of which `i` are mutants with fitness `f i` and the
others residents with fitness `g i`, one individual is chosen to reproduce with probability
proportional to its fitness and one individual, chosen uniformly, dies and is replaced by the
offspring. The number of mutants is then the birth–death chain with the step probabilities
`upProb N f g` and `downProb N f g`, whose ratio is `γ i = g i / f i`. For constant fitnesses
`f i = r` and `g i = 1` they are the step probabilities `moranUp r N` and `moranDown r N` of the
Moran process with mutant relative fitness `r`, and the formula gives its fixation probability
`moranFixation r N 1` from one mutant.

## Main results

* `fixation_product_formula`: the product formula for the birth–death chain, the recurrence of
  the fixation probabilities, the step probabilities and the fixation probability of the
  frequency-dependent Moran process, and the case of constant fitnesses.

## Implementation notes

* The chain is `Matrix.of (MathlibExt.Probability.BirthDeathChain.prob α β N)`, and the
  probability of reaching `N` from `i` is the limit of the `n`-step transition probability
  `Pⁿ(i, N)`, which `BirthDeathChain.tendsto_pow_apply_last` computes; since `N` absorbs, it is
  the probability of being absorbed at `N`.
* `upProb` and `downProb` are given by their formulas; both vanish at `0` and at `N`, whatever
  the fitnesses there. For constant fitnesses the chain is the Moran chain `moranProb r N`
  (`prob_const_eq_moranProb`).

## References

* M. A. Nowak, A. Sasaki, C. Taylor and D. Fudenberg, *Emergence of cooperation and evolutionary
  stability in finite populations*, Nature 428 (2004), 646–650,
  https://doi.org/10.1038/nature02414, which the page cites. It was not read for this
  formalization, whose statements and proofs are derived here.
-/

open Filter Finset
open scoped Topology

namespace Domains.Biology.PopulationGenetics.MoranFrequencyDependent

open MathlibExt.Probability MathlibExt.Biology.PopulationGenetics.Moran

@[expose] public section

/-- **Up-step probability of the frequency-dependent Moran process.** In the Moran process with
$N$ individuals, $i$ of them mutants with fitness $f_i$ and the others residents with fitness
$g_i$, a parent chosen proportionally to fitness replaces a uniformly chosen individual with its
offspring, and the probability that one step raises the number of mutants is
$\alpha_i = \frac{i f_i}{i f_i + (N - i) g_i} \cdot \frac{N - i}{N}$.

Here $N$ and $i$ are any natural numbers and $f$ and $g$ any real functions, with real
subtraction ($N - i < 0$ when $i > N$) and division by $0$ read as $0$. Allowing this is introduced
here; the page's setting, $N \ge 1$ and $f_i > 0$, $g_i > 0$ for $1 \le i < N$, is the intended
one.

Source: as defined on the repository page `frequency-dependent-moran-fixation-product-formu.md` in
the folder `moran-model/` of `graph/roadmap/Biology/population-genetics/`, which credits
[M. A. Nowak, A. Sasaki, C. Taylor and D. Fudenberg, *Emergence of cooperation and evolutionary
stability in finite populations*][nowak2004emergence] (not read; unverified). -/
noncomputable def upProb (N : ℕ) (f g : ℕ → ℝ) (i : ℕ) : ℝ :=
  i * f i / (i * f i + (N - i) * g i) * ((N - i) / N)

/-- **Down-step probability of the frequency-dependent Moran process.** In the Moran process with
$N$ individuals, $i$ of them mutants with fitness $f_i$ and the others residents with fitness
$g_i$, the probability that one step lowers the number of mutants is
$\beta_i = \frac{(N - i) g_i}{i f_i + (N - i) g_i} \cdot \frac{i}{N}$.

Here $N$ and $i$ are any natural numbers and $f$ and $g$ any real functions, with real
subtraction ($N - i < 0$ when $i > N$) and division by $0$ read as $0$. Allowing this is introduced
here; the page's setting, $N \ge 1$ and $f_i > 0$, $g_i > 0$ for $1 \le i < N$, is the intended
one.

Source: as defined on the repository page `frequency-dependent-moran-fixation-product-formu.md` in
the folder `moran-model/` of `graph/roadmap/Biology/population-genetics/`, which credits
[M. A. Nowak, A. Sasaki, C. Taylor and D. Fudenberg, *Emergence of cooperation and evolutionary
stability in finite populations*][nowak2004emergence] (not read; unverified). -/
noncomputable def downProb (N : ℕ) (f g : ℕ → ℝ) (i : ℕ) : ℝ :=
  (N - i) * g i / (i * f i + (N - i) * g i) * (i / N)

-- No step adds a mutant to a population without one.
theorem upProb_zero (N : ℕ) (f g : ℕ → ℝ) : upProb N f g 0 = 0 := by
  simp [upProb]

-- No step adds a mutant to a population of mutants only.
theorem upProb_self (N : ℕ) (f g : ℕ → ℝ) : upProb N f g N = 0 := by
  simp [upProb]

-- No step removes a mutant from a population without one.
theorem downProb_zero (N : ℕ) (f g : ℕ → ℝ) : downProb N f g 0 = 0 := by
  simp [downProb]

-- No step removes a resident from a population of mutants only.
theorem downProb_self (N : ℕ) (f g : ℕ → ℝ) : downProb N f g N = 0 := by
  simp [downProb]

-- At an interior state, with positive fitnesses, both step probabilities are positive, their
-- sum is at most `1`, and their ratio is `g i / f i`.
theorem upProb_downProb_of_interior {N : ℕ} {f g : ℕ → ℝ} {i : ℕ} (hi : 1 ≤ i) (hiN : i < N)
    (hf : 0 < f i) (hg : 0 < g i) :
    0 < upProb N f g i ∧ 0 < downProb N f g i ∧ upProb N f g i + downProb N f g i ≤ 1 ∧
      downProb N f g i / upProb N f g i = g i / f i := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hiN' : (i : ℝ) < N := by exact_mod_cast hiN
  have hNi : (0 : ℝ) < N - i := by linarith
  have hN : (0 : ℝ) < N := by linarith
  have hD : 0 < (i : ℝ) * f i + (N - i) * g i := by positivity
  refine ⟨by unfold upProb; positivity, by unfold downProb; positivity, ?_, ?_⟩
  · unfold upProb downProb
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_le_one (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (i : ℝ)) hf.le, mul_nonneg (sq_nonneg ((N : ℝ) - i)) hg.le]
  · unfold upProb downProb
    field_simp

-- For constant fitnesses `r` and `1`, the step probabilities are those of the Moran process
-- with mutant relative fitness `r`.
theorem upProb_const (N : ℕ) (r : ℝ) (i : ℕ) :
    upProb N (fun _ => r) (fun _ => 1) i = moranUp r N i := by
  unfold upProb moranUp
  rw [mul_one, mul_comm (i : ℝ) r]

theorem downProb_const (N : ℕ) (r : ℝ) (i : ℕ) :
    downProb N (fun _ => r) (fun _ => 1) i = moranDown r N i := by
  unfold downProb moranDown
  rw [mul_one, mul_comm (i : ℝ) r]

-- For constant fitnesses `r` and `1`, the chain is the Moran chain with mutant relative
-- fitness `r`.
theorem prob_const_eq_moranProb (N : ℕ) (r : ℝ) :
    BirthDeathChain.prob (upProb N (fun _ => r) (fun _ => 1))
      (downProb N (fun _ => r) (fun _ => 1)) N = moranProb r N := by
  funext i j
  simp only [BirthDeathChain.prob, moranProb, upProb_const, downProb_const]

-- The ratio products of a birth–death chain, `ρ k = ∏_{i=1}^{k} b i / a i`.
private theorem rho_eq (a b : ℕ → ℝ) (k : ℕ) :
    BirthDeathChain.rho a b k = ∏ i ∈ Icc 1 k, b i / a i := by
  induction k with
  | zero => rw [Finset.Icc_eq_empty (by norm_num), prod_empty, BirthDeathChain.rho_zero]
  | succ k ih => rw [BirthDeathChain.rho_succ, ih, prod_Icc_succ_top (by omega)]

-- The scale function at `N ≥ 1`, `S N = 1 + ∑_{k=1}^{N-1} ∏_{i=1}^{k} b i / a i`.
private theorem scale_eq (a b : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    BirthDeathChain.scale a b N = 1 + ∑ k ∈ Icc 1 (N - 1), ∏ i ∈ Icc 1 k, b i / a i := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction M with
  | zero =>
    rw [zero_add, BirthDeathChain.scale_one, Nat.sub_self, Finset.Icc_eq_empty (by norm_num),
      sum_empty, add_zero]
  | succ M ih =>
    rw [BirthDeathChain.scale_succ, ih, rho_eq, Nat.add_sub_cancel, Nat.add_sub_cancel,
      sum_Icc_succ_top (by omega)]
    ring

-- The exit probabilities of the chain, from `BirthDeathChain.tendsto_pow_apply_last`.
private theorem tendsto_chain {N : ℕ} (hN : 1 ≤ N) {a b : ℕ → ℝ}
    (hab : ∀ i, 1 ≤ i → i < N → 0 < a i ∧ 0 < b i ∧ a i + b i ≤ 1)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (haN : a N = 0) (hbN : b N = 0) (i : Fin (N + 1)) :
    Tendsto (fun n => (Matrix.of (BirthDeathChain.prob a b N) ^ n) i (Fin.last N)) atTop
      (𝓝 (BirthDeathChain.scale a b i / BirthDeathChain.scale a b N)) := by
  have hle : ∀ i ≤ N, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [ha0, hb0]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simp [haN, hbN]
    obtain ⟨h1, h2, h3⟩ := hab i hi0 hlt
    exact ⟨h1.le, h2.le, h3⟩
  exact BirthDeathChain.tendsto_pow_apply_last (by omega) hle
    (fun m h1 h2 => ⟨(hab m h1 h2).1, (hab m h1 h2).2.1⟩) ha0 hb0 haN hbN i

-- Statements 1 and 2 of `fixation_product_formula`: the product formula and the recurrence for a
-- birth–death chain.
theorem general_fixation {N : ℕ} (hN : 1 ≤ N) {α β : ℕ → ℝ}
    (hαβ : ∀ i, 1 ≤ i → i < N → 0 < α i ∧ 0 < β i ∧ α i + β i ≤ 1)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) (hαN : α N = 0) (hβN : β N = 0) :
    Tendsto (fun n => (Matrix.of (BirthDeathChain.prob α β N) ^ n) ⟨1, by omega⟩ (Fin.last N))
        atTop (𝓝 (1 / (1 + ∑ k ∈ Icc 1 (N - 1), ∏ i ∈ Icc 1 k, β i / α i))) ∧
      ∃ x : ℕ → ℝ,
        (∀ i (hi : i ≤ N), Tendsto (fun n => (Matrix.of (BirthDeathChain.prob α β N) ^ n)
          ⟨i, Nat.lt_succ_of_le hi⟩ (Fin.last N)) atTop (𝓝 (x i))) ∧
        x 0 = 0 ∧ x N = 1 ∧
        ∀ i, 1 ≤ i → i < N → x (i + 1) - x i = β i / α i * (x i - x (i - 1)) := by
  have hS : 0 < BirthDeathChain.scale α β N :=
    BirthDeathChain.scale_pos (fun m h1 h2 => ⟨(hαβ m h1 h2).1, (hαβ m h1 h2).2.1⟩)
      (by omega) le_rfl
  refine ⟨?_, fun i => BirthDeathChain.scale α β i / BirthDeathChain.scale α β N,
    fun i hi => tendsto_chain hN hαβ hα0 hβ0 hαN hβN ⟨i, Nat.lt_succ_of_le hi⟩, ?_, ?_, ?_⟩
  · have h := tendsto_chain hN hαβ hα0 hβ0 hαN hβN ⟨1, by omega⟩
    rwa [show ((⟨1, by omega⟩ : Fin (N + 1)) : ℕ) = 1 from rfl, BirthDeathChain.scale_one,
      scale_eq α β hN] at h
  · simp [BirthDeathChain.scale_zero]
  · exact div_self hS.ne'
  · intro i hi _
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [BirthDeathChain.scale_succ α β (j + 1), BirthDeathChain.scale_succ α β j,
      BirthDeathChain.rho_succ α β j]
    ring

-- Statement 3 of `fixation_product_formula`: the frequency-dependent Moran process.
theorem moran_fixation {N : ℕ} (hN : 1 ≤ N) {f g : ℕ → ℝ}
    (hfg : ∀ i, 1 ≤ i → i < N → 0 < f i ∧ 0 < g i) :
    (∀ i, 1 ≤ i → i < N → 0 < upProb N f g i ∧ 0 < downProb N f g i ∧
        upProb N f g i + downProb N f g i ≤ 1 ∧ downProb N f g i / upProb N f g i = g i / f i) ∧
      Tendsto (fun n => (Matrix.of (BirthDeathChain.prob (upProb N f g) (downProb N f g) N) ^ n)
          ⟨1, by omega⟩ (Fin.last N)) atTop
        (𝓝 (1 / (1 + ∑ k ∈ Icc 1 (N - 1), ∏ i ∈ Icc 1 k, g i / f i))) := by
  have hint : ∀ i, 1 ≤ i → i < N → 0 < upProb N f g i ∧ 0 < downProb N f g i ∧
      upProb N f g i + downProb N f g i ≤ 1 ∧ downProb N f g i / upProb N f g i = g i / f i :=
    fun i h1 h2 => upProb_downProb_of_interior h1 h2 (hfg i h1 h2).1 (hfg i h1 h2).2
  refine ⟨hint, ?_⟩
  have h := (general_fixation hN (fun i h1 h2 => ⟨(hint i h1 h2).1, (hint i h1 h2).2.1,
    (hint i h1 h2).2.2.1⟩) (upProb_zero N f g) (downProb_zero N f g) (upProb_self N f g)
    (downProb_self N f g)).1
  have hsum : ∑ k ∈ Icc 1 (N - 1), ∏ i ∈ Icc 1 k, downProb N f g i / upProb N f g i =
      ∑ k ∈ Icc 1 (N - 1), ∏ i ∈ Icc 1 k, g i / f i := by
    refine sum_congr rfl fun k hk => prod_congr rfl fun i hi => ?_
    rw [mem_Icc] at hk hi
    exact (hint i hi.1 (by omega)).2.2.2
  rwa [hsum] at h

-- For constant fitnesses `r` and `1` the product formula gives the Moran fixation probability
-- from one mutant.
theorem const_fixation {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    1 / (1 + ∑ k ∈ Icc 1 (N - 1), ∏ _i ∈ Icc 1 k, 1 / r) = moranFixation r N 1 := by
  have hsum : 1 + ∑ k ∈ Icc 1 (N - 1), ∏ _i ∈ Icc 1 k, 1 / r = ∑ k ∈ range N, r⁻¹ ^ k := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel, sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun k _ => ?_
    rw [prod_const, Nat.card_Icc, one_div, add_comm 1 k, Nat.add_sub_cancel]
  rw [hsum, moranFixation]
  split_ifs with h1
  · subst h1
    simp
  · have hq : r⁻¹ ≠ 1 := by
      intro h
      exact h1 (inv_eq_one.mp h)
    have hqN : r⁻¹ ^ N ≠ 1 := by
      rw [Ne, pow_eq_one_iff_of_nonneg (inv_nonneg.mpr hr.le) (by omega)]
      exact hq
    rw [geom_sum_eq hq, pow_one, one_div_div, ← neg_div_neg_eq, neg_sub, neg_sub]


/-- **Product formula for fixation in a frequency-dependent Moran process.** Let $N \ge 1$.

1. Let $\alpha_0, \dots, \alpha_N$ and $\beta_0, \dots, \beta_N$ be real numbers with
   $\alpha_i > 0$, $\beta_i > 0$ and $\alpha_i + \beta_i \le 1$ for $1 \le i \le N - 1$ and
   $\alpha_0 = \beta_0 = \alpha_N = \beta_N = 0$, and let $P$ be the transition matrix of the
   birth–death chain on $\{0, 1, \dots, N\}$ that moves from $i$ to $i + 1$ with probability
   $\alpha_i$, to $i - 1$ with probability $\beta_i$, and stays at $i$ otherwise, so that $0$
   and $N$ absorb. With $\gamma_i = \beta_i / \alpha_i$, the probability that the chain started
   at $1$ reaches $N$, the limit of $P^n(1, N)$ as $n \to \infty$, is
   $\rho = 1 / \bigl(1 + \sum_{k=1}^{N-1} \prod_{i=1}^{k} \gamma_i\bigr)$.
2. For every state $i$ the probability $x_i = \lim_{n \to \infty} P^n(i, N)$ that the chain
   started at $i$ reaches $N$ exists, $x_0 = 0$, $x_N = 1$, and
   $x_{i+1} - x_i = \gamma_i (x_i - x_{i-1})$ for $1 \le i \le N - 1$.
3. Let $f_i > 0$ and $g_i > 0$ for $1 \le i \le N - 1$ be the fitnesses of a mutant and of a
   resident when $i$ of the $N$ individuals are mutants, and let
   $\alpha_i = \frac{i f_i}{i f_i + (N - i) g_i} \cdot \frac{N - i}{N}$ and
   $\beta_i = \frac{(N - i) g_i}{i f_i + (N - i) g_i} \cdot \frac{i}{N}$ for
   $1 \le i \le N - 1$, and $\alpha_0 = \beta_0 = \alpha_N = \beta_N = 0$: the probabilities
   that one step of the Moran process, in which an individual chosen with probability
   proportional to its fitness reproduces and an individual chosen uniformly at random dies,
   raises and lowers the number of mutants. Then $\alpha_i > 0$, $\beta_i > 0$,
   $\alpha_i + \beta_i \le 1$ and $\gamma_i = g_i / f_i$ for $1 \le i \le N - 1$, and the
   probability that a single mutant reaches fixation, the limit of $P^n(1, N)$ for the chain of
   these $\alpha_i$ and $\beta_i$, is
   $1 / \bigl(1 + \sum_{k=1}^{N-1} \prod_{i=1}^{k} g_i / f_i\bigr)$.
4. For constant fitnesses $f_i = r > 0$ and $g_i = 1$, these $\alpha_i$ and $\beta_i$ are the
   step probabilities $\frac{r i}{r i + N - i} \cdot \frac{N - i}{N}$ and
   $\frac{N - i}{r i + N - i} \cdot \frac{i}{N}$ of the Moran process with mutant relative
   fitness $r$, and the probability that a single mutant reaches fixation is the Moran fixation
   probability $\varphi_1$ from one mutant, which is $(1 - 1/r)/(1 - r^{-N})$ for $r \ne 1$ and
   $1/N$ for $r = 1$.

Source: derived here. The page cites M. A. Nowak, A. Sasaki, C. Taylor and D. Fudenberg,
*Emergence of cooperation and evolutionary stability in finite populations*, Nature 428 (2004)
646–650, https://doi.org/10.1038/nature02414, which was not read for this formalization. -/
theorem fixation_product_formula {N : ℕ} (hN : 1 ≤ N) :
    (∀ α β : ℕ → ℝ, (∀ i, 1 ≤ i → i < N → 0 < α i ∧ 0 < β i ∧ α i + β i ≤ 1) →
      α 0 = 0 → β 0 = 0 → α N = 0 → β N = 0 →
      Tendsto (fun n => (Matrix.of (BirthDeathChain.prob α β N) ^ n) ⟨1, by omega⟩ (Fin.last N))
          atTop (𝓝 (1 / (1 + ∑ k ∈ Icc 1 (N - 1), ∏ i ∈ Icc 1 k, β i / α i))) ∧
        ∃ x : ℕ → ℝ,
          (∀ i (hi : i ≤ N), Tendsto (fun n => (Matrix.of (BirthDeathChain.prob α β N) ^ n)
            ⟨i, Nat.lt_succ_of_le hi⟩ (Fin.last N)) atTop (𝓝 (x i))) ∧
          x 0 = 0 ∧ x N = 1 ∧
          ∀ i, 1 ≤ i → i < N → x (i + 1) - x i = β i / α i * (x i - x (i - 1))) ∧
    (∀ f g : ℕ → ℝ, (∀ i, 1 ≤ i → i < N → 0 < f i ∧ 0 < g i) →
      (∀ i, 1 ≤ i → i < N → 0 < upProb N f g i ∧ 0 < downProb N f g i ∧
          upProb N f g i + downProb N f g i ≤ 1 ∧
          downProb N f g i / upProb N f g i = g i / f i) ∧
      Tendsto (fun n => (Matrix.of (BirthDeathChain.prob (upProb N f g) (downProb N f g) N) ^ n)
          ⟨1, by omega⟩ (Fin.last N)) atTop
        (𝓝 (1 / (1 + ∑ k ∈ Icc 1 (N - 1), ∏ i ∈ Icc 1 k, g i / f i)))) ∧
    ∀ r : ℝ, 0 < r →
      (∀ i, upProb N (fun _ => r) (fun _ => 1) i = moranUp r N i ∧
        downProb N (fun _ => r) (fun _ => 1) i = moranDown r N i) ∧
      Tendsto (fun n => (Matrix.of (BirthDeathChain.prob (upProb N (fun _ => r) (fun _ => 1))
          (downProb N (fun _ => r) (fun _ => 1)) N) ^ n) ⟨1, by omega⟩ (Fin.last N)) atTop
        (𝓝 (moranFixation r N 1)) ∧
      (r ≠ 1 → moranFixation r N 1 = (1 - 1 / r) / (1 - 1 / r ^ N)) ∧
      (r = 1 → moranFixation r N 1 = 1 / N) := by
  refine ⟨fun α β hαβ hα0 hβ0 hαN hβN => general_fixation hN hαβ hα0 hβ0 hαN hβN,
    fun f g hfg => moran_fixation hN hfg,
    fun r hr => ⟨fun i => ⟨upProb_const N r i, downProb_const N r i⟩, ?_, fun h1 => ?_,
      fun h1 => ?_⟩⟩
  · have h := (moran_fixation hN (f := fun _ => r) (g := fun _ => 1)
      (fun _ _ _ => ⟨hr, one_pos⟩)).2
    beta_reduce at h
    rwa [const_fixation hN hr] at h
  · rw [moranFixation, ite_eq_right h1, pow_one, inv_pow, one_div, one_div]
  · rw [moranFixation, ite_eq_left h1, Nat.cast_one]

end

end Domains.Biology.PopulationGenetics.MoranFrequencyDependent
