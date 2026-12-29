/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OddsRatio
public import MathlibExt.InformationTheory.LogSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field

/-!
# A reward for the format of an answer

A model gets a reward when its answer is right and an extra reward when the answer has the required
format. Does the second reward help or harm the first?

Answers form a finite set with a reference law $\mu$ and two features, $c$ (the answer is right) and
$f$ (it has the format), with values in $\{0, 1\}$; $m_{ij}$ is the reference mass of the answers
with $c = i$ and $f = j$. For real numbers $a$, $b$ the tilted law $\pi_{a,b}$ is proportional to
$\mu(y) e^{a c(y) + b f(y)}$; a reward for the format is $b > 0$, and a larger $b$ is a larger
reward.

* `cellMass`, `tilt`, `rightShare`: the cell masses, the tilted law, and the probability of a right
  answer computed from the four masses.
* `cellMass_tilt`: the masses of $\pi_{a,b}$ are $m_{ij} e^{ai + bj}/Z$, so $m_{11} m_{00} - m_{10}
  m_{01}$ keeps its sign and the odds ratio does not change, with division by zero read as zero.
* `rightShare_lt_iff`: for nonnegative masses and $b < b'$ of any sign, the probability of a right
  answer is larger with $b'$, equal or smaller exactly when $m_{11} m_{00} - m_{10} m_{01}$ is
  positive, zero or negative.
* `tendsto_rightShare`: for nonnegative masses with $m_{01} + m_{11} > 0$, as $b \to \infty$ it
  tends to $e^a m_{11}/(m_{01} + e^a m_{11})$.
* `binary_le_kl`: for a set $E$ with $0 < \mu(E) < 1$, a law $p$ vanishing where $\mu$ does, with
  share $s = p(E)$, has divergence at least the binary divergence $d(s, \mu(E))$, with equality
  exactly when $p$ is proportional to $\mu$ on $E$ and on its complement.
* `binary_attained`: for $0 < \mu(E) < 1$ and every $t \in [0,1]$ this bound is attained, for $0 < t
  < 1$ by a tilt with reward $\lambda 1_E$.
* `binary_lt_kl_tilt`: with $E$ the answers that are right and formatted, the tilt by $a c + b f$
  pays strictly more than $d(s, \mu(E))$ when a nonzero reward acts on a cell of positive mass
  outside $E$ and the cells $(1, 1)$ and $(0, 0)$ have positive mass.

**Reading.** With both columns of positive mass, increasing the format reward raises the probability
of a right answer exactly when formatted answers are right more often in the reference, and lowers
it exactly when $m_{11} m_{00} < m_{10} m_{01}$. When $m_{11} m_{00} = m_{10} m_{01}$ that
probability is unchanged. If no unformatted answer is right ($m_{10} = 0$) while $m_{11}$ and
$m_{00}$ are positive, a larger format reward raises it. In the example $m_{11} = 1/10$ and $3/10$
for the three other cells, with $a = 0$, the probability of a right answer is $2/5$ without a format
reward, $5/14$ for $e^b = 2$, and tends to $1/4$. For $0<\mu(E)<1$ and a target share $0<s<1$ on the
right and formatted cell $E$, a suitable reward $\lambda 1_E$ attains divergence $d(s,\mu(E))$.
Under the hypotheses of `binary_lt_kl_tilt`, the tilt by $a c + b f$ costs strictly more than $d(s,
\mu(E))$ at its own share $s$ on $E$. Not claimed: training dynamics, learned rewards or a learned
model of the format, more than two features, how the reference changes.

## References

* K. P. Mainali and E. Slud, *CooccurrenceAffinity: An R package for computing a novel metric of
  affinity in co-occurrence data that corrects for pervasive errors in traditional indices*, PLOS
  ONE 20(1) (2025), e0316650, section *The parameter* (not read; unverified).
* A. Agresti, *Categorical Data Analysis*, 2nd ed., Wiley (2002), Section 8.1 (not read;
  unverified).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024, Theorem 2.17, (2.28), and Corollary 2.19, pp. 34–35, §14.3, Theorem 14.8, p. 282, and
  Proposition 15.14, (15.33), p. 308 (not read; unverified).
-/

@[expose] public section

open Real Filter Topology

namespace Cslib.MachineLearning.RewardForTheFormat

variable {Y : Type*} [Fintype Y]

/-- **Mass of a cell.** For a finite set $Y$, real weights $w$ on $Y$, two features
$c, f : Y \to \{0, 1\}$ and $i, j \in \{0, 1\}$, the mass of the cell $(i, j)$ is the sum of $w(y)$
over the $y$ with $c(y) = i$ and $f(y) = j$.

Source: the cells for binary data are those of a two-way contingency table: A. Agresti, *Categorical
Data Analysis*, 2nd ed., Wiley (2002) (not read; unverified). Introduced here as notation for sums
of arbitrary real weights. -/
noncomputable def cellMass (w : Y → ℝ) (c f : Y → Fin 2) (i j : Fin 2) : ℝ :=
  ∑ y with c y = i ∧ f y = j, w y

/-- **Tilted weights.** For a finite set $Y$, real weights $\mu$ on $Y$, two features
$c, f : Y \to \{0, 1\}$ and real numbers $a$, $b$, the tilted weight of $y$ is

$$\frac{\mu(y)\, e^{a c(y) + b f(y)}}{\sum_{z \in Y} \mu(z)\, e^{a c(z) + b f(z)}},$$

read as $0$ when the denominator is $0$. When $\mu$ is a law, these are the weights of the law
$\pi_{a,b}$ obtained by tilting $\mu$ by the reward $a c + b f$.

Source: for a reference law this is exponential tilting, here with two binary features. For positive
cells the induced table is a row and column rescaling as in log-linear models: A. Agresti,
*Categorical Data Analysis*, 2nd ed., Wiley (2002), Section 8.1 (not read; unverified). Introduced
here as notation allowing arbitrary real weights and a zero denominator. -/
noncomputable def tilt (μ : Y → ℝ) (c f : Y → Fin 2) (a b : ℝ) (y : Y) : ℝ :=
  μ y * exp (a * (c y : ℕ) + b * (f y : ℕ)) /
    ∑ z, μ z * exp (a * (c z : ℕ) + b * (f z : ℕ))

/-- **Share of right answers from the four masses.** For real numbers $m_{ij}$, $i, j \in \{0, 1\}$,
and real numbers $a$, $b$, this is the number

$$\frac{m_{10} e^{a} + m_{11} e^{a+b}}{m_{00} + m_{01} e^{b} + m_{10} e^{a} + m_{11} e^{a+b}},$$

read as $0$ when the denominator is $0$. When the $m_{ij}$ are the cell masses of a law $\mu$ for
the features $c$ and $f$, it is the probability of $c = 1$ under the tilted law $\pi_{a,b}$.

Source: introduced here. -/
noncomputable def rightShare (m : Fin 2 → Fin 2 → ℝ) (a b : ℝ) : ℝ :=
  (m 1 0 * exp a + m 1 1 * exp (a + b)) /
    (m 0 0 + m 0 1 * exp b + m 1 0 * exp a + m 1 1 * exp (a + b))

-- A sum over all answers, split by the values of the two features.
private theorem sum_eq_sum_cells (g : Y → ℝ) (c f : Y → Fin 2) :
    ∑ y, g y = ∑ i, ∑ j, ∑ y with c y = i ∧ f y = j, g y := by
  rw [← Finset.sum_fiberwise Finset.univ (fun y ↦ (c y, f y)) g, Fintype.sum_prod_type]
  simp only [Prod.mk.injEq]

/-- **Under the tilt of a law by $a c + b f$, the mass of the cell $(i, j)$ is
$m_{ij} e^{ai + bj}/Z$ with $Z > 0$, the cross difference $m_{11} m_{00} - m_{10} m_{01}$ is
multiplied by $e^{a+b}/Z^2$ and keeps its sign, the odds ratio does not change, and the probability
of $c = 1$ is the share of right answers computed from the four masses.** Let $Y$ be a finite set of
answers, $\mu$ a law on $Y$ (nonnegative weights of total $1$) and $c, f : Y \to \{0, 1\}$ two
features, $c(y) = 1$ when the answer $y$ is right and $f(y) = 1$ when it has the required format;
let $m_{ij}$ be the mass of the cell $(i, j)$, the total weight of the answers with $c = i$ and
$f = j$. For real numbers $a$ and $b$ let $\pi_{a,b}(y) = \mu(y) e^{a c(y) + b f(y)}/Z$ with
$Z = \sum_{z} \mu(z) e^{a c(z) + b f(z)}$. Let $m'_{ij}$ be the masses of the cells under
$\pi_{a,b}$, and let the odds ratio of a table be $m_{11} m_{00}/(m_{10} m_{01})$, read as $0$ when
$m_{10} m_{01} = 0$. Then:

1. $Z = \sum_{i, j} m_{ij} e^{ai + bj} > 0$;
2. $m'_{ij} = m_{ij} e^{ai + bj}/Z$ for all $i, j$;
3. $m'_{11} m'_{00} - m'_{10} m'_{01} = (e^{a+b}/Z^2)(m_{11} m_{00} - m_{10} m_{01})$;
4. $m'_{11} m'_{00} - m'_{10} m'_{01} > 0$ exactly when $m_{11} m_{00} - m_{10} m_{01} > 0$;
5. $m'_{11} m'_{00} - m'_{10} m'_{01} = 0$ exactly when $m_{11} m_{00} - m_{10} m_{01} = 0$;
6. the odds ratio of the $m'_{ij}$ equals that of the $m_{ij}$;
7. the probability of $c = 1$ under $\pi_{a,b}$ is
   $(m_{10} e^{a} + m_{11} e^{a+b})/(m_{00} + m_{01} e^{b} + m_{10} e^{a} + m_{11} e^{a+b})$.

Source: derived here, except that for positive masses item 6, in logarithms, is a case of the
identity between the log odds ratio and the interaction terms of a log-linear model, with the
interaction terms $\log m_{ij}$, the row effects $a i$, the column effects $b j$ and the constant
$-\log Z$: K. P. Mainali and E. Slud, *CooccurrenceAffinity: An R package for computing a novel
metric of affinity in co-occurrence data that corrects for pervasive errors in traditional indices*,
PLOS ONE 20(1) (2025), e0316650, section *The parameter*, which relates the log odds ratio (1) to
the row-column interaction parameter of log-linear models on a $2 \times 2$ table (not read;
unverified); A. Agresti, *Categorical Data Analysis*, 2nd ed., Wiley (2002), Section 8.1 (not read;
unverified). -/
theorem cellMass_tilt (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) (c f : Y → Fin 2)
    (a b : ℝ) :
    let m := cellMass μ c f
    let m' := cellMass (tilt μ c f a b) c f
    let Z := ∑ i, ∑ j, m i j * exp (a * (i : ℕ) + b * (j : ℕ))
    0 < Z ∧ (∀ i j, m' i j = m i j * exp (a * (i : ℕ) + b * (j : ℕ)) / Z) ∧
      m' 1 1 * m' 0 0 - m' 1 0 * m' 0 1 =
        exp (a + b) / Z ^ 2 * (m 1 1 * m 0 0 - m 1 0 * m 0 1) ∧
      (0 < m' 1 1 * m' 0 0 - m' 1 0 * m' 0 1 ↔ 0 < m 1 1 * m 0 0 - m 1 0 * m 0 1) ∧
      (m' 1 1 * m' 0 0 - m' 1 0 * m' 0 1 = 0 ↔ m 1 1 * m 0 0 - m 1 0 * m 0 1 = 0) ∧
      ProbabilityTheory.oddsRatio m' = ProbabilityTheory.oddsRatio m ∧
      ∑ y with c y = 1, tilt μ c f a b y = rightShare m a b := by
  intro m m' Z
  set S := ∑ z, μ z * exp (a * (c z : ℕ) + b * (f z : ℕ)) with hS
  -- The tilted mass of a cell before normalization.
  have hcell : ∀ i j, ∑ y with c y = i ∧ f y = j, μ y * exp (a * (c y : ℕ) + b * (f y : ℕ)) =
      m i j * exp (a * (i : ℕ) + b * (j : ℕ)) := by
    intro i j
    rw [show m i j = cellMass μ c f i j from rfl, cellMass, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_filter] at hy
    rw [hy.2.1, hy.2.2]
  have hSZ : S = Z := by
    rw [hS, sum_eq_sum_cells _ c f]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcell i j
  have hSpos : 0 < S := by
    obtain ⟨y, hy⟩ : ∃ y, 0 < μ y := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos (fun y (_ : y ∈ Finset.univ) ↦ h y)
      linarith
    exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (hμ z) (exp_pos _).le)
      ⟨y, Finset.mem_univ _, mul_pos hy (exp_pos _)⟩
  have hZpos : 0 < Z := hSZ ▸ hSpos
  have hm' : ∀ i j, m' i j = m i j * exp (a * (i : ℕ) + b * (j : ℕ)) / Z := by
    intro i j
    change cellMass (tilt μ c f a b) c f i j = _
    rw [cellMass]
    simp only [tilt]
    rw [← hS, ← Finset.sum_div, hcell, hSZ]
  have hK : 0 < exp (a + b) / Z ^ 2 := by positivity
  have hcross : m' 1 1 * m' 0 0 - m' 1 0 * m' 0 1 =
      exp (a + b) / Z ^ 2 * (m 1 1 * m 0 0 - m 1 0 * m 0 1) := by
    rw [hm', hm', hm', hm']
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      add_zero, zero_add, exp_zero, exp_add]
    field_simp
  have hOR : ProbabilityTheory.oddsRatio m' = ProbabilityTheory.oddsRatio m := by
    have h : m' = fun (i j : Fin 2) ↦ (exp (a * (i : ℕ)) / Z) * m i j * exp (b * (j : ℕ)) := by
      funext i j
      rw [hm', exp_add]
      ring
    rw [h]
    exact ProbabilityTheory.oddsRatio_row_col_scale m _ _
      (fun i ↦ (div_pos (exp_pos _) hZpos).ne') (fun j ↦ (exp_pos _).ne')
  have hright : ∑ y with c y = 1, tilt μ c f a b y = rightShare m a b := by
    have hsplit : ∑ y with c y = 1, tilt μ c f a b y = m' 1 0 + m' 1 1 := by
      rw [← Finset.sum_fiberwise (Finset.univ.filter fun y ↦ c y = 1) f, Fin.sum_univ_two]
      simp only [Finset.filter_filter]
      rfl
    have hZ : Z = m 0 0 + m 0 1 * exp b + m 1 0 * exp a + m 1 1 * exp (a + b) := by
      simp only [Z, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        mul_zero, mul_one, add_zero, zero_add, exp_zero]
      ring
    rw [hsplit, hm', hm', rightShare, ← hZ]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      add_zero]
    ring
  refine ⟨hZpos, hm', hcross, ?_, ?_, hOR, hright⟩
  · rw [hcross, mul_pos_iff_of_pos_left hK]
  · rw [hcross, mul_eq_zero, or_iff_right hK.ne']

/-- **For nonnegative masses $m_{ij}$ and $b < b'$, the share of right answers with $b'$ is larger
than with $b$, equal, or smaller exactly when $m_{11} m_{00} - m_{10} m_{01}$ is positive, zero or
negative; it is larger when $m_{10} = 0$, $m_{11} > 0$ and $m_{00} > 0$; and when both columns have
positive mass the sign is positive exactly when
$m_{10}/(m_{00} + m_{10}) < m_{11}/(m_{01} + m_{11})$.** Let $m_{ij} \ge 0$ for $i, j \in \{0, 1\}$,
$a$ a real number, and $R(b)$ the share of right answers
$(m_{10} e^{a} + m_{11} e^{a+b})/(m_{00} + m_{01} e^{b} + m_{10} e^{a} + m_{11} e^{a+b})$, read as
$0$ when the denominator is $0$. Let $b < b'$ be real numbers of any sign. Then:

1. $R(b) < R(b')$ exactly when $m_{10} m_{01} < m_{11} m_{00}$;
2. $R(b) = R(b')$ exactly when $m_{11} m_{00} = m_{10} m_{01}$;
3. $R(b') < R(b)$ exactly when $m_{11} m_{00} < m_{10} m_{01}$;
4. if $m_{10} = 0$, $m_{11} > 0$ and $m_{00} > 0$, then $R(b) < R(b')$;
5. if $m_{01} + m_{11} > 0$ and $m_{00} + m_{10} > 0$, then $m_{10} m_{01} < m_{11} m_{00}$ exactly
   when $m_{10}/(m_{00} + m_{10}) < m_{11}/(m_{01} + m_{11})$.

When the $m_{ij}$ are the cell masses of a law, $R(b)$ is the probability of a right answer under
the tilt by $ac+bf$, where $c$ and $f$ are the row and column indicators. When both columns have
positive mass, the quotients in item 5 are the conditional probabilities of a right answer in the
two reference columns.

Source: for positive cells, item 5 is the comparison of the two conditional proportions by the odds
ratio: A. Agresti, *Categorical Data Analysis*, 2nd ed., Wiley (2002) (not read; unverified).
Derived here: items 1 to 4 and the extension of item 5 to positive column totals with zero cells
allowed, with their proofs. -/
theorem rightShare_lt_iff (m : Fin 2 → Fin 2 → ℝ) (hm : ∀ i j, 0 ≤ m i j) (a : ℝ) {b b' : ℝ}
    (hbb : b < b') :
    (rightShare m a b < rightShare m a b' ↔ m 1 0 * m 0 1 < m 1 1 * m 0 0) ∧
      (rightShare m a b = rightShare m a b' ↔ m 1 1 * m 0 0 = m 1 0 * m 0 1) ∧
      (rightShare m a b' < rightShare m a b ↔ m 1 1 * m 0 0 < m 1 0 * m 0 1) ∧
      (m 1 0 = 0 → 0 < m 1 1 → 0 < m 0 0 → rightShare m a b < rightShare m a b') ∧
      (0 < m 0 1 + m 1 1 → 0 < m 0 0 + m 1 0 →
        (m 1 0 * m 0 1 < m 1 1 * m 0 0 ↔ m 1 0 / (m 0 0 + m 1 0) < m 1 1 / (m 0 1 + m 1 1))) := by
  have hlast : 0 < m 0 1 + m 1 1 → 0 < m 0 0 + m 1 0 →
      (m 1 0 * m 0 1 < m 1 1 * m 0 0 ↔ m 1 0 / (m 0 0 + m 1 0) < m 1 1 / (m 0 1 + m 1 1)) := by
    intro h1 h0
    rw [div_lt_div_iff₀ h0 h1]
    constructor <;> intro h <;> nlinarith
  by_cases hT : m 0 0 + m 0 1 + m 1 0 + m 1 1 = 0
  · -- An empty table: both shares are `0` and both products are `0`.
    have h00 : m 0 0 = 0 := by linarith [hm 0 0, hm 0 1, hm 1 0, hm 1 1]
    have h01 : m 0 1 = 0 := by linarith [hm 0 0, hm 0 1, hm 1 0, hm 1 1]
    have h10 : m 1 0 = 0 := by linarith [hm 0 0, hm 0 1, hm 1 0, hm 1 1]
    have h11 : m 1 1 = 0 := by linarith [hm 0 0, hm 0 1, hm 1 0, hm 1 1]
    simp only [rightShare, h00, h01, h10, h11, zero_mul, add_zero, zero_div, mul_zero,
      lt_irrefl, iff_self, true_and]
    simp
  -- The denominators are positive.
  have hT' : 0 < m 0 0 + m 0 1 + m 1 0 + m 1 1 :=
    lt_of_le_of_ne (by linarith [hm 0 0, hm 0 1, hm 1 0, hm 1 1]) (Ne.symm hT)
  have hD : ∀ x : ℝ, 0 < m 0 0 + m 0 1 * exp x + m 1 0 * exp a + m 1 1 * exp (a + x) := by
    intro x
    have e1 := exp_pos x
    have e2 := exp_pos a
    have e3 := exp_pos (a + x)
    rcases (show 0 < m 0 0 ∨ 0 < m 0 1 ∨ 0 < m 1 0 ∨ 0 < m 1 1 by
      by_contra h
      push Not at h
      linarith) with h | h | h | h
    · nlinarith [mul_nonneg (hm 0 1) e1.le, mul_nonneg (hm 1 0) e2.le,
        mul_nonneg (hm 1 1) e3.le]
    · nlinarith [mul_pos h e1, mul_nonneg (hm 1 0) e2.le, mul_nonneg (hm 1 1) e3.le, hm 0 0]
    · nlinarith [mul_nonneg (hm 0 1) e1.le, mul_pos h e2, mul_nonneg (hm 1 1) e3.le, hm 0 0]
    · nlinarith [mul_nonneg (hm 0 1) e1.le, mul_nonneg (hm 1 0) e2.le, mul_pos h e3, hm 0 0]
  -- The difference of the two shares.
  set K := exp a * (exp b' - exp b) /
    ((m 0 0 + m 0 1 * exp b + m 1 0 * exp a + m 1 1 * exp (a + b)) *
      (m 0 0 + m 0 1 * exp b' + m 1 0 * exp a + m 1 1 * exp (a + b'))) with hK
  have hKpos : 0 < K :=
    div_pos (mul_pos (exp_pos a) (sub_pos.2 (exp_lt_exp.2 hbb))) (mul_pos (hD b) (hD b'))
  have hdiff : rightShare m a b' - rightShare m a b =
      K * (m 1 1 * m 0 0 - m 1 0 * m 0 1) := by
    rw [hK, rightShare, rightShare, div_sub_div _ _ (hD b').ne' (hD b).ne', exp_add, exp_add]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, hlast⟩
  · rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hKpos, sub_pos]
  · rw [eq_comm, ← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hKpos.ne', sub_eq_zero]
  · rw [← sub_neg, hdiff, mul_neg_iff, sub_neg, sub_pos]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (not_lt.2 hKpos.le)
    · intro h
      exact Or.inl ⟨hKpos, h⟩
  · intro h10 h11 h00
    rw [← sub_pos, hdiff, h10]
    rw [zero_mul, sub_zero]
    exact mul_pos hKpos (mul_pos h11 h00)

/-- **For nonnegative masses $m_{ij}$ with $m_{01} + m_{11} > 0$, the share of right answers tends
to $e^a m_{11}/(m_{01} + e^a m_{11})$ as $b$ tends to infinity.** Let $m_{ij} \ge 0$ for
$i, j \in \{0, 1\}$ with $m_{01} + m_{11} > 0$, $a$ a real number, and
$R(b) = (m_{10} e^{a} + m_{11} e^{a+b})/(m_{00} + m_{01} e^{b} + m_{10} e^{a} + m_{11} e^{a+b})$.
Then $R(b) \to e^a m_{11}/(m_{01} + e^a m_{11})$ as $b \to \infty$.

Source: derived here. -/
theorem tendsto_rightShare (m : Fin 2 → Fin 2 → ℝ) (hm : ∀ i j, 0 ≤ m i j)
    (h : 0 < m 0 1 + m 1 1) (a : ℝ) :
    Tendsto (fun b ↦ rightShare m a b) atTop
      (𝓝 (exp a * m 1 1 / (m 0 1 + exp a * m 1 1))) := by
  -- Divide the numerator and the denominator by `exp b`.
  have hform : ∀ b, rightShare m a b =
      (m 1 0 * exp a * exp (-b) + exp a * m 1 1) /
        (m 0 0 * exp (-b) + m 0 1 + m 1 0 * exp a * exp (-b) + exp a * m 1 1) := by
    intro b
    have hb : exp (-b) * exp b = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [rightShare, ← mul_div_mul_right _ _ (exp_pos (-b)).ne', exp_add]
    congr 1
    · linear_combination (m 1 1 * exp a) * hb
    · linear_combination (m 0 1 + m 1 1 * exp a) * hb
  have hE : Tendsto (fun b : ℝ ↦ exp (-b)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have hden : 0 < m 0 1 + exp a * m 1 1 := by
    rcases (show 0 < m 0 1 ∨ 0 < m 1 1 by
      by_contra h'
      push Not at h'
      linarith) with h' | h'
    · nlinarith [mul_nonneg (exp_pos a).le (hm 1 1)]
    · nlinarith [mul_pos (exp_pos a) h', hm 0 1]
  have hnum : Tendsto (fun b ↦ m 1 0 * exp a * exp (-b) + exp a * m 1 1) atTop
      (𝓝 (m 1 0 * exp a * 0 + exp a * m 1 1)) :=
    (tendsto_const_nhds.mul hE).add tendsto_const_nhds
  have hden' : Tendsto (fun b ↦ m 0 0 * exp (-b) + m 0 1 + m 1 0 * exp a * exp (-b) +
      exp a * m 1 1) atTop (𝓝 (m 0 0 * 0 + m 0 1 + m 1 0 * exp a * 0 + exp a * m 1 1)) :=
    (((tendsto_const_nhds.mul hE).add tendsto_const_nhds).add
      (tendsto_const_nhds.mul hE)).add tendsto_const_nhds
  have hlim := hnum.div hden' (by simp only [mul_zero, zero_add, add_zero]; exact hden.ne')
  simp only [mul_zero, zero_add, add_zero] at hlim
  exact hlim.congr fun b ↦ (hform b).symm

/-! ### Divergence for a given share -/

-- Equality in the log-sum inequality, for positive second weights on a nonempty set.
private theorem logSum_eq_iff {ι : Type*} (T : Finset ι) (p q : ι → ℝ) (hp : ∀ i ∈ T, 0 ≤ p i)
    (hq : ∀ i ∈ T, 0 < q i) (hT : T.Nonempty) :
    (∑ i ∈ T, p i) * log ((∑ i ∈ T, p i) / ∑ i ∈ T, q i) = ∑ i ∈ T, p i * log (p i / q i) ↔
      ∀ i ∈ T, p i * ∑ j ∈ T, q j = (∑ j ∈ T, p j) * q i := by
  have hQ : 0 < ∑ i ∈ T, q i := Finset.sum_pos hq hT
  set P := ∑ i ∈ T, p i with hP
  set Q := ∑ i ∈ T, q i with hQdef
  have hJ := strictConvexOn_mul_log.map_sum_eq_iff (t := T) (w := fun i ↦ q i / Q)
    (p := fun i ↦ p i / q i) (fun i hi ↦ div_pos (hq i hi) hQ)
    (by rw [← Finset.sum_div, div_self hQ.ne'])
    (fun i hi ↦ Set.mem_Ici.2 (div_nonneg (hp i hi) (hq i hi).le))
  have h1 : ∑ i ∈ T, (q i / Q) • (p i / q i) = P / Q := by
    rw [hP, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := (hq i hi).ne'
    rw [smul_eq_mul]
    field_simp
  have h2 : ∑ i ∈ T, (q i / Q) • (p i / q i * log (p i / q i)) =
      (∑ i ∈ T, p i * log (p i / q i)) / Q := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := (hq i hi).ne'
    rw [smul_eq_mul]
    field_simp
  simp only [h1, h2] at hJ
  have hL : P * log (P / Q) = ∑ i ∈ T, p i * log (p i / q i) ↔
      P / Q * log (P / Q) = (∑ i ∈ T, p i * log (p i / q i)) / Q := by
    rw [div_mul_eq_mul_div, div_left_inj₀ hQ.ne']
  rw [hL, hJ]
  refine forall₂_congr fun i hi ↦ ?_
  rw [div_eq_div_iff (hq i hi).ne' hQ.ne']

omit [Fintype Y] in
-- The log-sum inequality on a set of answers with its equality case, allowing zero weights
-- where the second law has none.
private theorem logSum_part (T : Finset Y) (p μ : Y → ℝ) (hp : ∀ y, 0 ≤ p y)
    (hμ : ∀ y, 0 ≤ μ y) (hac : ∀ y, μ y = 0 → p y = 0) (hm : 0 < ∑ y ∈ T, μ y) :
    (∑ y ∈ T, p y) * log ((∑ y ∈ T, p y) / ∑ y ∈ T, μ y) ≤ ∑ y ∈ T, p y * log (p y / μ y) ∧
      ((∑ y ∈ T, p y) * log ((∑ y ∈ T, p y) / ∑ y ∈ T, μ y) =
          ∑ y ∈ T, p y * log (p y / μ y) ↔
        ∀ y ∈ T, p y * ∑ z ∈ T, μ z = (∑ z ∈ T, p z) * μ y) := by
  classical
  set T' := T.filter (fun y ↦ 0 < μ y) with hT'
  have hpos : ∀ y, μ y ≠ 0 → 0 < μ y := fun y h ↦ lt_of_le_of_ne (hμ y) (Ne.symm h)
  have sp : ∑ y ∈ T', p y = ∑ y ∈ T, p y :=
    Finset.sum_filter_of_ne fun y _ h ↦ hpos y fun h0 ↦ h (hac y h0)
  have sμ : ∑ y ∈ T', μ y = ∑ y ∈ T, μ y := Finset.sum_filter_of_ne fun y _ h ↦ hpos y h
  have sk : ∑ y ∈ T', p y * log (p y / μ y) = ∑ y ∈ T, p y * log (p y / μ y) :=
    Finset.sum_filter_of_ne fun y _ h ↦ hpos y fun h0 ↦ h (by rw [hac y h0, zero_mul])
  have hq : ∀ y ∈ T', 0 < μ y := fun y hy ↦ (Finset.mem_filter.1 hy).2
  have hne : T'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [← sμ, h, Finset.sum_empty] at hm
    exact lt_irrefl 0 hm
  have hineq := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div T' p μ (fun y _ ↦ hp y) hq
  have heq := logSum_eq_iff T' p μ (fun y _ ↦ hp y) hq hne
  rw [sp, sμ, sk] at hineq heq
  refine ⟨hineq, heq.trans ⟨fun h y hy ↦ ?_, fun h y hy ↦ h y (Finset.mem_filter.1 hy).1⟩⟩
  by_cases hy0 : μ y = 0
  · rw [hy0, hac y hy0]
    ring
  · exact h y (Finset.mem_filter.2 ⟨hy, hpos y hy0⟩)

variable [DecidableEq Y]

omit [DecidableEq Y] in
/-- **For laws $p$ and $\mu$ on a finite set, with $p(y) = 0$ wherever $\mu(y) = 0$, and a set $E$
with $0 < \mu(E) < 1$, the divergence $\sum_y p(y) \log(p(y)/\mu(y))$ is at least the binary
divergence $d(p(E), \mu(E))$, with equality exactly when $p$ is proportional to $\mu$ on $E$ and on
its complement.** Let $Y$ be a finite set, $p$ and $\mu$ laws on $Y$ (nonnegative weights of total
$1$) with $p(y) = 0$ whenever $\mu(y) = 0$, and $E \subseteq Y$ with $0 < m < 1$, where
$m = \mu(E)$; let $s = p(E)$. The divergence is $\sum_{y \in Y} p(y) \log(p(y)/\mu(y))$, a term with
$p(y) = 0$ being $0$ (this covers $\mu(y) = 0$). The binary divergence is
$d(s, m) = s \log(s/m) + (1 - s) \log((1 - s)/(1 - m))$; the hypothesis $0 < m < 1$ makes both
denominators positive, and for $s = 0$ or $s = 1$ the vanishing term is read with
$0 \cdot \log 0 = 0$. Then:

1. $d(s, m) \le \sum_{y} p(y) \log(p(y)/\mu(y))$;
2. equality holds exactly when $p(y) m = s \mu(y)$ for every $y \in E$ and
   $p(y)(1 - m) = (1 - s) \mu(y)$ for every $y \notin E$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024 (not read; unverified). Item 1 is their Corollary 2.19, p. 35, for the indicator of
$E$, and the case of the deterministic test $1_E$ of their weak converse for binary testing, §14.3,
Theorem 14.8, p. 282, with the binary divergence of (2.6) (not read; unverified). Item 2 is the
equality case of their data-processing inequality for the relative entropy, Theorem 2.17, (2.28),
pp. 34–35, for the indicator of $E$: equality holds exactly when the conditional divergence given
the indicator vanishes, that is, when $p$ is proportional to $\mu$ on $E$ and off $E$ (not read;
unverified). The proof here goes through the log-sum inequality on the two parts. -/
theorem binary_le_kl (p μ : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hμ : ∀ y, 0 ≤ μ y)
    (hp1 : ∑ y, p y = 1) (hμ1 : ∑ y, μ y = 1) (hac : ∀ y, μ y = 0 → p y = 0) (E : Finset Y)
    (hm0 : 0 < ∑ y ∈ E, μ y) (hm1 : ∑ y ∈ E, μ y < 1) :
    let m := ∑ y ∈ E, μ y
    let s := ∑ y ∈ E, p y
    s * log (s / m) + (1 - s) * log ((1 - s) / (1 - m)) ≤ ∑ y, p y * log (p y / μ y) ∧
      (s * log (s / m) + (1 - s) * log ((1 - s) / (1 - m)) = ∑ y, p y * log (p y / μ y) ↔
        (∀ y ∈ E, p y * m = s * μ y) ∧ ∀ y ∉ E, p y * (1 - m) = (1 - s) * μ y) := by
  classical
  dsimp only
  have hcμ : ∑ y ∈ Eᶜ, μ y = 1 - ∑ y ∈ E, μ y := by
    rw [← hμ1, ← Finset.sum_add_sum_compl E μ]
    ring
  have hcp : ∑ y ∈ Eᶜ, p y = 1 - ∑ y ∈ E, p y := by
    rw [← hp1, ← Finset.sum_add_sum_compl E p]
    ring
  rw [← Finset.sum_add_sum_compl E (fun y ↦ p y * log (p y / μ y))]
  obtain ⟨h1, e1⟩ := logSum_part E p μ hp hμ hac hm0
  obtain ⟨h2, e2⟩ := logSum_part Eᶜ p μ hp hμ hac (by rw [hcμ]; linarith)
  rw [hcμ, hcp] at h2 e2
  refine ⟨add_le_add h1 h2, ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩⟩
  · have ea := e1.1 (by linarith)
    have eb := e2.1 (by linarith)
    exact ⟨ea, fun y hy ↦ eb y (Finset.mem_compl.2 hy)⟩
  · have ea := e1.2 ha
    have eb := e2.2 fun y hy ↦ hb y (Finset.mem_compl.1 hy)
    linarith

/-- **For a law $\mu$ on a finite set, a set $E$ with $0 < m = \mu(E) < 1$ and $0 \le t \le 1$, the
law equal to $\mu$ times $t/m$ on $E$ and to $\mu$ times $(1 - t)/(1 - m)$ off $E$ has share $t$ on
$E$ and divergence $d(t, m)$, and for $0 < t < 1$ it is the tilt of $\mu$ by the reward $\lambda
1_E$ with $\lambda = \log(t(1 - m)/((1 - t) m))$.** Let $Y$ be a finite set, $\mu$ a law on $Y$, $E
\subseteq Y$ with $0 < m < 1$, where $m = \mu(E)$, and $0 \le t \le 1$. Let $p(y) = \mu(y)\, t/m$
for $y \in E$ and $p(y) = \mu(y)(1 - t)/(1 - m)$ for $y \notin E$. Let
$d(t,m)=t\log(t/m)+(1-t)\log((1-t)/(1-m))$, taking terms of zero weight as zero in both divergences.
Then:

1. $p(y) \ge 0$ for every $y$, $\sum_y p(y) = 1$ and $p(E) = t$;
2. $\sum_y p(y) \log(p(y)/\mu(y)) = d(t, m)$;
3. if $0 < t < 1$ and $\lambda = \log(t(1 - m)/((1 - t) m))$, then
   $p(y) = \mu(y) e^{\lambda 1_E(y)} / \sum_z \mu(z) e^{\lambda 1_E(z)}$ for every $y$, where $1_E$
   is the indicator of $E$.

Source: derived here, except that item 3, for $0 < t < 1$, is a case of the minimality of
exponential tilts, by which the tilt of $\mu$ by a multiple of $1_E$ with share $t$ on $E$ is the
law of least divergence from $\mu$ among the laws with that share: Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, author edition of August 16, 2024, Proposition 15.14,
(15.33), p. 308, with the function $1_E$ (not read; unverified). Derived here, with their proofs:
items 1 and 2 and the value of $\lambda$. -/
theorem binary_attained (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) (E : Finset Y)
    (hm0 : 0 < ∑ y ∈ E, μ y) (hm1 : ∑ y ∈ E, μ y < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let m := ∑ y ∈ E, μ y
    let p := fun y ↦ μ y * (if y ∈ E then t / m else (1 - t) / (1 - m))
    (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1 ∧ ∑ y ∈ E, p y = t ∧
      ∑ y, p y * log (p y / μ y) = t * log (t / m) + (1 - t) * log ((1 - t) / (1 - m)) ∧
      (0 < t → t < 1 → let lam := log (t * (1 - m) / ((1 - t) * m))
        ∀ y, p y = μ y * exp (if y ∈ E then lam else 0) /
          ∑ z, μ z * exp (if z ∈ E then lam else 0)) := by
  intro m p
  have hmd : m = ∑ y ∈ E, μ y := rfl
  have hm0' : 0 < m := hm0
  have hm1' : 0 < 1 - m := by linarith
  have hcμ : ∑ y ∈ Eᶜ, μ y = 1 - m := by
    rw [← hμ1, ← Finset.sum_add_sum_compl E μ]
    ring
  have hpn : ∀ y, 0 ≤ p y := fun y ↦ by
    simp only [p]
    split_ifs
    · exact mul_nonneg (hμ y) (div_nonneg ht0 hm0.le)
    · exact mul_nonneg (hμ y) (div_nonneg (by linarith) hm1'.le)
  have hpE : ∀ y ∈ E, p y = μ y * (t / m) := fun y hy ↦ by simp only [p, hy, ↓reduceIte]
  have hpEc : ∀ y ∈ Eᶜ, p y = μ y * ((1 - t) / (1 - m)) := fun y hy ↦ by
    simp only [p, Finset.mem_compl.1 hy, ↓reduceIte]
  have hE : ∑ y ∈ E, p y = t := by
    rw [Finset.sum_congr rfl hpE, ← Finset.sum_mul, ← hmd]
    field_simp
  have hEc : ∑ y ∈ Eᶜ, p y = 1 - t := by
    rw [Finset.sum_congr rfl hpEc, ← Finset.sum_mul, hcμ]
    field_simp
  have hsum : ∑ y, p y = 1 := by
    rw [← Finset.sum_add_sum_compl E p, hE, hEc]
    ring
  have hac : ∀ y, μ y = 0 → p y = 0 := fun y h ↦ by simp only [p, h, zero_mul]
  have hkl := (binary_le_kl p μ hpn hμ hsum hμ1 hac E hm0 hm1).2
  rw [hE, ← hmd] at hkl
  have hKL := hkl.2 ⟨fun y hy ↦ by
      rw [hpE y hy]
      field_simp, fun y hy ↦ by
      rw [hpEc y (Finset.mem_compl.2 hy)]
      field_simp⟩
  refine ⟨hpn, hsum, hE, hKL.symm, fun ht0' ht1' ↦ ?_⟩
  intro lam y
  have ht1'' : 0 < 1 - t := by linarith
  have hlam : exp lam = t * (1 - m) / ((1 - t) * m) := exp_log (by positivity)
  have hZ : ∑ z, μ z * exp (if z ∈ E then lam else 0) = (1 - m) / (1 - t) := by
    have hzE : ∀ z ∈ E, μ z * exp (if z ∈ E then lam else 0) = μ z * exp lam :=
      fun z hz ↦ by simp only [hz, ↓reduceIte]
    have hzEc : ∀ z ∈ Eᶜ, μ z * exp (if z ∈ E then lam else 0) = μ z * exp 0 :=
      fun z hz ↦ by simp only [Finset.mem_compl.1 hz, ↓reduceIte]
    rw [← Finset.sum_add_sum_compl E, Finset.sum_congr rfl hzE, Finset.sum_congr rfl hzEc,
      ← Finset.sum_mul, ← Finset.sum_mul, ← hmd, hcμ, hlam, exp_zero]
    field_simp
    ring
  rw [hZ]
  simp only [p]
  split_ifs
  · rw [hlam]
    field_simp
  · rw [exp_zero]
    field_simp

omit [DecidableEq Y] in
/-- **For binary features $c,f$ of a finite law $\mu$ with cell masses $m_{ij}=\mu(c=i,f=j)$,
suppose $m_{11},m_{00}>0$ and either $(a\ne 0$ and $m_{10}>0)$ or $(b\ne 0$ and $m_{01}>0)$. The KL
divergence of the tilt by $ac+bf$ from $\mu$ strictly exceeds the binary KL divergence of the tilted
mass of cell $(1,1)$ from $m_{11}$.** Let $Y$ be a finite set of answers, $\mu$ a law on $Y$
(nonnegative weights of total $1$) and $c, f : Y \to \{0, 1\}$ two features, $c(y) = 1$ when the
answer $y$ is right and $f(y) = 1$ when it has the required format; let $m_{ij}$ be the mass of the
cell $(i, j)$, the total weight of the answers with $c = i$ and $f = j$. For real numbers $a$ and
$b$ let $\pi_{a,b}(y) = \mu(y) e^{a c(y) + b f(y)}/Z$ with $Z = \sum_{z} \mu(z) e^{a c(z) + b
f(z)}$. Let $E$ be the set of answers with $c = f = 1$, $m = \mu(E) = m_{11}$ and $s =
\pi_{a,b}(E)$. Write $d(s,m)=s\log(s/m)+(1-s)\log((1-s)/(1-m))$, taking terms of zero weight as zero
in both divergences. If $m_{11} > 0$, $m_{00} > 0$, and either $a \ne 0$ and $m_{10} > 0$ or $b \ne
0$ and $m_{01} > 0$, then

$$d(s, m) < \sum_y \pi_{a,b}(y) \log\frac{\pi_{a,b}(y)}{\mu(y)}.$$

Source: derived here. -/
theorem binary_lt_kl_tilt (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1)
    (c f : Y → Fin 2) {a b : ℝ} (h11 : 0 < cellMass μ c f 1 1) (h00 : 0 < cellMass μ c f 0 0)
    (hab : (a ≠ 0 ∧ 0 < cellMass μ c f 1 0) ∨ (b ≠ 0 ∧ 0 < cellMass μ c f 0 1)) :
    let p := tilt μ c f a b
    let E : Finset Y := {y | c y = 1 ∧ f y = 1}
    let m := ∑ y ∈ E, μ y
    let s := ∑ y ∈ E, p y
    s * log (s / m) + (1 - s) * log ((1 - s) / (1 - m)) < ∑ y, p y * log (p y / μ y) := by
  classical
  intro p E m s
  have hmd : m = ∑ y ∈ E, μ y := rfl
  have hsd : s = ∑ y ∈ E, p y := rfl
  set S := ∑ z, μ z * exp (a * (c z : ℕ) + b * (f z : ℕ)) with hS
  -- A cell of positive mass has an answer of positive mass.
  have hcellpos : ∀ i j, 0 < cellMass μ c f i j → ∃ y, c y = i ∧ f y = j ∧ 0 < μ y := by
    intro i j h
    by_contra hn
    push Not at hn
    have : cellMass μ c f i j ≤ 0 := Finset.sum_nonpos fun y hy ↦ by
      rw [Finset.mem_filter] at hy
      exact hn y hy.2.1 hy.2.2
    linarith
  have hmE : m = cellMass μ c f 1 1 := rfl
  obtain ⟨y0, hy0c, hy0f, hy0⟩ := hcellpos 0 0 h00
  have hSpos : 0 < S := Finset.sum_pos' (fun z _ ↦ mul_nonneg (hμ z) (exp_pos _).le)
    ⟨y0, Finset.mem_univ _, mul_pos hy0 (exp_pos _)⟩
  -- The tilted policy is a law that charges only answers of positive reference mass.
  have hpn : ∀ y, 0 ≤ p y := fun y ↦ div_nonneg (mul_nonneg (hμ y) (exp_pos _).le) hSpos.le
  have hp1 : ∑ y, p y = 1 := by
    simp only [p, tilt]
    rw [← hS, ← Finset.sum_div, div_self hSpos.ne']
  have hac : ∀ y, μ y = 0 → p y = 0 := fun y h ↦ by simp only [p, tilt, h, zero_mul, zero_div]
  have hm0 : 0 < m := hmE ▸ h11
  have hy0E : y0 ∉ E := by simp [E, hy0c]
  have hm1 : m < 1 := by
    have hle : μ y0 ≤ ∑ y ∈ Eᶜ, μ y :=
      Finset.single_le_sum (fun y _ ↦ hμ y) (Finset.mem_compl.2 hy0E)
    have := Finset.sum_add_sum_compl E μ
    rw [hμ1] at this
    change ∑ y ∈ E, μ y < 1
    linarith
  obtain ⟨hle, hiff⟩ := binary_le_kl p μ hpn hμ hp1 hμ1 hac E hm0 hm1
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hout := (hiff.1 heq).2
  simp only [← hmd, ← hsd] at hout
  -- Off `E`, an answer of positive mass with tilt factor `e` has `e (1 - m) = (1 - s) S`.
  have hout' : ∀ y, y ∉ E → 0 < μ y → ∀ e, p y = μ y * e / S →
      e * (1 - m) = (1 - s) * S := by
    intro y hyE hy e hpy
    have h1 := hout y hyE
    rw [hpy, div_mul_eq_mul_div, div_eq_iff hSpos.ne'] at h1
    have h2 : μ y * (e * (1 - m) - (1 - s) * S) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hy.ne'
    · linarith
  have hp0 : p y0 = μ y0 * 1 / S := by
    simp only [p, tilt, hy0c, hy0f, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, exp_zero]
    rfl
  have h0 := hout' y0 hy0E hy0 1 hp0
  -- The cell `(0, 0)` has factor `1`, so every factor off `E` is `1`.
  have hfac : ∀ y, y ∉ E → 0 < μ y → ∀ e, p y = μ y * e / S → e = 1 := by
    intro y hyE hy e hpy
    have h1 := hout' y hyE hy e hpy
    have hm1' : (1 - m) ≠ 0 := by linarith
    exact mul_right_cancel₀ hm1' (by linarith)
  rcases hab with ⟨ha, h10⟩ | ⟨hb, h01⟩
  · obtain ⟨y, hyc, hyf, hy⟩ := hcellpos 1 0 h10
    have hyE : y ∉ E := by simp [E, hyf]
    have := hfac y hyE hy (exp a) (by
      simp only [p, tilt, hyc, hyf, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        mul_zero, mul_one, add_zero]
      rfl)
    exact ha (by simpa using this)
  · obtain ⟨y, hyc, hyf, hy⟩ := hcellpos 0 1 h01
    have hyE : y ∉ E := by simp [E, hyc]
    have := hfac y hyE hy (exp b) (by
      simp only [p, tilt, hyc, hyf, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        mul_zero, mul_one, zero_add]
      rfl)
    exact hb (by simpa using this)

end Cslib.MachineLearning.RewardForTheFormat
