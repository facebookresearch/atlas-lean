/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.ZeroSumOptimal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CSLibExt.MachineLearning.HedgeHoeffding
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.InformationTheory.Pinsker
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Mirror ascent against a best-responding opponent, with Polyak's step sizes

In the zero-sum matrix game `A`, in the convention of `MathlibExt.GameTheory.ZeroSumMinimax` (the
row player receives `p ⬝ᵥ (A *ᵥ q)` and maximizes), let the row player run exponentiated (mirror)
ascent against a column player who best-responds to the current row strategy `x_t`, with the step
size `η_t = 4 gap(x_t) / R²`, where `gap` (`gap`) is the value of the game minus the payoff that
`x_t` guarantees and `R > 0` bounds the spread of every column. Then (`mirrorAscent_bestResponse`)
the relative entropy from every maximin strategy decreases by at least `2 gap(x_t)² / R²` at each
step, the sums of the squared gaps are bounded, the gaps tend to zero, and the iterates themselves
converge to a maximin strategy.

The theorem takes a run as a sequence of mixed strategies and a sequence of columns satisfying the
best-response and update equations, as `Cslib.GameTheory.MultiplicativeWeightsZeroSum` does; the
tests build runs. The one-step bound is Hoeffding's lemma for the round, in the form of
`Cslib.MachineLearning.Hedge.total_update_le_hoeffding`; the convergence of the iterates combines
the decrease of the relative entropy from a cluster point with the Csiszár–Kullback–Pinsker
inequality `MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg`.

The decrease of the relative entropy and the convergence of the last iterate are adapted from
Theorems 1 and 4 of the work of Munos et al. listed below, where both players update (not read;
unverified); the docstring of the theorem says what differs.

## References

* R. Munos, J. Perolat, J.-B. Lespiau, M. Rowland, B. De Vylder, M. Lanctot, F. Timbers, D. Hennes,
  S. Omidshafiei, A. Gruslys, M. Gheshlaghi Azar, E. Lockhart and K. Tuyls, *Fast Computation of
  Nash Equilibria in Imperfect Information Games*, International Conference on Machine Learning,
  2020, PMLR 119:7119–7129, Section 2.5, Theorem 1 with its proof in Appendix B of the supplement,
  and Theorem 4 with its proof in Appendix L (not read; unverified).
* B. T. Polyak, *Introduction to Optimization*, Optimization Software, 1987, for step sizes
  proportional to the distance of the value from the optimal value.
-/

@[expose] public section

open Matrix Convexity Real Finset Filter Topology
open MathlibExt.GameTheory.ZeroSumOptimal

namespace Cslib.GameTheory.MirrorAscentBestResponse

variable {m n : ℕ}

/-- **The gap of a row strategy.** Let $A$ be a real $m \times n$ matrix, the payoffs of a zero-sum
game in which the row player receives $p^{\mathsf T} A q$ when the row player plays the mixed
strategy $p$ and the column player the mixed strategy $q$, both probability vectors. Let $v$ be the
largest payoff the row player can guarantee, the supremum over $p$ of the infimum over $q$ of
$p^{\mathsf T} A q$. The gap of a mixed row strategy $x$ is $v$ minus the payoff that $x$
guarantees, the infimum over $q$ of $x^{\mathsf T} A q$. The game interpretation assumes $n \ge 1$;
when $n=0$ there is no mixed column strategy and this total definition has value $0$.

Source: R. Munos, J. Perolat, J.-B. Lespiau, M. Rowland, B. De Vylder, M. Lanctot, F. Timbers,
D. Hennes, S. Omidshafiei, A. Gruslys, M. Gheshlaghi Azar, E. Lockhart and K. Tuyls, *Fast
Computation of Nash Equilibria in Imperfect Information Games*, International Conference on Machine
Learning, 2020, PMLR 119:7119–7129, Section 2.5 (not read; unverified), the row player's part of the
exploitability $I^*(\pi)$; adapted: for the row player of a matrix game, as the value minus the
guaranteed payoff. -/
noncomputable def gap (A : Matrix (Fin m) (Fin n) ℝ) (x : StdSimplex ℝ (Fin m)) : ℝ :=
  (⨆ p : StdSimplex ℝ (Fin m), ⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights)) -
    ⨅ q : StdSimplex ℝ (Fin n), x.weights ⬝ᵥ (A *ᵥ q.weights)

/- Hoeffding's lemma for a probability vector `w` with positive entries and values `a` of spread
at most `R`: `log ∑ w_i e^{η a_i} ≤ η ∑ w_i a_i + η² R² / 8` for `η ≥ 0`, from the Hedge bound
applied to the losses `(max a - a_i) / R`. -/
private lemma log_sum_exp_le {w a : Fin m → ℝ} (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    {R η : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (ha : ∀ i i', |a i - a i'| ≤ R) :
    Real.log (∑ i, w i * exp (η * a i)) ≤ η * ∑ i, w i * a i + η ^ 2 * R ^ 2 / 8 := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hw1
    · exact h
  have hne : (univ : Finset (Fin m)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩
  set M := univ.sup' hne a
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup' hne a
  set ℓ : Fin m → ℝ := fun i ↦ (M - a i) / R
  have hℓ0 : ∀ i, 0 ≤ ℓ i := fun i ↦
    div_nonneg (sub_nonneg.2 (le_sup' a (mem_univ i))) hR.le
  have hℓ1 : ∀ i, ℓ i ≤ 1 := fun i ↦ by
    rw [div_le_one hR, show M = a i₀ from hi₀]
    exact (le_abs_self _).trans (ha i₀ i)
  have h := Cslib.MachineLearning.Hedge.total_update_le_hoeffding (η := η * R) hw hm
    (mul_nonneg hη hR.le) hℓ0 hℓ1
  have e1 : Cslib.MachineLearning.Hedge.total (Cslib.MachineLearning.Hedge.update (η * R) w ℓ) =
      exp (-(η * M)) * ∑ i, w i * exp (η * a i) := by
    simp only [Cslib.MachineLearning.Hedge.total, Cslib.MachineLearning.Hedge.update, ℓ, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have : -(η * R) * ((M - a i) / R) = -(η * M) + η * a i := by field_simp; ring
    rw [this, exp_add]
    ring
  have e2 : Cslib.MachineLearning.Hedge.total w = 1 := hw1
  have e3 : Cslib.MachineLearning.Hedge.roundLoss w ℓ = (M - ∑ i, w i * a i) / R := by
    simp only [Cslib.MachineLearning.Hedge.roundLoss, e2, div_one, ℓ]
    have h3 : ∀ i, w i * ((M - a i) / R) = (w i * M - w i * a i) / R := fun i ↦ by ring
    simp_rw [h3, ← sum_div, sum_sub_distrib, ← sum_mul, hw1, one_mul]
  rw [e1, e2, e3, one_mul] at h
  have hZ : 0 < ∑ i, w i * exp (η * a i) := sum_pos (fun i _ ↦ mul_pos (hw i) (exp_pos _)) hne
  have h2 : exp (-(η * M)) * ∑ i, w i * exp (η * a i) ≤
      exp (-(η * M)) * exp (η * ∑ i, w i * a i + η ^ 2 * R ^ 2 / 8) := by
    rw [← exp_add]
    convert h using 2
    field_simp
    ring
  rw [log_le_iff_le_exp hZ]
  exact le_of_mul_le_mul_left h2 (exp_pos _)

/-- **Mirror ascent against a best-responding opponent converges, with Polyak's step sizes.**
Let $A$ be a real $m \times n$ matrix, the payoffs of a zero-sum game in which the row player
receives $p^{\mathsf T} A q$ for mixed strategies (probability vectors) $p$ of the rows and $q$ of
the columns. Let $f(x)$ be the payoff that a mixed row strategy $x$ guarantees, the infimum over
$q$ of $x^{\mathsf T} A q$, let $v$ be the supremum of $f$ over the mixed row strategies, and call
$x$ maximin when $f(x) = v$; the gap of $x$ is $v - f(x)$. Let $R > 0$ with
$|A(i, j) - A(i', j)| \le R$ for all rows $i, i'$ and columns $j$. For probability vectors $p$
and $q$ on the rows with $q$ positive, let $\mathrm{KL}(p \,\|\, q) = \sum_i p(i) \log(p(i)/q(i))$,
with $0 \log 0 = 0$. Let $x_0, x_1, \dots$ be mixed row strategies and $j_0, j_1, \dots$ columns
such that $x_0(i) > 0$ for every row $i$ and, for every $t$:

* the column $j_t$ is a best response to $x_t$: $\sum_i x_t(i) A(i, j_t) \le x_t^{\mathsf T} A q$
  for every mixed column strategy $q$;
* with $\eta_t = 4\,\mathrm{gap}(x_t) / R^2$,
  $x_{t+1}(i) = x_t(i)\, e^{\eta_t A(i, j_t)} / \sum_k x_t(k)\, e^{\eta_t A(k, j_t)}$.

Then:

1. for every maximin $x^*$ and every $t$,
   $\mathrm{KL}(x^* \,\|\, x_{t+1}) \le \mathrm{KL}(x^* \,\|\, x_t) - 2\,\mathrm{gap}(x_t)^2 / R^2$;
2. for every maximin $x^*$ and every $T$,
   $\sum_{t < T} \mathrm{gap}(x_t)^2 \le (R^2 / 2)\, \mathrm{KL}(x^* \,\|\, x_0)$;
3. for every maximin $x^*$ and every $T \ge 1$, some $t < T$ has
   $\mathrm{gap}(x_t) \le R \sqrt{\mathrm{KL}(x^* \,\|\, x_0) / (2T)}$;
4. if $x_0$ is uniform, then for every $T \ge 1$ some $t < T$ has
   $\mathrm{gap}(x_t) \le R \sqrt{\log m / (2T)}$;
5. $\mathrm{gap}(x_t) \to 0$;
6. there is a maximin strategy $\bar x$ with $x_t(i) \to \bar x(i)$ for every row $i$.

Source: adapted from R. Munos, J. Perolat, J.-B. Lespiau, M. Rowland, B. De Vylder, M. Lanctot, F.
Timbers, D. Hennes, S. Omidshafiei, A. Gruslys, M. Gheshlaghi Azar, E. Lockhart and K. Tuyls, *Fast
Computation of Nash Equilibria in Imperfect Information Games*, International Conference on Machine
Learning, 2020, PMLR 119:7119–7129, Theorem 1, with its proof in Appendix B of the supplement, and
Theorem 4, with its proof in Appendix L (not read; unverified). There both players update, the
relative entropy from every Nash equilibrium decreases by at least $\eta_t I - c \eta_t^2$, where
$I$ is the exploitability, the step size $\eta_t = I / (2c)$ gives a decrease of $I^2 / (4c)$, and
the last iterate converges by a cluster-point argument, the one of item 6. Here only the row player
updates, against a best-responding column player, and the logarithm of the normalizing sum is
bounded by Hoeffding's lemma, which gives the step size $4\,\mathrm{gap}(x_t) / R^2$ and the
decrease $2\,\mathrm{gap}(x_t)^2 / R^2$. Derived here: the one-player form against a best response,
the bound by Hoeffding's lemma, the step size $4\,\mathrm{gap}(x_t) / R^2$ and the decrease
$2\,\mathrm{gap}(x_t)^2 / R^2$; the argument of item 6 is that of Theorem 4. Step sizes proportional
to the distance of the value from the optimal value are those of B. T. Polyak, *Introduction to
Optimization*, Optimization Software, 1987, for the subgradient method. -/
theorem mirrorAscent_bestResponse (A : Matrix (Fin m) (Fin n) ℝ) {R : ℝ} (hR : 0 < R)
    (hA : ∀ i i' j, |A i j - A i' j| ≤ R) (x : ℕ → StdSimplex ℝ (Fin m)) (j : ℕ → Fin n)
    (h0 : ∀ i, 0 < (x 0).weights i)
    (hbr : ∀ t (q : StdSimplex ℝ (Fin n)),
      ∑ i, (x t).weights i * A i (j t) ≤ (x t).weights ⬝ᵥ (A *ᵥ q.weights))
    (hstep : ∀ t i, (x (t + 1)).weights i =
      (x t).weights i * exp (4 * gap A (x t) / R ^ 2 * A i (j t)) /
        ∑ k, (x t).weights k * exp (4 * gap A (x t) / R ^ 2 * A k (j t))) :
    let kl : StdSimplex ℝ (Fin m) → StdSimplex ℝ (Fin m) → ℝ :=
      fun p q ↦ ∑ i, p.weights i * Real.log (p.weights i / q.weights i)
    (∀ p, IsMaximinStrategy A p → ∀ t,
      kl p (x (t + 1)) ≤ kl p (x t) - 2 * gap A (x t) ^ 2 / R ^ 2) ∧
    (∀ p, IsMaximinStrategy A p → ∀ T,
      ∑ t ∈ range T, gap A (x t) ^ 2 ≤ R ^ 2 / 2 * kl p (x 0)) ∧
    (∀ p, IsMaximinStrategy A p → ∀ T, 0 < T →
      ∃ t < T, gap A (x t) ≤ R * √(kl p (x 0) / (2 * T))) ∧
    ((∀ i, (x 0).weights i = 1 / m) → ∀ T, 0 < T →
      ∃ t < T, gap A (x t) ≤ R * √(Real.log m / (2 * T))) ∧
    Tendsto (fun t ↦ gap A (x t)) atTop (𝓝 0) ∧
    ∃ p, IsMaximinStrategy A p ∧
      ∀ i, Tendsto (fun t ↦ (x t).weights i) atTop (𝓝 (p.weights i)) := by
  intro kl
  have hne : Nonempty (Fin m) := (x 0).nonempty
  have hnn : Nonempty (Fin n) := ⟨j 0⟩
  set v := ⨆ p : StdSimplex ℝ (Fin m), ⨅ q : StdSimplex ℝ (Fin n),
    p.weights ⬝ᵥ (A *ᵥ q.weights) with hv
  have hgapv : ∀ p, gap A p = v - ⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights) :=
    fun p ↦ rfl
  -- Payoffs against pure columns, and the bounds that make the infima and suprema behave.
  have hsingle : ∀ (p : StdSimplex ℝ (Fin m)) (c : Fin n),
      p.weights ⬝ᵥ (A *ᵥ (StdSimplex.single (R := ℝ) c).weights) = ∑ i, p.weights i * A i c := by
    intro p c
    classical
    simp [StdSimplex.single, Finsupp.single_eq_pi_single, dotProduct]
  have hle_col : ∀ (p : StdSimplex ℝ (Fin m)) (c : Fin n),
      ⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights) ≤ ∑ i, p.weights i * A i c := by
    intro p c
    rw [← hsingle]
    exact ciInf_le (bddBelow_payoff_left A p) _
  have hbddA : BddAbove (Set.range fun p : StdSimplex ℝ (Fin m) ↦
      ⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights)) := by
    refine ⟨∑ c : Fin n, ∑ i : Fin m, |A i c|, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (ciInf_le (bddBelow_payoff_left A p) (StdSimplex.single (j 0))).trans
      (le_of_abs_le (abs_payoff_le A p _))
  have hgap0 : ∀ p, 0 ≤ gap A p := fun p ↦ sub_nonneg.2 (le_ciSup hbddA p)
  have hf_br : ∀ t, ⨅ q : StdSimplex ℝ (Fin n), (x t).weights ⬝ᵥ (A *ᵥ q.weights) =
      ∑ i, (x t).weights i * A i (j t) :=
    fun t ↦ le_antisymm (hle_col (x t) (j t)) (le_ciInf (hbr t))
  have hmaxmin : ∀ p, IsMaximinStrategy A p → ∀ c, v ≤ ∑ i, p.weights i * A i c := by
    intro p hp c
    have hp' : (⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights)) = v := hp
    rw [← hp']
    exact hle_col p c
  -- A maximin strategy exists, by the minimax theorem.
  obtain ⟨p₀, hp₀⟩ : ∃ p, IsMaximinStrategy A p := by
    obtain ⟨p₀, q₀, hp, hq⟩ := matrixGame_exists_isSaddlePointOn
      (Fin.pos_iff_nonempty.2 hne) (Fin.pos_iff_nonempty.2 hnn) A
    refine ⟨p₀, le_antisymm (le_ciSup hbddA p₀) (ciSup_le fun p ↦ ?_)⟩
    calc ⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights)
        ≤ p.weights ⬝ᵥ (A *ᵥ q₀.weights) := ciInf_le (bddBelow_payoff_left A p) q₀
      _ ≤ p₀.weights ⬝ᵥ (A *ᵥ q₀.weights) := hp p
      _ ≤ ⨅ q : StdSimplex ℝ (Fin n), p₀.weights ⬝ᵥ (A *ᵥ q.weights) := le_ciInf hq
  -- The iterates stay positive.
  have hpos : ∀ t i, 0 < (x t).weights i := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      intro i
      rw [hstep t i]
      exact div_pos (mul_pos (ih i) (exp_pos _))
        (sum_pos (fun k _ ↦ mul_pos (ih k) (exp_pos _)) univ_nonempty)
  -- Relative entropies are nonnegative, and bound the distance to the iterates.
  have hpinsker : ∀ (p : StdSimplex ℝ (Fin m)) t,
      (∑ i, |p.weights i - (x t).weights i|) ^ 2 ≤ 2 * kl p (x t) := fun p t ↦ by
    simp only [kl]
    exact MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg
      (fun i ↦ p.weights i) (fun i ↦ (x t).weights i) p.weights_nonneg (hpos t)
      p.total_of_fintype (x t).total_of_fintype
  have hkl0 : ∀ (p : StdSimplex ℝ (Fin m)) t, 0 ≤ kl p (x t) := fun p t ↦ by
    have := hpinsker p t
    nlinarith [sq_nonneg (∑ i, |p.weights i - (x t).weights i|)]
  -- Item 1: one step.
  have item1 : ∀ p, IsMaximinStrategy A p → ∀ t,
      kl p (x (t + 1)) ≤ kl p (x t) - 2 * gap A (x t) ^ 2 / R ^ 2 := by
    intro p hp t
    set g := gap A (x t) with hg
    set η := 4 * g / R ^ 2 with hη
    set Z := ∑ k, (x t).weights k * exp (η * A k (j t)) with hZdef
    have hZ : 0 < Z := sum_pos (fun k _ ↦ mul_pos (hpos t k) (exp_pos _)) univ_nonempty
    have hterm : ∀ i, p.weights i * Real.log (p.weights i / (x (t + 1)).weights i) =
        p.weights i * Real.log (p.weights i / (x t).weights i) +
          p.weights i * (Real.log Z - η * A i (j t)) := by
      intro i
      rcases (p.weights_nonneg i).eq_or_lt with h | h
      · rw [← h]
        ring
      · rw [hstep t i, log_div h.ne' (div_pos (mul_pos (hpos t i) (exp_pos _)) hZ).ne',
          log_div h.ne' (hpos t i).ne', log_div (mul_pos (hpos t i) (exp_pos _)).ne' hZ.ne',
          log_mul (hpos t i).ne' (exp_pos _).ne', log_exp]
        ring
    have hkl : kl p (x (t + 1)) =
        kl p (x t) + (Real.log Z - η * ∑ i, p.weights i * A i (j t)) := by
      simp only [kl]
      rw [sum_congr rfl fun i _ ↦ hterm i, sum_add_distrib]
      congr 1
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, p.total_of_fintype, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ ↦ by ring
    have hS : ∑ i, (x t).weights i * A i (j t) = v - g := by
      rw [← hf_br t, hg, hgapv]
      ring
    have hη0 : 0 ≤ η := div_nonneg (mul_nonneg (by norm_num) (hgap0 _)) (by positivity)
    have hH := log_sum_exp_le (hpos t) (x t).total_of_fintype hR hη0
      (fun i i' ↦ hA i i' (j t))
    rw [← hZdef, hS] at hH
    have hv' : η * v ≤ η * ∑ i, p.weights i * A i (j t) :=
      mul_le_mul_of_nonneg_left (hmaxmin p hp (j t)) hη0
    have e : η * (v - g) + η ^ 2 * R ^ 2 / 8 - η * v = -(2 * g ^ 2 / R ^ 2) := by
      rw [hη]
      field_simp
      ring
    rw [hkl]
    linarith
  -- Item 2: the squared gaps are summable.
  have htel : ∀ p, IsMaximinStrategy A p → ∀ T,
      2 / R ^ 2 * ∑ t ∈ range T, gap A (x t) ^ 2 ≤ kl p (x 0) - kl p (x T) := by
    intro p hp T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, mul_add]
      have h1 := item1 p hp T
      have h2 : 2 / R ^ 2 * gap A (x T) ^ 2 = 2 * gap A (x T) ^ 2 / R ^ 2 := by ring
      linarith
  have item2 : ∀ p, IsMaximinStrategy A p → ∀ T,
      ∑ t ∈ range T, gap A (x t) ^ 2 ≤ R ^ 2 / 2 * kl p (x 0) := by
    intro p hp T
    have h1 := htel p hp T
    have h2 := hkl0 p T
    have hR2 : 0 < R ^ 2 := by positivity
    have e : ∑ t ∈ range T, gap A (x t) ^ 2 =
        R ^ 2 / 2 * (2 / R ^ 2 * ∑ t ∈ range T, gap A (x t) ^ 2) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Item 3: a small gap before time `T`.
  have item3 : ∀ p, IsMaximinStrategy A p → ∀ T, 0 < T →
      ∃ t < T, gap A (x t) ≤ R * √(kl p (x 0) / (2 * T)) := by
    intro p hp T hT
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    set c := R * √(kl p (x 0) / (2 * T))
    have hc0 : 0 ≤ c := mul_nonneg hR.le (sqrt_nonneg _)
    have hc2 : c ^ 2 = R ^ 2 * (kl p (x 0) / (2 * T)) := by
      rw [mul_pow, sq_sqrt (div_nonneg (hkl0 p 0) (by positivity))]
    have hlt : ∑ t ∈ range T, c ^ 2 < ∑ t ∈ range T, gap A (x t) ^ 2 :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.2 hT.ne') fun t ht ↦
        pow_lt_pow_left₀ (hcon t (mem_range.1 ht)) hc0 two_ne_zero
    rw [sum_const, card_range, nsmul_eq_mul, hc2] at hlt
    have h2 := item2 p hp T
    have e : (T : ℝ) * (R ^ 2 * (kl p (x 0) / (2 * T))) = R ^ 2 / 2 * kl p (x 0) := by
      field_simp
    linarith
  -- Item 4: from the uniform strategy.
  have item4 : (∀ i, (x 0).weights i = 1 / m) → ∀ T, 0 < T →
      ∃ t < T, gap A (x t) ≤ R * √(Real.log m / (2 * T)) := by
    intro hu T hT
    obtain ⟨t, ht, hgt⟩ := item3 p₀ hp₀ T hT
    refine ⟨t, ht, hgt.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hR.le)⟩
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hterm : ∀ i, p₀.weights i * Real.log (p₀.weights i / (x 0).weights i) =
        p₀.weights i * Real.log (p₀.weights i) + p₀.weights i * Real.log m := by
      intro i
      rcases (p₀.weights_nonneg i).eq_or_lt with h | h
      · rw [← h]
        ring
      · have hm : (0 : ℝ) < m := by
          have := hpos 0 i
          rw [hu i] at this
          exact one_div_pos.1 this
        rw [hu i, div_div_eq_mul_div, div_one, log_mul h.ne' hm.ne', mul_add]
    have hlog : ∀ i, p₀.weights i * Real.log (p₀.weights i) ≤ 0 := fun i ↦
      mul_log_nonpos (p₀.weights_nonneg i) (StdSimplex.weights_apply_le_one p₀ i)
    simp only [kl]
    rw [sum_congr rfl fun i _ ↦ hterm i, sum_add_distrib, ← sum_mul, p₀.total_of_fintype,
      one_mul]
    linarith [sum_nonpos fun i (_ : i ∈ univ) ↦ hlog i]
  -- Item 5: the gaps tend to zero.
  have item5 : Tendsto (fun t ↦ gap A (x t)) atTop (𝓝 0) := by
    have hsum : Summable fun t ↦ gap A (x t) ^ 2 :=
      summable_of_sum_range_le (fun t ↦ sq_nonneg _) (item2 p₀ hp₀)
    have hsq := hsum.tendsto_atTop_zero
    have h := (continuous_sqrt.tendsto 0).comp hsq
    rw [sqrt_zero] at h
    refine h.congr fun t ↦ ?_
    simp [sqrt_sq (hgap0 (x t))]
  -- Item 6: a cluster point is maximin, and the iterates converge to it.
  have item6 : ∃ p, IsMaximinStrategy A p ∧
      ∀ i, Tendsto (fun t ↦ (x t).weights i) atTop (𝓝 (p.weights i)) := by
    have hcpt : IsCompact (Set.range fun p : StdSimplex ℝ (Fin m) ↦ (⇑p.weights : Fin m → ℝ)) :=
      isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous
    obtain ⟨_, ⟨pb, rfl⟩, φ, hφ, hlim⟩ := hcpt.tendsto_subseq
      (x := fun t ↦ (⇑(x t).weights : Fin m → ℝ)) fun t ↦ ⟨x t, rfl⟩
    have hcoord : ∀ i, Tendsto (fun k ↦ (x (φ k)).weights i) atTop (𝓝 (pb.weights i)) :=
      fun i ↦ tendsto_pi_nhds.1 hlim i
    -- The cluster point is maximin.
    have hpb : IsMaximinStrategy A pb := by
      refine le_antisymm (le_ciSup hbddA pb) (le_ciInf fun q ↦ ?_)
      have h1 : Tendsto (fun k ↦ v - gap A (x (φ k))) atTop (𝓝 (v - 0)) :=
        tendsto_const_nhds.sub (item5.comp hφ.tendsto_atTop)
      have h2 : Tendsto (fun k ↦ (x (φ k)).weights ⬝ᵥ (A *ᵥ q.weights)) atTop
          (𝓝 (pb.weights ⬝ᵥ (A *ᵥ q.weights))) := by
        simp only [dotProduct]
        exact tendsto_finsetSum _ fun i _ ↦ (hcoord i).mul_const _
      have h3 := le_of_tendsto_of_tendsto' h1 h2 fun k ↦ by
        rw [hgapv, sub_sub_cancel]
        exact ciInf_le (bddBelow_payoff_left A _) q
      rwa [sub_zero] at h3
    -- The relative entropy from it decreases and tends to zero along the subsequence.
    set D : ℕ → ℝ := fun t ↦ kl pb (x t) with hD
    have hanti : Antitone D := antitone_nat_of_succ_le fun t ↦ by
      have := item1 pb hpb t
      have : 0 ≤ 2 * gap A (x t) ^ 2 / R ^ 2 := by positivity
      simp only [hD]
      linarith
    have hDφ : Tendsto (D ∘ φ) atTop (𝓝 0) := by
      have e : (0 : ℝ) = ∑ _i : Fin m, (0 : ℝ) := by simp
      rw [e]
      simp only [Function.comp_def, hD, kl]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      rcases (pb.weights_nonneg i).eq_or_lt with h | h
      · simp only [← h, zero_mul]
        exact tendsto_const_nhds
      · have h4 : Tendsto (fun k ↦ pb.weights i * Real.log (pb.weights i / (x (φ k)).weights i))
            atTop (𝓝 (pb.weights i * Real.log (pb.weights i / pb.weights i))) :=
          tendsto_const_nhds.mul ((continuousAt_log (div_ne_zero h.ne' h.ne')).tendsto.comp
            (tendsto_const_nhds.div (hcoord i) h.ne'))
        rwa [div_self h.ne', log_one, mul_zero] at h4
    have hDlim : Tendsto D atTop (𝓝 0) := by
      have h := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨t, rfl⟩; exact hkl0 pb t⟩
      have h0' := tendsto_nhds_unique (h.comp hφ.tendsto_atTop) hDφ
      rwa [h0'] at h
    -- Hence the iterates converge, by the Csiszár–Kullback–Pinsker inequality.
    refine ⟨pb, hpb, fun i ↦ ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun t ↦ √(2 * D t)) atTop (𝓝 0) := by
      have h := (continuous_sqrt.tendsto _).comp (hDlim.const_mul 2)
      rwa [mul_zero, sqrt_zero] at h
    refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) hsq
    rw [Real.norm_eq_abs, abs_sub_comm]
    have h1 : |pb.weights i - (x t).weights i| ≤ ∑ k, |pb.weights k - (x t).weights k| :=
      single_le_sum (f := fun k ↦ |pb.weights k - (x t).weights k|)
        (fun k _ ↦ abs_nonneg _) (mem_univ i)
    rw [Real.le_sqrt (abs_nonneg _) (by linarith [hkl0 pb t])]
    calc |pb.weights i - (x t).weights i| ^ 2
        ≤ (∑ k, |pb.weights k - (x t).weights k|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ 2 * D t := hpinsker pb t
  exact ⟨item1, item2, item3, item4, item5, item6⟩

end Cslib.GameTheory.MirrorAscentBestResponse
