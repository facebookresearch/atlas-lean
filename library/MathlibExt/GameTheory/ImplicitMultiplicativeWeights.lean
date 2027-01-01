/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Sequences
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import MathlibExt.GameTheory.StrictlyComplementaryEquilibrium
import MathlibExt.InformationTheory.Pinsker

/-!
# Implicit multiplicative weights in zero-sum matrix games

In the zero-sum matrix game with payoff `xᵀ A y`, the row player maximizing and the column player
minimizing, implicit multiplicative weights with step `1 / η` updates the pair of mixed
strategies `(x k, y k)` to the pair

* `x (k + 1) i ∝ x k i * exp ((A y (k + 1)) i / η)`,
* `y (k + 1) j ∝ y k j * exp (-(Aᵀ x (k + 1)) j / η)`,

in which each player responds to the opponent's new strategy, so that the new pair is defined
implicitly. The run is given by its update equations from a start with positive entries.

## Results

* `implicitMultiplicativeWeights_bounds`: an exact three-point identity, the regret of each
  player bounded by `η` times the divergence from its start for every horizon, the decrease of
  the divergence from every Nash equilibrium, and the `η D(z ‖ z₀) / K` bound for the averages,
  with the duality gap `η (log |M| + log |N|) / K` from uniform starts.
* `implicitMultiplicativeWeights_tendsto`: in every game the iterates converge to a Nash
  equilibrium whose supports contain those of every Nash equilibrium.

## Implementation notes

Mixed strategies are `Convexity.StdSimplex ℝ M`, payoffs are `LemkeHowsonWanted.bilinPayoff` and
Nash equilibria of the zero-sum game are `LemkeHowsonWanted.IsBimatrixNash A (-A)`. The relative
entropy is `kl`. Each player's update makes its payoffs `η` times the change of its log-weights, up
to a constant, which gives a one-player identity (`step_identity`); the identity of the pair and the
regret bounds are its sums over the two players and over time. For the last iterate, the divergence
from an equilibrium `z*` given by
`MathlibExt.GameTheory.StrictlyComplementaryEquilibrium.exists_strictly_complementary_equilibrium`
decreases, which bounds the entries in its supports below; the identity at `z*` makes the gaps `v -
x (k + 1)ᵀ A y*` and `x*ᵀ A y (k + 1) - v` summable, and strict complementarity turns them into
summable masses outside the supports. At a limit point the payoffs in the supports are equal
(`tendsto_payoff_sub`) and equal to the value `v`, the divergence from the limit point grows at most
by those masses and tends to `0` (`tendsto_zero_of_le_add`), and a coordinate outside the supports
that tends to `0` cannot earn more than `v` (`le_zero_of_tendsto`), so the limit is an equilibrium.
The Csiszár–Kullback–Pinsker inequality
`MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg` turns divergences into
distances.

## References

* [J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei, M. Rowland, P. Ortega, N. Burch, T. Anthony,
  D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and K. Tuyls, *From Poincaré Recurrence to
  Convergence in Imperfect Information Games: Finding Equilibrium via Regularization*,
  arXiv:2002.08456v1, 2020][perolat2020poincare], Section 6 (Lemma 6.1, Theorem 6.1 and the remark
  after it).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ImplicitMultiplicativeWeights

open Finset Filter Topology Convexity MathlibExt.GameTheory.LemkeHowsonWanted

variable {M N : Type*} [Fintype M] [Fintype N]

/-- **Relative entropy of two mixed strategies, with the terms of zero weight read as $0$.** Let
$\iota$ be a finite set and $p$, $q$ probability vectors indexed by $\iota$. Their relative entropy
is $\mathrm{KL}(p \,\|\, q) = \sum_i p_i \log (p_i / q_i)$, with $0 \log x = 0$, $x / 0 = 0$ and
$\log 0 = 0$: a term with $q_i = 0 < p_i$ contributes $0$, so the sum is the usual relative entropy
when $q_i > 0$ wherever $p_i > 0$.

Source: introduced here as notation. -/
noncomputable def kl {ι : Type*} [Fintype ι] (p q : StdSimplex ℝ ι) : ℝ :=
  ∑ i, p.weights i * Real.log (p.weights i / q.weights i)

private theorem weights_le_one {ι : Type*} [Finite ι] (p : StdSimplex ℝ ι) (i : ι) :
    p.weights i ≤ 1 := by
  have := Fintype.ofFinite ι
  rw [← p.total_of_fintype]
  exact single_le_sum (fun j _ => p.weights_nonneg j) (mem_univ i)

-- Gibbs' inequality, for a second strategy with positive entries.
private theorem kl_nonneg {ι : Type*} [Fintype ι] (p q : StdSimplex ℝ ι)
    (hq : ∀ i, 0 < q.weights i) : 0 ≤ kl p q :=
  (Real.sum_mul_log_div_nonneg_eq_zero_iff _ _ (fun i => p.weights_nonneg i)
    (fun i => (hq i).le) (fun i h => ((hq i).ne' h).elim)
    (by rw [p.total_of_fintype, q.total_of_fintype])).1

-- The weighted change of log-weights between two positive strategies is a difference of
-- relative entropies.
private theorem sum_mul_log_sub {ι : Type*} [Fintype ι] (p q q' : StdSimplex ℝ ι)
    (hq : ∀ i, 0 < q.weights i) (hq' : ∀ i, 0 < q'.weights i) :
    ∑ i, p.weights i * (Real.log (q'.weights i) - Real.log (q.weights i)) = kl p q - kl p q' := by
  rw [kl, kl, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : p.weights i = 0
  · simp [hp]
  rw [Real.log_div hp (hq i).ne', Real.log_div hp (hq' i).ne']
  ring

-- A multiplicative update makes the payoffs `η` times the change of log-weights, up to a
-- constant.
private theorem exists_payoff_eq {ι : Type*} {p p' : StdSimplex ℝ ι} {s : ι → ℝ}
    {η : ℝ} (hη : η ≠ 0) (hp : ∀ i, 0 < p.weights i) (hp' : ∀ i, 0 < p'.weights i)
    (h : ∃ c : ℝ, ∀ i, p'.weights i = c * p.weights i * Real.exp (s i / η)) :
    ∃ γ, ∀ i, s i = η * (Real.log (p'.weights i) - Real.log (p.weights i)) + γ := by
  obtain ⟨c, hc⟩ := h
  have := p.nonempty
  obtain ⟨i₀⟩ := this
  have hc0 : 0 < c := by
    by_contra hc0
    have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc0)
      (mul_pos (hp i₀) (Real.exp_pos (s i₀ / η))).le
    have h2 := hp' i₀
    rw [hc i₀, mul_assoc] at h2
    linarith
  refine ⟨-(η * Real.log c), fun i => ?_⟩
  rw [hc i, Real.log_mul (mul_pos hc0 (hp i)).ne' (Real.exp_pos _).ne',
    Real.log_mul hc0.ne' (hp i).ne', Real.log_exp]
  field_simp
  ring

-- A multiplicative update from a start with positive entries keeps the entries positive.
private theorem pos_of_update {ι : Type*} [Finite ι] {p : ℕ → StdSimplex ℝ ι}
    {s : ℕ → ι → ℝ} {η : ℝ} (h0 : ∀ i, 0 < (p 0).weights i)
    (hu : ∀ k, ∃ c : ℝ, ∀ i, (p (k + 1)).weights i = c * (p k).weights i * Real.exp (s k i / η)) :
    ∀ k i, 0 < (p k).weights i := by
  have := Fintype.ofFinite ι
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨c, hc⟩ := hu k
    have := (p k).nonempty
    have hS : 0 < ∑ i, (p k).weights i * Real.exp (s k i / η) :=
      sum_pos (fun i _ => mul_pos (ih i) (Real.exp_pos _)) univ_nonempty
    have hc1 : c * ∑ i, (p k).weights i * Real.exp (s k i / η) = 1 := by
      rw [mul_sum, ← (p (k + 1)).total_of_fintype]
      exact sum_congr rfl fun i _ => by rw [hc i, mul_assoc]
    have hc0 : 0 < c := by
      by_contra h
      linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hS.le]
    intro i
    rw [hc i]
    exact mul_pos (mul_pos hc0 (ih i)) (Real.exp_pos _)

-- One step of a multiplicative update: for every strategy `u`, the payoff of `u` minus that of
-- the new strategy is `η` times a combination of three relative entropies.
private theorem step_identity {ι : Type*} [Fintype ι] {p p' : StdSimplex ℝ ι} {s : ι → ℝ}
    {η : ℝ} (hη : η ≠ 0) (hp : ∀ i, 0 < p.weights i) (hp' : ∀ i, 0 < p'.weights i)
    (h : ∃ c : ℝ, ∀ i, p'.weights i = c * p.weights i * Real.exp (s i / η))
    (u : StdSimplex ℝ ι) :
    ∑ i, u.weights i * s i - ∑ i, p'.weights i * s i = η * (kl u p - kl u p' - kl p' p) := by
  obtain ⟨γ, hγ⟩ := exists_payoff_eq hη hp hp' h
  have hsum : ∀ q : StdSimplex ℝ ι, ∑ i, q.weights i * s i =
      η * ∑ i, q.weights i * (Real.log (p'.weights i) - Real.log (p.weights i)) + γ := by
    intro q
    simp only [hγ, mul_add, sum_add_distrib, ← sum_mul, q.total_of_fintype, one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have hpp : ∑ i, p'.weights i * (Real.log (p'.weights i) - Real.log (p.weights i)) = kl p' p :=
    sum_congr rfl fun i _ => by rw [Real.log_div (hp' i).ne' (hp i).ne']
  rw [hsum u, hsum p', sum_mul_log_sub u p p' hp hp', hpp]
  ring

-- The regret of a multiplicative update against a fixed strategy `u`, over every horizon, is at
-- most `η` times the relative entropy from `u` to the start.
private theorem regret_le {ι : Type*} [Fintype ι] {p : ℕ → StdSimplex ℝ ι} {s : ℕ → ι → ℝ}
    {η : ℝ} (hη : 0 < η) (hp : ∀ k i, 0 < (p k).weights i)
    (hu : ∀ k, ∃ c : ℝ, ∀ i, (p (k + 1)).weights i = c * (p k).weights i * Real.exp (s k i / η))
    (u : StdSimplex ℝ ι) (K : ℕ) :
    ∑ k ∈ range K, (∑ i, u.weights i * s k i - ∑ i, (p (k + 1)).weights i * s k i) ≤
      η * kl u (p 0) := by
  have htel : ∀ K, ∑ k ∈ range K, (∑ i, u.weights i * s k i -
      ∑ i, (p (k + 1)).weights i * s k i) ≤ η * (kl u (p 0) - kl u (p K)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, step_identity hη.ne' (hp K) (hp (K + 1)) (hu K) u]
      nlinarith [kl_nonneg (p (K + 1)) (p K) (hp K)]
  nlinarith [htel K, kl_nonneg u (p K) (hp K)]

private theorem bilinPayoff_eq_col (A : M → N → ℝ) (p : StdSimplex ℝ M) (q : StdSimplex ℝ N) :
    bilinPayoff A p q = -∑ j, q.weights j * -∑ i, p.weights i * A i j := by
  simp only [bilinPayoff_eq_right, mul_neg, sum_neg_distrib, neg_neg]

private theorem bilinPayoff_neg (A : M → N → ℝ) (p : StdSimplex ℝ M) (q : StdSimplex ℝ N) :
    bilinPayoff (fun i j => -A i j) p q = -bilinPayoff A p q := by
  simp only [bilinPayoff, mul_neg, neg_mul, sum_neg_distrib]

-- Integrating against a point mass evaluates.
private theorem sum_single_mul {ι : Type*} [Fintype ι] (i₀ : ι) (g : ι → ℝ) :
    ∑ i, (StdSimplex.single (R := ℝ) i₀).weights i * g i = g i₀ := by
  classical
  rw [Fintype.sum_eq_single i₀ fun i h => by
    simp [StdSimplex.weights_single, Ne.symm h]]
  simp [StdSimplex.weights_single]

-- The relative entropy from a point mass to the uniform strategy.
private theorem kl_single_uniform {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι) (i₀ : ι)
    (hp : ∀ i, p.weights i = (Fintype.card ι : ℝ)⁻¹) :
    kl (StdSimplex.single i₀) p = Real.log (Fintype.card ι) := by
  rw [kl, sum_single_mul i₀ fun i => Real.log ((StdSimplex.single (R := ℝ) i₀).weights i /
    p.weights i)]
  simp [StdSimplex.weights_single, hp]

-- A divergence bound from a strategy with positive entries bounds the entries of the second
-- strategy below.
private theorem exp_le_weights {ι : Type*} [Fintype ι] {p q : StdSimplex ℝ ι} {i : ι}
    (hp : 0 < p.weights i) (hq : ∀ i, 0 < q.weights i) {C : ℝ} (h : kl p q ≤ C) :
    Real.exp (-(C - ∑ i', p.weights i' * Real.log (p.weights i')) / p.weights i) ≤
      q.weights i := by
  have hkl : kl p q = ∑ i', p.weights i' * Real.log (p.weights i') -
      ∑ i', p.weights i' * Real.log (q.weights i') := by
    rw [kl, ← sum_sub_distrib]
    refine sum_congr rfl fun i' _ => ?_
    by_cases hp' : p.weights i' = 0
    · simp [hp']
    · rw [Real.log_div hp' (hq i').ne', mul_sub]
  have hterm : ∀ i', 0 ≤ -(p.weights i' * Real.log (q.weights i')) := fun i' =>
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (p.weights_nonneg i')
      (Real.log_nonpos (hq i').le (weights_le_one q i')))
  have hsingle := single_le_sum (fun i' _ => hterm i') (mem_univ i)
  rw [sum_neg_distrib] at hsingle
  rw [← Real.exp_log (hq i), Real.exp_le_exp, div_le_iff₀ hp]
  linarith

-- If the squared `ℓ¹` distance between `f k` and `g k` is at most `h k` and `h k → 0`, every
-- coordinate of `f k - g k` tends to `0`.
private theorem tendsto_sub_of_sq_le {ι : Type*} [Fintype ι] {f g : ℕ → ι → ℝ} {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (hfg : ∀ k, (∑ i, |f k i - g k i|) ^ 2 ≤ h k) (i : ι) :
    Tendsto (fun k => f k i - g k i) atTop (𝓝 0) := by
  have hs : Tendsto (fun k => Real.sqrt (h k)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hh
    rwa [Real.sqrt_zero] at this
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) hs
  exact (single_le_sum (fun i' _ => abs_nonneg (f k i' - g k i')) (mem_univ i)).trans
    ((le_abs_self _).trans (Real.abs_le_sqrt (hfg k)))

-- The Csiszár–Kullback–Pinsker inequality for mixed strategies.
private theorem sq_sum_abs_le_kl {ι : Type*} [Fintype ι] (p q : StdSimplex ℝ ι)
    (hq : ∀ i, 0 < q.weights i) : (∑ i, |p.weights i - q.weights i|) ^ 2 ≤ 2 * kl p q := by
  have := p.nonempty
  exact InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg (fun i => p.weights i)
    (fun i => q.weights i) (fun i => p.weights_nonneg i) hq p.total_of_fintype q.total_of_fintype

-- The relative entropy from a strategy to strategies converging to it tends to `0`.
private theorem tendsto_kl_of_tendsto {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)
    {w : ℕ → StdSimplex ℝ ι}
    (hw : ∀ i, Tendsto (fun n => (w n).weights i) atTop (𝓝 (p.weights i))) :
    Tendsto (fun n => kl p (w n)) atTop (𝓝 0) := by
  have hterm : ∀ i, Tendsto (fun n => p.weights i * Real.log (p.weights i / (w n).weights i))
      atTop (𝓝 0) := by
    intro i
    rcases (p.weights_nonneg i).lt_or_eq with hpi | hpi
    · have h := (((tendsto_const_nhds (x := p.weights i)).div (hw i) hpi.ne').log
        (div_ne_zero hpi.ne' hpi.ne')).const_mul (p.weights i)
      simp only [div_self hpi.ne', Real.log_one, mul_zero] at h
      exact h
    · simp only [← hpi, zero_mul]
      exact tendsto_const_nhds
  have h := tendsto_finsetSum (univ : Finset ι) fun i _ => hterm i
  simp only [sum_const_zero] at h
  exact h

-- Shifting a convergent subsequence by one step keeps the limit when the steps vanish.
private theorem tendsto_shift {ι : Type*} {p : ℕ → StdSimplex ℝ ι} {φ : ℕ → ℕ} {a : ι → ℝ}
    (hφ : StrictMono φ) (hp : ∀ i, Tendsto (fun n => (p (φ n)).weights i) atTop (𝓝 (a i)))
    (hgap : ∀ i, Tendsto (fun k => (p (k + 1)).weights i - (p k).weights i) atTop (𝓝 0))
    (i : ι) : Tendsto (fun n => (p (φ n + 1)).weights i) atTop (𝓝 (a i)) := by
  have := (hp i).add ((hgap i).comp hφ.tendsto_atTop)
  rw [add_zero] at this
  exact this.congr fun n => by simp

-- Along a subsequence on which a multiplicative update converges, together with the next step,
-- the payoffs of two actions with positive limits become equal.
private theorem tendsto_payoff_sub {ι : Type*} {p : ℕ → StdSimplex ℝ ι}
    {s : ℕ → ι → ℝ} {η : ℝ} (hη : η ≠ 0) (hp : ∀ k i, 0 < (p k).weights i)
    (hu : ∀ k, ∃ c : ℝ, ∀ i, (p (k + 1)).weights i = c * (p k).weights i * Real.exp (s k i / η))
    {φ : ℕ → ℕ} {a : ι → ℝ} {i i' : ι} (ha : 0 < a i) (ha' : 0 < a i')
    (hφ : ∀ i, Tendsto (fun n => (p (φ n)).weights i) atTop (𝓝 (a i)))
    (hφ1 : ∀ i, Tendsto (fun n => (p (φ n + 1)).weights i) atTop (𝓝 (a i))) :
    Tendsto (fun n => s (φ n) i - s (φ n) i') atTop (𝓝 0) := by
  choose γ hγ using fun k => exists_payoff_eq hη (hp k) (hp (k + 1)) (hu k)
  have h := ((((hφ1 i).log ha.ne').sub ((hφ i).log ha.ne')).sub
    (((hφ1 i').log ha'.ne').sub ((hφ i').log ha'.ne'))).const_mul η
  simp only [sub_self, mul_zero] at h
  exact h.congr fun n => by rw [hγ (φ n) i, hγ (φ n) i']; ring

/-- **Implicit multiplicative weights in a zero-sum matrix game.** Let $M$ and $N$ be finite
sets, $A$ a real $M \times N$ matrix and $\eta > 0$. In the zero-sum game with payoff
$x^{\top} A y = \sum_{i, j} x_i A_{ij} y_j$, the row player chooses a mixed strategy $x$, a
probability vector indexed by $M$, and maximizes the payoff, and the column player chooses a mixed
strategy $y$ indexed by $N$ and minimizes it. Let $(x_k, y_k)_{k \ge 0}$ be mixed strategies such
that $x_0$ and $y_0$ have positive entries and, for every $k$, $x_{k+1}(i)$ is proportional to
$x_k(i)\, e^{(A y_{k+1})_i / \eta}$ and $y_{k+1}(j)$ is proportional to
$y_k(j)\, e^{-(A^{\top} x_{k+1})_j / \eta}$. For mixed strategies write
$\mathrm{KL}(p \,\|\, q) = \sum_i p_i \log (p_i / q_i)$, with $0 \log 0 = 0$, and for pairs
$z = (x, y)$ and $w = (x', y')$ write
$D(z \,\|\, w) = \mathrm{KL}(x \,\|\, x') + \mathrm{KL}(y \,\|\, y')$ and $z_k = (x_k, y_k)$. Then:

1. for every pair $z = (x, y)$ of mixed strategies and every $k$,
   $$x^{\top} A y_{k+1} - x_{k+1}^{\top} A y =
     \eta \bigl(D(z \,\|\, z_k) - D(z \,\|\, z_{k+1}) - D(z_{k+1} \,\|\, z_k)\bigr);$$
2. for every $K$ and all mixed strategies $u$ and $v$, the total regret of each player is at
   most $\eta$ times the relative entropy from the comparison strategy to its start:
   $$\sum_{k < K} \bigl(u^{\top} A y_{k+1} - x_{k+1}^{\top} A y_{k+1}\bigr)
     \le \eta\, \mathrm{KL}(u \,\|\, x_0), \qquad
     \sum_{k < K} \bigl(x_{k+1}^{\top} A y_{k+1} - x_{k+1}^{\top} A v\bigr)
     \le \eta\, \mathrm{KL}(v \,\|\, y_0);$$
3. if $z^* = (x^*, y^*)$ is a Nash equilibrium of the game, that is,
   $x^{\top} A y^* \le x^{*\top} A y^* \le x^{*\top} A y$ for all mixed strategies $x$ and $y$,
   then $D(z^* \,\|\, z_{k+1}) \le D(z^* \,\|\, z_k) - D(z_{k+1} \,\|\, z_k)$ for every $k$;
4. for every $K \ge 1$, with the averages $\bar x_K = \frac1K \sum_{k=1}^K x_k$ and
   $\bar y_K = \frac1K \sum_{k=1}^K y_k$,
   $x^{\top} A \bar y_K - \bar x_K^{\top} A y \le \eta\, D(z \,\|\, z_0) / K$ for every pair
   $z = (x, y)$ of mixed strategies; and if $x_0$ and $y_0$ are uniform, then
   $(A \bar y_K)_i - (A^{\top} \bar x_K)_j \le \eta (\log |M| + \log |N|) / K$ for all $i$
   and $j$.

Source: item 1 at a Nash equilibrium, and item 3 which it gives, are the zero-sum matrix case of
Lemma 6.1 of [J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei, M. Rowland, P. Ortega, N. Burch,
T. Anthony, D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and K. Tuyls, *From Poincaré
Recurrence to Convergence in Imperfect Information Games: Finding Equilibrium via Regularization*,
arXiv:2002.08456v1, 2020][perolat2020poincare]. Derived here: item 1 for every pair of mixed
strategies and items 2 and 4, with their proofs. -/
theorem implicitMultiplicativeWeights_bounds {A : M → N → ℝ} {η : ℝ} (hη : 0 < η)
    {x : ℕ → StdSimplex ℝ M} {y : ℕ → StdSimplex ℝ N} (hx0 : ∀ i, 0 < (x 0).weights i)
    (hy0 : ∀ j, 0 < (y 0).weights j)
    (hxu : ∀ k, ∃ c : ℝ, ∀ i, (x (k + 1)).weights i =
      c * (x k).weights i * Real.exp ((∑ j, A i j * (y (k + 1)).weights j) / η))
    (hyu : ∀ k, ∃ d : ℝ, ∀ j, (y (k + 1)).weights j =
      d * (y k).weights j * Real.exp (-(∑ i, (x (k + 1)).weights i * A i j) / η)) :
    (∀ (u : StdSimplex ℝ M) (v : StdSimplex ℝ N) (k : ℕ),
      bilinPayoff A u (y (k + 1)) - bilinPayoff A (x (k + 1)) v =
        η * ((kl u (x k) + kl v (y k)) - (kl u (x (k + 1)) + kl v (y (k + 1))) -
          (kl (x (k + 1)) (x k) + kl (y (k + 1)) (y k)))) ∧
    ((∀ (u : StdSimplex ℝ M) (K : ℕ), ∑ k ∈ range K,
        (bilinPayoff A u (y (k + 1)) - bilinPayoff A (x (k + 1)) (y (k + 1))) ≤ η * kl u (x 0)) ∧
      ∀ (v : StdSimplex ℝ N) (K : ℕ), ∑ k ∈ range K,
        (bilinPayoff A (x (k + 1)) (y (k + 1)) - bilinPayoff A (x (k + 1)) v) ≤ η * kl v (y 0)) ∧
    (∀ (xs : StdSimplex ℝ M) (ys : StdSimplex ℝ N), IsBimatrixNash A (fun i j => -A i j) xs ys →
      ∀ k, kl xs (x (k + 1)) + kl ys (y (k + 1)) ≤
        kl xs (x k) + kl ys (y k) - (kl (x (k + 1)) (x k) + kl (y (k + 1)) (y k))) ∧
    (∀ K : ℕ, 0 < K → ∀ (u : StdSimplex ℝ M) (v : StdSimplex ℝ N),
      ∑ i, ∑ j, u.weights i * A i j * ((∑ k ∈ range K, (y (k + 1)).weights j) / K) -
          ∑ i, ∑ j, ((∑ k ∈ range K, (x (k + 1)).weights i) / K) * A i j * v.weights j ≤
        η * (kl u (x 0) + kl v (y 0)) / K) ∧
    ((∀ i, (x 0).weights i = (Fintype.card M : ℝ)⁻¹) →
      (∀ j, (y 0).weights j = (Fintype.card N : ℝ)⁻¹) → ∀ K : ℕ, 0 < K → ∀ i j,
        ∑ j', A i j' * ((∑ k ∈ range K, (y (k + 1)).weights j') / K) -
            ∑ i', ((∑ k ∈ range K, (x (k + 1)).weights i') / K) * A i' j ≤
          η * (Real.log (Fintype.card M) + Real.log (Fintype.card N)) / K) := by
  have hx := pos_of_update hx0 hxu
  have hy := pos_of_update hy0 hyu
  -- one step of each player
  have hrow : ∀ (u : StdSimplex ℝ M) (k : ℕ), bilinPayoff A u (y (k + 1)) -
      bilinPayoff A (x (k + 1)) (y (k + 1)) =
        η * (kl u (x k) - kl u (x (k + 1)) - kl (x (k + 1)) (x k)) := fun u k => by
    rw [bilinPayoff_eq_left, bilinPayoff_eq_left]
    exact step_identity hη.ne' (hx k) (hx (k + 1)) (hxu k) u
  have hcol : ∀ (v : StdSimplex ℝ N) (k : ℕ), bilinPayoff A (x (k + 1)) (y (k + 1)) -
      bilinPayoff A (x (k + 1)) v =
        η * (kl v (y k) - kl v (y (k + 1)) - kl (y (k + 1)) (y k)) := fun v k => by
    rw [bilinPayoff_eq_col A (x (k + 1)) (y (k + 1)), bilinPayoff_eq_col A (x (k + 1)) v]
    have := step_identity (s := fun j => -∑ i, (x (k + 1)).weights i * A i j) hη.ne' (hy k)
      (hy (k + 1)) (hyu k) v
    linarith
  -- the exact identity
  have hid : ∀ (u : StdSimplex ℝ M) (v : StdSimplex ℝ N) (k : ℕ),
      bilinPayoff A u (y (k + 1)) - bilinPayoff A (x (k + 1)) v =
        η * ((kl u (x k) + kl v (y k)) - (kl u (x (k + 1)) + kl v (y (k + 1))) -
          (kl (x (k + 1)) (x k) + kl (y (k + 1)) (y k))) := fun u v k => by
    linear_combination hrow u k + hcol v k
  -- the regret of each player
  have hregx : ∀ (u : StdSimplex ℝ M) (K : ℕ), ∑ k ∈ range K,
      (bilinPayoff A u (y (k + 1)) - bilinPayoff A (x (k + 1)) (y (k + 1))) ≤ η * kl u (x 0) :=
    fun u K => by simpa only [bilinPayoff_eq_left] using regret_le hη hx hxu u K
  have hregy : ∀ (v : StdSimplex ℝ N) (K : ℕ), ∑ k ∈ range K,
      (bilinPayoff A (x (k + 1)) (y (k + 1)) - bilinPayoff A (x (k + 1)) v) ≤ η * kl v (y 0) :=
    fun v K => by
      simpa only [bilinPayoff_eq_col, neg_sub_neg] using
        regret_le (s := fun k j => -∑ i, (x (k + 1)).weights i * A i j) hη hy hyu v K
  -- the averages
  have havg : ∀ K : ℕ, 0 < K → ∀ (u : StdSimplex ℝ M) (v : StdSimplex ℝ N),
      ∑ i, ∑ j, u.weights i * A i j * ((∑ k ∈ range K, (y (k + 1)).weights j) / K) -
          ∑ i, ∑ j, ((∑ k ∈ range K, (x (k + 1)).weights i) / K) * A i j * v.weights j ≤
        η * (kl u (x 0) + kl v (y 0)) / K := by
    intro K hK u v
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have e1 : ∑ i, ∑ j, u.weights i * A i j * ((∑ k ∈ range K, (y (k + 1)).weights j) / K) =
        (∑ k ∈ range K, bilinPayoff A u (y (k + 1))) / K := by
      rw [eq_comm]
      simp only [bilinPayoff]
      simp_rw [sum_div]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have e2 : ∑ i, ∑ j, ((∑ k ∈ range K, (x (k + 1)).weights i) / K) * A i j * v.weights j =
        (∑ k ∈ range K, bilinPayoff A (x (k + 1)) v) / K := by
      rw [eq_comm]
      simp only [bilinPayoff]
      simp_rw [sum_div]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    have h1 := hregx u K
    have h2 := hregy v K
    rw [sum_sub_distrib] at h1 h2
    rw [e1, e2, ← sub_div, div_le_div_iff_of_pos_right hK']
    linarith
  refine ⟨hid, ⟨hregx, hregy⟩, fun xs ys hNE k => ?_, havg, fun hxu0 hyu0 K hK i j => ?_⟩
  · -- every equilibrium attracts
    have h1 := hNE.1 (x (k + 1))
    have h2 := hNE.2 (y (k + 1))
    rw [bilinPayoff_neg, bilinPayoff_neg] at h2
    have := hid xs ys k
    have h0 : 0 ≤ η * ((kl xs (x k) + kl ys (y k)) - (kl xs (x (k + 1)) + kl ys (y (k + 1))) -
        (kl (x (k + 1)) (x k) + kl (y (k + 1)) (y k))) := by
      rw [← this]
      linarith
    have := (mul_nonneg_iff_of_pos_left hη).1 h0
    linarith
  · -- the duality gap from uniform starts, with point masses
    have h := havg K hK (StdSimplex.single i) (StdSimplex.single j)
    rw [kl_single_uniform (x 0) i hxu0, kl_single_uniform (y 0) j hyu0] at h
    have e1 : ∑ i', ∑ j', (StdSimplex.single (R := ℝ) i).weights i' * A i' j' *
          ((∑ k ∈ range K, (y (k + 1)).weights j') / K) =
        ∑ j', A i j' * ((∑ k ∈ range K, (y (k + 1)).weights j') / K) := by
      rw [← sum_single_mul i fun i' =>
        ∑ j', A i' j' * ((∑ k ∈ range K, (y (k + 1)).weights j') / K)]
      exact sum_congr rfl fun i' _ => by rw [mul_sum]; exact sum_congr rfl fun j' _ => by ring
    have e2 : ∑ i', ∑ j', ((∑ k ∈ range K, (x (k + 1)).weights i') / K) * A i' j' *
          (StdSimplex.single (R := ℝ) j).weights j' =
        ∑ i', ((∑ k ∈ range K, (x (k + 1)).weights i') / K) * A i' j := by
      refine sum_congr rfl fun i' _ => ?_
      rw [← sum_single_mul j fun j' => ((∑ k ∈ range K, (x (k + 1)).weights i') / K) * A i' j']
      exact sum_congr rfl fun j' _ => by ring
    rwa [e1, e2] at h

-- Along a multiplicative update, a coordinate tending to `0` cannot gain on a coordinate with a
-- positive limit: the limit of the difference of their payoffs is not positive.
private theorem le_zero_of_tendsto {ι : Type*} {p : ℕ → StdSimplex ℝ ι} {s : ℕ → ι → ℝ} {η : ℝ}
    (hη : 0 < η) (hp : ∀ k i, 0 < (p k).weights i)
    (hu : ∀ k, ∃ c : ℝ, ∀ i, (p (k + 1)).weights i = c * (p k).weights i * Real.exp (s k i / η))
    {i i₀ : ι} {α g : ℝ} (hα : 0 < α) (hi : Tendsto (fun k => (p k).weights i) atTop (𝓝 0))
    (hi₀ : Tendsto (fun k => (p k).weights i₀) atTop (𝓝 α))
    (hg : Tendsto (fun k => s k i - s k i₀) atTop (𝓝 g)) : g ≤ 0 := by
  by_contra hg0
  push Not at hg0
  choose γ hγ using fun k => exists_payoff_eq hη.ne' (hp k) (hp (k + 1)) (hu k)
  have hi₀1 : Tendsto (fun k => (p (k + 1)).weights i₀) atTop (𝓝 α) :=
    (tendsto_add_atTop_iff_nat 1).2 hi₀
  have hlog : Tendsto (fun k => Real.log ((p (k + 1)).weights i) - Real.log ((p k).weights i))
      atTop (𝓝 (g / η)) := by
    have h0 : Tendsto (fun k => Real.log ((p (k + 1)).weights i₀) - Real.log ((p k).weights i₀))
        atTop (𝓝 0) := by
      have := (hi₀1.log hα.ne').sub (hi₀.log hα.ne')
      rwa [sub_self] at this
    have := (hg.div_const η).add h0
    rw [add_zero] at this
    refine this.congr fun k => ?_
    rw [hγ k i, hγ k i₀]
    field_simp
    ring
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlog.eventually (lt_mem_nhds (div_pos hg0 hη)))
  have hmono : ∀ d, (p K).weights i ≤ (p (K + d)).weights i := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have h := hK (K + d) (Nat.le_add_right K d)
      rw [sub_pos, Real.log_lt_log_iff (hp _ i) (hp _ i)] at h
      exact ih.trans h.le
  have hlim : (p K).weights i ≤ 0 := by
    refine ge_of_tendsto hi (eventually_atTop.2 ⟨K, fun k hk => ?_⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hmono d
  linarith [hp K i]

-- A nonnegative sequence that grows at most by the terms of a summable sequence, and tends to `0`
-- along a subsequence, tends to `0`.
private theorem tendsto_zero_of_le_add {f e : ℕ → ℝ} (h0 : ∀ k, 0 ≤ f k) (he0 : ∀ k, 0 ≤ e k)
    (he : Summable e) (hf : ∀ k, f (k + 1) ≤ f k + e k) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (f ∘ φ) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hle : ∀ m d, f (m + d) ≤ f m + ∑' l, e (l + m) := by
    intro m d
    have h1 : f (m + d) ≤ f m + ∑ l ∈ range d, e (l + m) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, sum_range_succ, add_comm d m]
        linarith [hf (m + d)]
    have h2 : ∑ l ∈ range d, e (l + m) ≤ ∑' l, e (l + m) :=
      ((summable_nat_add_iff m).2 he).sum_le_tsum _ fun l _ => he0 _
    linarith
  have hT := (hlim.add ((tendsto_sum_nat_add e).comp hφ.tendsto_atTop))
  rw [add_zero] at hT
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hT ε hε
  refine ⟨φ n, fun k hk => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := hn n le_rfl
  have hT0 : 0 ≤ ∑' l, e (l + φ n) := tsum_nonneg fun l => he0 _
  simp only [Function.comp_apply, Real.dist_eq, sub_zero] at h ⊢
  rw [abs_of_nonneg (h0 _)]
  rw [abs_of_nonneg (add_nonneg (h0 _) hT0)] at h
  exact (hle (φ n) d).trans_lt h

/-- **Last-iterate convergence of implicit multiplicative weights.** Let $M$ and $N$ be finite
sets, $A$ a real $M \times N$ matrix and $\eta > 0$. In the zero-sum game with payoff
$x^{\top} A y = \sum_{i, j} x_i A_{ij} y_j$, the row player chooses a mixed strategy $x$, a
probability vector indexed by $M$, and maximizes the payoff, and the column player chooses a mixed
strategy $y$ indexed by $N$ and minimizes it; a Nash equilibrium is a pair $(x^*, y^*)$ with
$x^{\top} A y^* \le x^{*\top} A y^* \le x^{*\top} A y$ for all mixed strategies $x$ and $y$. Let
$(x_k, y_k)_{k \ge 0}$ be mixed strategies such that $x_0$ and $y_0$ have positive entries and,
for every $k$, $x_{k+1}(i)$ is proportional to $x_k(i)\, e^{(A y_{k+1})_i / \eta}$ and
$y_{k+1}(j)$ is proportional to $y_k(j)\, e^{-(A^{\top} x_{k+1})_j / \eta}$. Then there is a Nash
equilibrium $(\bar x, \bar y)$ such that $x_k \to \bar x$ and $y_k \to \bar y$ as $k \to \infty$,
and every Nash equilibrium $(x, y)$ has $\bar x_i > 0$ whenever $x_i > 0$ and $\bar y_j > 0$
whenever $y_j > 0$.

Source: derived here, with its proof. [J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei, M.
Rowland, P. Ortega, N. Burch, T. Anthony, D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and K.
Tuyls, *From Poincaré Recurrence to Convergence in Imperfect Information Games: Finding Equilibrium
via Regularization*, arXiv:2002.08456v1, 2020][perolat2020poincare], Theorem 6.1 and the remark
after it, prove convergence to a Nash equilibrium in monotone sequential games all of whose Nash
equilibria are interior, and conjecture that this assumption is not needed; the theorem is that
statement for zero-sum matrix games. -/
theorem implicitMultiplicativeWeights_tendsto {A : M → N → ℝ} {η : ℝ} (hη : 0 < η)
    {x : ℕ → StdSimplex ℝ M} {y : ℕ → StdSimplex ℝ N} (hx0 : ∀ i, 0 < (x 0).weights i)
    (hy0 : ∀ j, 0 < (y 0).weights j)
    (hxu : ∀ k, ∃ c : ℝ, ∀ i, (x (k + 1)).weights i =
      c * (x k).weights i * Real.exp ((∑ j, A i j * (y (k + 1)).weights j) / η))
    (hyu : ∀ k, ∃ d : ℝ, ∀ j, (y (k + 1)).weights j =
      d * (y k).weights j * Real.exp (-(∑ i, (x (k + 1)).weights i * A i j) / η)) :
    ∃ (xs : StdSimplex ℝ M) (ys : StdSimplex ℝ N),
      IsBimatrixNash A (fun i j => -A i j) xs ys ∧
      (∀ (x' : StdSimplex ℝ M) (y' : StdSimplex ℝ N), IsBimatrixNash A (fun i j => -A i j) x' y' →
        (∀ i, 0 < x'.weights i → 0 < xs.weights i) ∧ ∀ j, 0 < y'.weights j → 0 < ys.weights j) ∧
      Tendsto (fun k i => (x k).weights i) atTop (𝓝 fun i => xs.weights i) ∧
      Tendsto (fun k j => (y k).weights j) atTop (𝓝 fun j => ys.weights j) := by
  have hbd := implicitMultiplicativeWeights_bounds hη hx0 hy0 hxu hyu
  have hid := hbd.1
  have hattr := hbd.2.2.1
  have hx := pos_of_update hx0 hxu
  have hy := pos_of_update hy0 hyu
  have := (x 0).nonempty
  have := (y 0).nonempty
  -- a strictly complementary equilibrium, of value `v`
  obtain ⟨xs, ys, hNE, hcx, hcy, hmax⟩ :=
    StrictlyComplementaryEquilibrium.exists_strictly_complementary_equilibrium A
  set v := bilinPayoff A xs ys with hv
  have hrow_s : ∀ i, ∑ j, A i j * ys.weights j ≤ v := fun i => by
    have h := hNE.1 (StdSimplex.single i)
    rwa [bilinPayoff_eq_left, sum_single_mul i fun i' => ∑ j, A i' j * ys.weights j] at h
  have hcol_s : ∀ j, v ≤ ∑ i, xs.weights i * A i j := fun j => by
    have h := hNE.2 (StdSimplex.single j)
    rw [bilinPayoff_neg, bilinPayoff_neg, neg_le_neg_iff,
      bilinPayoff_eq_right A xs (StdSimplex.single j),
      sum_single_mul j fun j' => ∑ i, xs.weights i * A i j'] at h
    exact h
  -- the divergence from the equilibrium and the steps
  set D : ℕ → ℝ := fun k => kl xs (x k) + kl ys (y k) with hD
  set E : ℕ → ℝ := fun k => kl (x (k + 1)) (x k) + kl (y (k + 1)) (y k) with hE
  have hD0 : ∀ k, 0 ≤ D k := fun k => add_nonneg (kl_nonneg _ _ (hx k)) (kl_nonneg _ _ (hy k))
  have hE0 : ∀ k, 0 ≤ E k := fun k =>
    add_nonneg (kl_nonneg _ _ (hx k)) (kl_nonneg _ _ (hy k))
  have hstep : ∀ k, D (k + 1) ≤ D k - E k := hattr xs ys hNE
  have hDle : ∀ k, D k ≤ D 0 := fun k =>
    (antitone_nat_of_succ_le fun k => (hstep k).trans (by linarith [hE0 k])) (Nat.zero_le k)
  have hEsum : ∀ K, ∑ k ∈ range K, E k ≤ D 0 := by
    have htel : ∀ K, ∑ k ∈ range K, E k ≤ D 0 - D K := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ]
        linarith [hstep K]
    exact fun K => (htel K).trans (by linarith [hD0 K])
  have hEt : Tendsto E atTop (𝓝 0) := (summable_of_sum_range_le hE0 hEsum).tendsto_atTop_zero
  -- consecutive iterates get close
  have hgap_x : ∀ i, Tendsto (fun k => (x (k + 1)).weights i - (x k).weights i) atTop (𝓝 0) :=
    tendsto_sub_of_sq_le (h := fun k => 2 * E k) (by simpa using hEt.const_mul 2) fun k =>
      (sq_sum_abs_le_kl (x (k + 1)) (x k) (hx k)).trans
        (by nlinarith [kl_nonneg (y (k + 1)) (y k) (hy k)])
  have hgap_y : ∀ j, Tendsto (fun k => (y (k + 1)).weights j - (y k).weights j) atTop (𝓝 0) :=
    tendsto_sub_of_sq_le (h := fun k => 2 * E k) (by simpa using hEt.const_mul 2) fun k =>
      (sq_sum_abs_le_kl (y (k + 1)) (y k) (hy k)).trans
        (by nlinarith [kl_nonneg (x (k + 1)) (x k) (hx k)])
  -- the entries in the supports of the equilibrium stay above positive bounds
  set lx : M → ℝ := fun i =>
    Real.exp (-(D 0 - ∑ i', xs.weights i' * Real.log (xs.weights i')) / xs.weights i)
  set ly : N → ℝ := fun j =>
    Real.exp (-(D 0 - ∑ j', ys.weights j' * Real.log (ys.weights j')) / ys.weights j)
  have hlx : ∀ k i, 0 < xs.weights i → lx i ≤ (x k).weights i := fun k i hi =>
    exp_le_weights hi (hx k) (by linarith [hDle k, kl_nonneg ys (y k) (hy k)])
  have hly : ∀ k j, 0 < ys.weights j → ly j ≤ (y k).weights j := fun k j hj =>
    exp_le_weights hj (hy k) (by linarith [hDle k, kl_nonneg xs (x k) (hx k)])
  -- the gaps to the value are summable, so is the mass outside the supports
  set gx : ℕ → ℝ := fun k => v - bilinPayoff A (x (k + 1)) ys with hgx
  set gy : ℕ → ℝ := fun k => bilinPayoff A xs (y (k + 1)) - v with hgy
  have hgx0 : ∀ k, 0 ≤ gx k := fun k => sub_nonneg.2 (hNE.1 _)
  have hgy0 : ∀ k, 0 ≤ gy k := fun k => by
    have h := hNE.2 (y (k + 1))
    rw [bilinPayoff_neg, bilinPayoff_neg, neg_le_neg_iff] at h
    exact sub_nonneg.2 h
  have hgsum : ∀ K, ∑ k ∈ range K, (gx k + gy k) ≤ η * D 0 := by
    have htel : ∀ K, ∑ k ∈ range K, (gx k + gy k) ≤ η * (D 0 - D K) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ]
        have h : bilinPayoff A xs (y (K + 1)) - bilinPayoff A (x (K + 1)) ys =
            η * (D K - D (K + 1) - E K) := hid xs ys K
        have e : gx K + gy K = bilinPayoff A xs (y (K + 1)) - bilinPayoff A (x (K + 1)) ys := by
          simp only [hgx, hgy]
          ring
        nlinarith [mul_nonneg hη.le (hE0 K)]
    exact fun K => (htel K).trans (by nlinarith [mul_nonneg hη.le (hD0 K)])
  have hgxs : Summable gx := summable_of_sum_range_le hgx0 fun K =>
    (sum_le_sum fun k _ => le_add_of_nonneg_right (hgy0 k)).trans (hgsum K)
  have hgys : Summable gy := summable_of_sum_range_le hgy0 fun K =>
    (sum_le_sum fun k _ => le_add_of_nonneg_left (hgx0 k)).trans (hgsum K)
  have hgx_eq : ∀ k, gx k = ∑ i, (x (k + 1)).weights i * (v - ∑ j, A i j * ys.weights j) :=
    fun k => by
      simp only [hgx, bilinPayoff_eq_left, mul_sub, sum_sub_distrib, ← sum_mul,
        (x (k + 1)).total_of_fintype, one_mul]
  have hgy_eq : ∀ k, gy k = ∑ j, (y (k + 1)).weights j * (∑ i, xs.weights i * A i j - v) :=
    fun k => by
      simp only [hgy, bilinPayoff_eq_right, mul_sub, sum_sub_distrib, ← sum_mul,
        (y (k + 1)).total_of_fintype, one_mul]
  have hrow_lt : ∀ i, xs.weights i = 0 → ∑ j, A i j * ys.weights j < v := fun i hi =>
    lt_of_le_of_ne (hrow_s i) fun h => (lt_irrefl (0 : ℝ)) (hi ▸ (hcx i).2 h)
  have hcol_lt : ∀ j, ys.weights j = 0 → v < ∑ i, xs.weights i * A i j := fun j hj =>
    lt_of_le_of_ne (hcol_s j) fun h => (lt_irrefl (0 : ℝ)) (hj ▸ (hcy j).2 h.symm)
  have hsx : ∀ i, xs.weights i = 0 → Summable fun k => (x (k + 1)).weights i := by
    intro i hi
    have hc := sub_pos.2 (hrow_lt i hi)
    refine Summable.of_nonneg_of_le (fun k => (x (k + 1)).weights_nonneg i) (fun k => ?_)
      (hgxs.div_const (v - ∑ j, A i j * ys.weights j))
    rw [le_div_iff₀ hc, hgx_eq]
    exact single_le_sum (f := fun i' => (x (k + 1)).weights i' *
      (v - ∑ j, A i' j * ys.weights j)) (fun i' _ => mul_nonneg ((x (k + 1)).weights_nonneg i')
        (sub_nonneg.2 (hrow_s i'))) (mem_univ i)
  have hsy : ∀ j, ys.weights j = 0 → Summable fun k => (y (k + 1)).weights j := by
    intro j hj
    have hc := sub_pos.2 (hcol_lt j hj)
    refine Summable.of_nonneg_of_le (fun k => (y (k + 1)).weights_nonneg j) (fun k => ?_)
      (hgys.div_const (∑ i, xs.weights i * A i j - v))
    rw [le_div_iff₀ hc, hgy_eq]
    exact single_le_sum (f := fun j' => (y (k + 1)).weights j' *
      (∑ i, xs.weights i * A i j' - v)) (fun j' _ => mul_nonneg ((y (k + 1)).weights_nonneg j')
        (sub_nonneg.2 (hcol_s j'))) (mem_univ j)
  have htx0 : ∀ i, xs.weights i = 0 → Tendsto (fun k => (x k).weights i) atTop (𝓝 0) :=
    fun i hi => (tendsto_add_atTop_iff_nat 1).1 (hsx i hi).tendsto_atTop_zero
  have hty0 : ∀ j, ys.weights j = 0 → Tendsto (fun k => (y k).weights j) atTop (𝓝 0) :=
    fun j hj => (tendsto_add_atTop_iff_nat 1).1 (hsy j hj).tendsto_atTop_zero
  -- a limit point
  set lox : M → ℝ := fun i => if 0 < xs.weights i then lx i else 0
  set loy : N → ℝ := fun j => if 0 < ys.weights j then ly j else 0
  have hlox : ∀ k i, lox i ≤ (x k).weights i := fun k i => by
    simp only [lox]
    split_ifs with h
    · exact hlx k i h
    · exact (x k).weights_nonneg i
  have hloy : ∀ k j, loy j ≤ (y k).weights j := fun k j => by
    simp only [loy]
    split_ifs with h
    · exact hly k j h
    · exact (y k).weights_nonneg j
  obtain ⟨⟨a, b⟩, hab, φ, hφ, hlim⟩ :=
    (isCompact_Icc (a := (lox, loy)) (b := (1, 1))).tendsto_subseq
      (x := fun k => ((fun i => (x k).weights i), fun j => (y k).weights j))
      (fun k => ⟨⟨fun i => hlox k i, fun j => hloy k j⟩,
        ⟨fun i => weights_le_one _ i, fun j => weights_le_one _ j⟩⟩)
  have hxφ : ∀ i, Tendsto (fun n => (x (φ n)).weights i) atTop (𝓝 (a i)) := fun i =>
    tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hlim) i
  have hyφ : ∀ j, Tendsto (fun n => (y (φ n)).weights j) atTop (𝓝 (b j)) := fun j =>
    tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hlim) j
  have hapos : ∀ i, 0 < xs.weights i → 0 < a i := fun i hi => by
    have h := hab.1.1 i
    simp only [lox, hi, ↓reduceIte] at h
    exact (Real.exp_pos _).trans_le h
  have hbpos : ∀ j, 0 < ys.weights j → 0 < b j := fun j hj => by
    have h := hab.1.2 j
    simp only [loy, hj, ↓reduceIte] at h
    exact (Real.exp_pos _).trans_le h
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    ge_of_tendsto (hxφ i) (Eventually.of_forall fun n => (x (φ n)).weights_nonneg i)
  have hb0 : ∀ j, 0 ≤ b j := fun j =>
    ge_of_tendsto (hyφ j) (Eventually.of_forall fun n => (y (φ n)).weights_nonneg j)
  have hazero : ∀ i, xs.weights i = 0 → a i = 0 := fun i hi =>
    tendsto_nhds_unique (hxφ i) ((htx0 i hi).comp hφ.tendsto_atTop)
  have hbzero : ∀ j, ys.weights j = 0 → b j = 0 := fun j hj =>
    tendsto_nhds_unique (hyφ j) ((hty0 j hj).comp hφ.tendsto_atTop)
  have hxφ1 := tendsto_shift hφ hxφ hgap_x
  have hyφ1 := tendsto_shift hφ hyφ hgap_y
  have hasum : ∑ i, a i = 1 :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => hxφ i)
      (tendsto_const_nhds.congr fun n => ((x (φ n)).total_of_fintype).symm)
  have hbsum : ∑ j, b j = 1 :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => hyφ j)
      (tendsto_const_nhds.congr fun n => ((y (φ n)).total_of_fintype).symm)
  set xb := StdSimplex.ofWeights a ha0 hasum
  set yb := StdSimplex.ofWeights b hb0 hbsum
  have hxb : ∀ i, xb.weights i = a i := StdSimplex.ofWeights_weights _ _ _
  have hyb : ∀ j, yb.weights j = b j := StdSimplex.ofWeights_weights _ _ _
  -- rows in the support earn the value against the limit point, and columns give it
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < xs.weights i := by
    by_contra h
    push Not at h
    have h1 := xs.total_of_fintype
    have : ∑ i, xs.weights i = 0 :=
      sum_eq_zero fun i _ => le_antisymm (h i) (xs.weights_nonneg i)
    linarith
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < ys.weights j := by
    by_contra h
    push Not at h
    have h1 := ys.total_of_fintype
    have : ∑ j, ys.weights j = 0 :=
      sum_eq_zero fun j _ => le_antisymm (h j) (ys.weights_nonneg j)
    linarith
  have hrow_eq : ∀ i, 0 < xs.weights i → ∑ j, A i j * b j = ∑ j, A i₀ j * b j := by
    intro i hi
    have h1 : Tendsto (fun n => ∑ j, A i j * (y (φ n + 1)).weights j -
        ∑ j, A i₀ j * (y (φ n + 1)).weights j) atTop
        (𝓝 (∑ j, A i j * b j - ∑ j, A i₀ j * b j)) :=
      (tendsto_finsetSum _ fun j _ => (hyφ1 j).const_mul _).sub
        (tendsto_finsetSum _ fun j _ => (hyφ1 j).const_mul _)
    linarith [tendsto_nhds_unique h1
      (tendsto_payoff_sub hη.ne' hx hxu (hapos i hi) (hapos i₀ hi₀) hxφ hxφ1)]
  have hcol_eq : ∀ j, 0 < ys.weights j → ∑ i, a i * A i j = ∑ i, a i * A i j₀ := by
    intro j hj
    have h1 : Tendsto (fun n => -∑ i, (x (φ n + 1)).weights i * A i j -
        -∑ i, (x (φ n + 1)).weights i * A i j₀) atTop
        (𝓝 (-∑ i, a i * A i j - -∑ i, a i * A i j₀)) :=
      (tendsto_finsetSum _ fun i _ => (hxφ1 i).mul_const _).neg.sub
        (tendsto_finsetSum _ fun i _ => (hxφ1 i).mul_const _).neg
    linarith [tendsto_nhds_unique h1
      (tendsto_payoff_sub hη.ne' hy hyu (hbpos j hj) (hbpos j₀ hj₀) hyφ hyφ1)]
  have hgyφ : Tendsto (fun n => gy (φ n)) atTop (𝓝 0) :=
    hgys.tendsto_atTop_zero.comp hφ.tendsto_atTop
  have hgxφ : Tendsto (fun n => gx (φ n)) atTop (𝓝 0) :=
    hgxs.tendsto_atTop_zero.comp hφ.tendsto_atTop
  have hrow_v : ∀ i, 0 < xs.weights i → ∑ j, A i j * b j = v := by
    have h1 : Tendsto (fun n => gy (φ n)) atTop
        (𝓝 (∑ i, xs.weights i * ∑ j, A i j * b j - v)) := by
      have := ((tendsto_finsetSum univ fun i _ => (tendsto_finsetSum univ fun j _ =>
        (hyφ1 j).const_mul (A i j)).const_mul (xs.weights i)).sub_const v)
      refine this.congr fun n => ?_
      simp only [hgy, bilinPayoff_eq_left]
    have h2 := tendsto_nhds_unique h1 hgyφ
    have h3 : ∑ i, xs.weights i * ∑ j, A i j * b j = ∑ j, A i₀ j * b j := by
      rw [← one_mul (∑ j, A i₀ j * b j), ← xs.total_of_fintype, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rcases (xs.weights_nonneg i).lt_or_eq with hi | hi
      · rw [hrow_eq i hi]
      · rw [← hi, zero_mul, zero_mul]
    intro i hi
    rw [hrow_eq i hi]
    linarith
  have hcol_v : ∀ j, 0 < ys.weights j → ∑ i, a i * A i j = v := by
    have h1 : Tendsto (fun n => gx (φ n)) atTop
        (𝓝 (v - ∑ j, ys.weights j * ∑ i, a i * A i j)) := by
      have := ((tendsto_finsetSum univ fun j _ => (tendsto_finsetSum univ fun i _ =>
        (hxφ1 i).mul_const (A i j)).const_mul (ys.weights j)).const_sub v)
      refine this.congr fun n => ?_
      simp only [hgx, bilinPayoff_eq_right]
    have h2 := tendsto_nhds_unique h1 hgxφ
    have h3 : ∑ j, ys.weights j * ∑ i, a i * A i j = ∑ i, a i * A i j₀ := by
      rw [← one_mul (∑ i, a i * A i j₀), ← ys.total_of_fintype, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rcases (ys.weights_nonneg j).lt_or_eq with hj | hj
      · rw [hcol_eq j hj]
      · rw [← hj, zero_mul, zero_mul]
    intro j hj
    rw [hcol_eq j hj]
    linarith
  -- the divergence from the limit point tends to `0`
  set Db : ℕ → ℝ := fun k => kl xb (x k) + kl yb (y k) with hDb
  have hDb0 : ∀ k, 0 ≤ Db k := fun k => add_nonneg (kl_nonneg _ _ (hx k)) (kl_nonneg _ _ (hy k))
  set ex : ℕ → ℝ := fun k => ∑ i, (x (k + 1)).weights i * |∑ j, A i j * b j - v| with hex
  set ey : ℕ → ℝ := fun k => ∑ j, (y (k + 1)).weights j * |∑ i, a i * A i j - v| with hey
  have hex0 : ∀ k, 0 ≤ ex k := fun k =>
    sum_nonneg fun i _ => mul_nonneg ((x (k + 1)).weights_nonneg i) (abs_nonneg _)
  have hey0 : ∀ k, 0 ≤ ey k := fun k =>
    sum_nonneg fun j _ => mul_nonneg ((y (k + 1)).weights_nonneg j) (abs_nonneg _)
  have hexs : Summable ex := by
    refine summable_sum fun i _ => ?_
    rcases (xs.weights_nonneg i).lt_or_eq with hi | hi
    · simp only [hrow_v i hi, sub_self, abs_zero, mul_zero]
      exact summable_zero
    · exact (hsx i hi.symm).mul_right _
  have heys : Summable ey := by
    refine summable_sum fun j _ => ?_
    rcases (ys.weights_nonneg j).lt_or_eq with hj | hj
    · simp only [hcol_v j hj, sub_self, abs_zero, mul_zero]
      exact summable_zero
    · exact (hsy j hj.symm).mul_right _
  have hDbstep : ∀ k, Db (k + 1) ≤ Db k + (ex k + ey k) / η := by
    intro k
    have h := hid xb yb k
    have h1 : bilinPayoff A (x (k + 1)) yb ≤ v + ex k := by
      rw [bilinPayoff_eq_left]
      simp only [hyb]
      have e : v = ∑ i, (x (k + 1)).weights i * v := by
        rw [← sum_mul, (x (k + 1)).total_of_fintype, one_mul]
      rw [e, hex, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (∑ j, A i j * b j - v)])
        ((x (k + 1)).weights_nonneg i)
    have h2 : v - ey k ≤ bilinPayoff A xb (y (k + 1)) := by
      rw [bilinPayoff_eq_right]
      simp only [hxb]
      have e : v = ∑ j, (y (k + 1)).weights j * v := by
        rw [← sum_mul, (y (k + 1)).total_of_fintype, one_mul]
      rw [e, hey, ← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (∑ i, a i * A i j - v)])
        ((y (k + 1)).weights_nonneg j)
    have hEk : 0 ≤ kl (x (k + 1)) (x k) + kl (y (k + 1)) (y k) := hE0 k
    have key : (kl xb (x (k + 1)) + kl yb (y (k + 1)) - (kl xb (x k) + kl yb (y k))) * η ≤
        ex k + ey k := by nlinarith [mul_nonneg hη.le hEk]
    have := (le_div_iff₀ hη).2 key
    simp only [hDb]
    linarith
  have hDbφ : Tendsto (Db ∘ φ) atTop (𝓝 0) := by
    have h1 := tendsto_kl_of_tendsto xb (w := fun n => x (φ n)) fun i => by rw [hxb]; exact hxφ i
    have h2 := tendsto_kl_of_tendsto yb (w := fun n => y (φ n)) fun j => by rw [hyb]; exact hyφ j
    have := h1.add h2
    rw [add_zero] at this
    exact this
  have hDbt := tendsto_zero_of_le_add hDb0 (fun k => div_nonneg (add_nonneg (hex0 k) (hey0 k))
    hη.le) ((hexs.add heys).div_const η) hDbstep hφ hDbφ
  have hxt : ∀ i, Tendsto (fun k => (x k).weights i) atTop (𝓝 (a i)) := fun i => by
    have := tendsto_sub_of_sq_le (f := fun _ i => xb.weights i) (g := fun k i => (x k).weights i)
      (h := fun k => 2 * Db k) (by simpa using hDbt.const_mul 2) (fun k =>
        (sq_sum_abs_le_kl xb (x k) (hx k)).trans
          (by nlinarith [kl_nonneg yb (y k) (hy k)])) i
    have := (tendsto_const_nhds (x := xb.weights i)).sub this
    simpa [hxb] using this
  have hyt : ∀ j, Tendsto (fun k => (y k).weights j) atTop (𝓝 (b j)) := fun j => by
    have := tendsto_sub_of_sq_le (f := fun _ j => yb.weights j) (g := fun k j => (y k).weights j)
      (h := fun k => 2 * Db k) (by simpa using hDbt.const_mul 2) (fun k =>
        (sq_sum_abs_le_kl yb (y k) (hy k)).trans
          (by nlinarith [kl_nonneg xb (x k) (hx k)])) j
    have := (tendsto_const_nhds (x := yb.weights j)).sub this
    simpa [hyb] using this
  -- no row outside the support beats the value, no column outside the support gives less
  have hrow_le : ∀ i, ∑ j, A i j * b j ≤ v := by
    intro i
    rcases (xs.weights_nonneg i).lt_or_eq with hi | hi
    · exact (hrow_v i hi).le
    have hg := le_zero_of_tendsto (s := fun k i => ∑ j, A i j * (y (k + 1)).weights j) hη hx hxu
      (hapos i₀ hi₀) (htx0 i hi.symm) (hxt i₀)
      ((tendsto_finsetSum _ fun j _ => ((tendsto_add_atTop_iff_nat 1).2 (hyt j)).const_mul _).sub
        (tendsto_finsetSum _ fun j _ => ((tendsto_add_atTop_iff_nat 1).2 (hyt j)).const_mul _))
    rw [hrow_v i₀ hi₀] at hg
    linarith
  have hcol_ge : ∀ j, v ≤ ∑ i, a i * A i j := by
    intro j
    rcases (ys.weights_nonneg j).lt_or_eq with hj | hj
    · exact (hcol_v j hj).ge
    have hg := le_zero_of_tendsto (s := fun k j => -∑ i, (x (k + 1)).weights i * A i j) hη hy hyu
      (hbpos j₀ hj₀) (hty0 j hj.symm) (hyt j₀)
      ((tendsto_finsetSum _ fun i _ =>
        ((tendsto_add_atTop_iff_nat 1).2 (hxt i)).mul_const _).neg.sub
        (tendsto_finsetSum _ fun i _ =>
          ((tendsto_add_atTop_iff_nat 1).2 (hxt i)).mul_const _).neg)
    rw [hcol_v j₀ hj₀] at hg
    linarith
  -- the limit is a Nash equilibrium
  have hvb : bilinPayoff A xb yb = v := by
    rw [bilinPayoff_eq_left]
    simp only [hxb, hyb]
    rw [← one_mul v, ← hasum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rcases (xs.weights_nonneg i).lt_or_eq with hi | hi
    · rw [hrow_v i hi]
    · rw [hazero i hi.symm, zero_mul, zero_mul]
  have hNEb : IsBimatrixNash A (fun i j => -A i j) xb yb := by
    refine ⟨fun p => ?_, fun q => ?_⟩
    · rw [hvb, bilinPayoff_eq_left]
      simp only [hyb]
      calc ∑ i, p.weights i * ∑ j, A i j * b j ≤ ∑ i, p.weights i * v :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow_le i) (p.weights_nonneg i)
        _ = v := by rw [← sum_mul, p.total_of_fintype, one_mul]
    · rw [bilinPayoff_neg, bilinPayoff_neg, neg_le_neg_iff, hvb, bilinPayoff_eq_right]
      simp only [hxb]
      calc v = ∑ j, q.weights j * v := by rw [← sum_mul, q.total_of_fintype, one_mul]
        _ ≤ ∑ j, q.weights j * ∑ i, a i * A i j :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol_ge j) (q.weights_nonneg j)
  refine ⟨xb, yb, hNEb, fun x' y' h => ⟨fun i hi => ?_, fun j hj => ?_⟩,
    tendsto_pi_nhds.2 fun i => by simpa [hxb] using hxt i,
    tendsto_pi_nhds.2 fun j => by simpa [hyb] using hyt j⟩
  · rw [hxb]
    exact hapos i ((hmax x' y' h).1 i hi)
  · rw [hyb]
    exact hbpos j ((hmax x' y' h).2 j hj)

end MathlibExt.GameTheory.ImplicitMultiplicativeWeights
