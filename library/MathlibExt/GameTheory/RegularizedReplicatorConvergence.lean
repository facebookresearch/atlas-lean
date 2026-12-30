/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import MathlibExt.InformationTheory.Pinsker

/-!
# Entropy-regularized replicator dynamics in zero-sum games

Two players play a zero-sum matrix game with payoff matrix `A`, and each adds to its payoff an
entropy penalty `-η log (x i / μ i)` relative to a vector of positive reference weights. For `η > 0`
and nonempty action sets, the regularized game has exactly one equilibrium. Running replicator
dynamics on the regularized payoffs, the sum `H` of the relative entropies from an equilibrium of
the regularized game to the current strategies has derivative `-η` times the sum of the four
relative entropies between the equilibrium and the current strategies. For `η ≥ 0`, `H` decays at
least as fast as `e^{-η t}`, and so does the squared `ℓ¹` distance to the equilibrium; for `η > 0`,
every solution converges to the equilibrium. The dynamics, the uniqueness of the equilibrium, the
exponential decay of `H` and the convergence are in the work of Perolat et al. listed below (not
read; unverified); the identity for the derivative of `H` and the `ℓ¹` bound are derived here.

## Main definitions

* `IsSolution`: a solution of the entropy-regularized replicator dynamics on `[0, ∞)`.
* `IsEquilibrium`: an equilibrium of the entropy-regularized game, with positive entries.

## Main results

* `existsUnique_isEquilibrium`: for `η > 0`, nonempty action sets and positive reference
  weights, the regularized game has exactly one equilibrium.
* `regularizedReplicator_convergence`: the derivative of `H`, its exponential decay and the
  `ℓ¹` bound, and, for `η > 0`, convergence to the equilibrium.

## Implementation notes

The payoffs `rowPayoff`, `colPayoff` and the relative entropy `relEntropy` are undocumented
helpers. The equilibrium exists by Brouwer's fixed-point theorem
(`MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint`) applied to the map
`(x, y) ↦ (μ e^{A y / η} / Z, ν e^{-Aᵀ x / η} / Z')` on the product of the two simplices, and
it is unique by the identity behind the derivative of `H`. The bound on the `ℓ¹` distance is the
Csiszár–Kullback–Pinsker inequality,
`MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker`.

## References

* J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei, M. Rowland, P. Ortega, N. Burch, T. Anthony,
  D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and K. Tuyls, *From Poincaré Recurrence to
  Convergence in Imperfect Information Games: Finding Equilibrium via Regularization*, Proceedings
  of the 38th International Conference on Machine Learning, PMLR 139, 2021, Section 2 (p. 3 of the
  PDF), Section 3.1, Section 5, Theorem 5.1 (p. 6 of the PDF) and the remark after Theorem 5.2 (p. 7
  of the PDF) (not read; unverified).
* [R. Munos et al., *Nash Learning from Human Feedback* (Section 3)][munos2024nash]
  (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GameTheory.RegularizedReplicator

open Finset Filter Topology

variable {M N : Type*} [Fintype M] [Fintype N]

/-- **Entropy-regularized payoff of an action of the row player.** Let $M$ and $N$ be finite sets of
actions, $A$ a real $M \times N$ matrix, $\mu$ a real vector of reference weights indexed by $M$ and
$\eta$ a real number. At a pair $(x, y)$ of real vectors indexed by $M$ and $N$, the action $i$ has
the payoff $\sum_j A_{ij} y_j - \eta \log (x_i / \mu_i)$, where the logarithm of a nonzero real
number $t$ is $\log |t|$, $\log 0 = 0$ and a division by $0$ is read as $0$.

Source: the transformed reward of J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei, M. Rowland,
P. Ortega, N. Burch, T. Anthony, D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and K. Tuyls,
*From Poincaré Recurrence to Convergence in Imperfect Information Games: Finding Equilibrium via
Regularization*, Proceedings of the 38th International Conference on Machine Learning, PMLR 139,
2021, Section 3.1 (not read; unverified); adapted: stated for a payoff matrix. -/
noncomputable def rowPayoff (A : Matrix M N ℝ) (μ : M → ℝ) (η : ℝ) (x : M → ℝ) (y : N → ℝ)
    (i : M) : ℝ :=
  ∑ j, A i j * y j - η * Real.log (x i / μ i)

/-- **Entropy-regularized payoff of an action of the column player in a zero-sum game.** Let $M$ and
$N$ be finite sets of actions, $A$ a real $M \times N$ matrix, $\nu$ a real vector of reference
weights indexed by $N$ and $\eta$ a real number. At a pair $(x, y)$ of real vectors indexed by $M$
and $N$, the action $j$ has the payoff $-\sum_i x_i A_{ij} - \eta \log (y_j / \nu_j)$, where the
logarithm of a nonzero real number $t$ is $\log |t|$, $\log 0 = 0$ and a division by $0$ is read as
$0$.

Source: the transformed reward of J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei, M. Rowland,
P. Ortega, N. Burch, T. Anthony, D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and K. Tuyls,
*From Poincaré Recurrence to Convergence in Imperfect Information Games: Finding Equilibrium via
Regularization*, Proceedings of the 38th International Conference on Machine Learning, PMLR 139,
2021, Section 3.1 (not read; unverified); adapted: stated for a payoff matrix. -/
noncomputable def colPayoff (A : Matrix M N ℝ) (ν : N → ℝ) (η : ℝ) (x : M → ℝ) (y : N → ℝ)
    (j : N) : ℝ :=
  -∑ i, x i * A i j - η * Real.log (y j / ν j)

/-- **Relative entropy of two real vectors.** For a finite set $I$ and real vectors $p$ and $q$
indexed by $I$, this is $\sum_i p_i \log (p_i / q_i)$, where the logarithm of a nonzero real number
$t$ is $\log |t|$, $\log 0 = 0$ and a division by $0$ is read as $0$. For probability vectors with
$q_i > 0$ for every $i$ it is their Kullback–Leibler divergence.

Source: introduced here as notation. -/
noncomputable def relEntropy {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

/-- **Solution of entropy-regularized replicator dynamics.** Let $M$ and $N$ be finite sets of
actions of two players, $A$ a real $M \times N$ matrix, $\mu$ and $\nu$ real vectors of reference
weights indexed by $M$ and $N$, and $\eta$ a real number. At a pair $(x, y)$ of real vectors
indexed by $M$ and $N$, the regularized payoffs of the actions are
$$u_i(x, y) = (A y)_i - \eta \log \frac{x_i}{\mu_i}, \qquad
  w_j(x, y) = -(A^{\top} x)_j - \eta \log \frac{y_j}{\nu_j},$$
where the logarithm of a nonzero real number $t$ is $\log |t|$ and $\log 0 = 0$. Two curves
$x$ and $y$, defined on the real line with values in vectors indexed by $M$ and $N$, form a
solution of the entropy-regularized replicator dynamics on $[0, \infty)$ when, for every
$t \ge 0$, the entries of $x(t)$ and of $y(t)$ are positive and sum to $1$, and the curves have
derivatives at $t$ given by
$$\dot x_i = x_i \Bigl(u_i - \sum_k x_k u_k\Bigr), \qquad
  \dot y_j = y_j \Bigl(w_j - \sum_l y_l w_l\Bigr)$$
for all $i \in M$ and $j \in N$, with $x$, $y$, $u$ and $w$ evaluated at $(x(t), y(t))$.

Source: J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei, M. Rowland, P. Ortega, N. Burch,
T. Anthony, D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and K. Tuyls, *From Poincaré
Recurrence to Convergence in Imperfect Information Games: Finding Equilibrium via Regularization*,
Proceedings of the 38th International Conference on Machine Learning, PMLR 139, 2021, Section 2
(p. 3 of the PDF) and Section 3.1 (not read; unverified), the replicator dynamics, which follow from
the entropy regularizer, on the transformed reward $r - \eta \log(\pi/\mu)$ of a two-player zero-sum
game; adapted: stated for a payoff matrix, with a reference vector for each player. -/
def IsSolution (A : Matrix M N ℝ) (μ : M → ℝ) (ν : N → ℝ) (η : ℝ) (x : ℝ → M → ℝ)
    (y : ℝ → N → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    ((∀ i, 0 < x t i) ∧ ∑ i, x t i = 1 ∧
      ∀ i, HasDerivAt (fun s => x s i) (x t i * (rowPayoff A μ η (x t) (y t) i -
        ∑ k, x t k * rowPayoff A μ η (x t) (y t) k)) t) ∧
    ((∀ j, 0 < y t j) ∧ ∑ j, y t j = 1 ∧
      ∀ j, HasDerivAt (fun s => y s j) (y t j * (colPayoff A ν η (x t) (y t) j -
        ∑ l, y t l * colPayoff A ν η (x t) (y t) l)) t)

/-- **Equilibrium of an entropy-regularized zero-sum game.** Let $M$ and $N$ be finite sets of
actions of two players, $A$ a real $M \times N$ matrix, $\mu$ and $\nu$ real vectors of reference
weights indexed by $M$ and $N$, and $\eta$ a real number. A pair $(x^*, y^*)$ of real vectors
indexed by $M$ and $N$ is an equilibrium of the entropy-regularized game when the entries of
$x^*$ and of $y^*$ are positive and sum to $1$, the regularized payoff
$(A y^*)_i - \eta \log (x^*_i / \mu_i)$ of the row player's action $i$ is the same for every
$i \in M$, and the regularized payoff $-(A^{\top} x^*)_j - \eta \log (y^*_j / \nu_j)$ of the
column player's action $j$ is the same for every $j \in N$. Here the logarithm of a nonzero real
number $t$ is $\log |t|$ and $\log 0 = 0$.

Source: J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei, M. Rowland, P. Ortega, N. Burch,
T. Anthony, D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and K. Tuyls, *From Poincaré
Recurrence to Convergence in Imperfect Information Games: Finding Equilibrium via Regularization*,
Proceedings of the 38th International Conference on Machine Learning, PMLR 139, 2021, Section 3.1
and the remark after Theorem 5.2 (p. 7 of the PDF) (not read; unverified), the equilibrium of the
game with the transformed reward $r - \eta \log(\pi/\mu)$; adapted: stated by the constancy of the
regularized payoffs at a pair of distributions with positive entries. -/
def IsEquilibrium (A : Matrix M N ℝ) (μ : M → ℝ) (ν : N → ℝ) (η : ℝ) (xs : M → ℝ)
    (ys : N → ℝ) : Prop :=
  ((∀ i, 0 < xs i) ∧ ∑ i, xs i = 1 ∧ ∃ c, ∀ i, rowPayoff A μ η xs ys i = c) ∧
    ((∀ j, 0 < ys j) ∧ ∑ j, ys j = 1 ∧ ∃ d, ∀ j, colPayoff A ν η xs ys j = d)

-- The relative entropy of two vectors with positive entries, with the logarithm split.
private theorem relEntropy_eq {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) :
    relEntropy p q = ∑ i, p i * (Real.log (p i) - Real.log (q i)) :=
  sum_congr rfl fun i _ => by rw [Real.log_div (hp i).ne' (hq i).ne']

-- Gibbs' inequality and its equality case, for distributions with positive entries.
private theorem relEntropy_nonneg_and {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ relEntropy p q ∧ (relEntropy p q = 0 → p = q) := by
  obtain ⟨h0, h1⟩ := Real.sum_mul_log_div_nonneg_eq_zero_iff p q (fun i => (hp i).le)
    (fun i => (hq i).le) (fun i h => ((hq i).ne' h).elim) (hp1.trans hq1.symm)
  exact ⟨h0, fun h => funext (h1.1 h)⟩

-- The derivative of the relative entropy from a fixed distribution to a replicator curve.
private theorem hasDerivAt_relEntropy {ι : Type*} [Fintype ι] {p : ι → ℝ} {f : ℝ → ι → ℝ}
    {g : ι → ℝ} {t : ℝ} (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hf : ∀ i, 0 < f t i)
    (hd : ∀ i, HasDerivAt (fun s => f s i) (f t i * (g i - ∑ k, f t k * g k)) t) :
    HasDerivAt (fun s => relEntropy p (f s)) (-∑ i, (p i - f t i) * g i) t := by
  have h : ∀ i ∈ (univ : Finset ι), HasDerivAt (fun s => p i * Real.log (p i / f s i))
      (-(p i * (g i - ∑ k, f t k * g k))) t := by
    intro i _
    have hfi := (hf i).ne'
    have hpi := (hp i).ne'
    have h1 := ((hasDerivAt_const t (p i)).div (hd i) hfi).log (div_ne_zero hpi hfi)
    simp only [Pi.div_apply] at h1
    convert h1.const_mul (p i) using 1
    field_simp
    ring
  unfold relEntropy
  convert HasDerivAt.fun_sum h using 1
  simp only [sum_neg_distrib, mul_sub, sum_sub_distrib, sub_mul, ← sum_mul, hp1, one_mul]

-- The derivative of the relative entropies, evaluated at a pair of distributions: the
-- bilinear terms cancel and the regularization leaves four relative entropies.
private theorem key_identity {A : Matrix M N ℝ} {μ : M → ℝ} {ν : N → ℝ} {η : ℝ}
    {xs x : M → ℝ} {ys y : N → ℝ} (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (he : IsEquilibrium A μ ν η xs ys) (hx : ∀ i, 0 < x i) (hx1 : ∑ i, x i = 1)
    (hy : ∀ j, 0 < y j) (hy1 : ∑ j, y j = 1) :
    ∑ i, (xs i - x i) * rowPayoff A μ η x y i + ∑ j, (ys j - y j) * colPayoff A ν η x y j =
      η * (relEntropy xs x + relEntropy x xs + relEntropy ys y + relEntropy y ys) := by
  obtain ⟨⟨hxs, hxs1, c, hc⟩, ⟨hys, hys1, d, hd⟩⟩ := he
  have hu : ∀ i, (xs i - x i) * rowPayoff A μ η x y i = (xs i - x i) * c +
      (xs i - x i) * ∑ j, A i j * (y j - ys j) +
        η * (xs i * (Real.log (xs i) - Real.log (x i)) +
          x i * (Real.log (x i) - Real.log (xs i))) := by
    intro i
    rw [← hc i]
    simp only [rowPayoff, Real.log_div (hx i).ne' (hμ i).ne',
      Real.log_div (hxs i).ne' (hμ i).ne', mul_sub, sum_sub_distrib]
    ring
  have hw : ∀ j, (ys j - y j) * colPayoff A ν η x y j = (ys j - y j) * d -
      (ys j - y j) * ∑ i, (x i - xs i) * A i j +
        η * (ys j * (Real.log (ys j) - Real.log (y j)) +
          y j * (Real.log (y j) - Real.log (ys j))) := by
    intro j
    rw [← hd j]
    simp only [colPayoff, Real.log_div (hy j).ne' (hν j).ne',
      Real.log_div (hys j).ne' (hν j).ne', sub_mul, sum_sub_distrib]
    ring
  have hc0 : ∑ i, (xs i - x i) * c = 0 := by
    rw [← sum_mul, sum_sub_distrib, hxs1, hx1, sub_self, zero_mul]
  have hd0 : ∑ j, (ys j - y j) * d = 0 := by
    rw [← sum_mul, sum_sub_distrib, hys1, hy1, sub_self, zero_mul]
  have hbil : ∑ i, (xs i - x i) * ∑ j, A i j * (y j - ys j) =
      ∑ j, (ys j - y j) * ∑ i, (x i - xs i) * A i j := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl fun i _ => hu i, sum_congr rfl fun j _ => hw j]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hc0, hd0, hbil,
    relEntropy_eq hxs hx, relEntropy_eq hx hxs, relEntropy_eq hys hy, relEntropy_eq hy hys]
  ring

-- For `η > 0`, two equilibria of the regularized game coincide.
private theorem eq_of_isEquilibrium {A : Matrix M N ℝ} {μ : M → ℝ} {ν : N → ℝ} {η : ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) (hη : 0 < η) {xs xs' : M → ℝ} {ys ys' : N → ℝ}
    (he : IsEquilibrium A μ ν η xs ys) (he' : IsEquilibrium A μ ν η xs' ys') :
    xs' = xs ∧ ys' = ys := by
  have hxs := he.1.1
  have hxs1 := he.1.2.1
  have hys := he.2.1
  have hys1 := he.2.2.1
  obtain ⟨⟨hxs', hxs1', c', hc'⟩, ⟨hys', hys1', d', hd'⟩⟩ := he'
  have hk := key_identity hμ hν he hxs' hxs1' hys' hys1'
  simp only [hc', hd', ← sum_mul, sum_sub_distrib, hxs1, hxs1', hys1, hys1', sub_self,
    zero_mul, add_zero] at hk
  have k1 := relEntropy_nonneg_and hxs hxs' hxs1 hxs1'
  have k2 := relEntropy_nonneg_and hxs' hxs hxs1' hxs1
  have k3 := relEntropy_nonneg_and hys hys' hys1 hys1'
  have k4 := relEntropy_nonneg_and hys' hys hys1' hys1
  have h0 := (mul_eq_zero.1 hk.symm).resolve_left hη.ne'
  exact ⟨(k1.2 (le_antisymm (by linarith [k2.1, k3.1, k4.1]) k1.1)).symm,
    (k3.2 (le_antisymm (by linarith [k1.1, k2.1, k4.1]) k3.1)).symm⟩

-- A curve whose squared `ℓ¹` distance to a point is below a function `g` with `√g → 0`
-- converges to that point.
private theorem tendsto_of_sq_sum_abs_le {ι : Type*} [Fintype ι] {z : ℝ → ι → ℝ}
    {zs : ι → ℝ} {g : ℝ → ℝ} (hg : Tendsto (fun t => Real.sqrt (g t)) atTop (𝓝 0))
    (hz : ∀ t, 0 ≤ t → (∑ i, |z t i - zs i|) ^ 2 ≤ g t) : Tendsto z atTop (𝓝 zs) := by
  rw [tendsto_pi_nhds]
  intro k
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    (eventually_atTop.2 ⟨0, fun t ht => ?_⟩) hg
  rw [Real.norm_eq_abs]
  exact (single_le_sum (fun i _ => abs_nonneg (z t i - zs i)) (mem_univ k)).trans
    ((le_abs_self _).trans (Real.abs_le_sqrt (hz t ht)))

-- A finite type carrying a vector with entries summing to `1` is nonempty.
private theorem nonempty_of_sum_eq_one {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∑ i, p i = 1) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hp

-- The probability vectors indexed by a finite type form a compact convex set, which is nonempty
-- when the type is.
private theorem isCompact_convex_nonempty_simplex {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsCompact {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} ∧
      Convex ℝ {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} ∧
        {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}.Nonempty := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨?_, ?_, ⟨fun _ => (Fintype.card ι : ℝ)⁻¹, fun _ => by positivity, ?_⟩⟩
  · have hclosed : IsClosed {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by
      have h : {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} =
          (⋂ i, {p : ι → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
        ext p
        simp
      rw [h]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset hclosed
      fun p hp => ⟨hp.1, fun i => ?_⟩
    change p i ≤ 1
    rw [← hp.2]
    exact single_le_sum (fun j _ => hp.1 j) (mem_univ i)
  · intro p hp q hq a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hp.2,
        hq.2, mul_one, hab]
  · simp [Finset.card_univ, hcard.ne']

/-- **The entropy-regularized zero-sum game has exactly one equilibrium.** Let $M$ and $N$ be
nonempty finite sets, $A$ a real $M \times N$ matrix, $\mu$ and $\nu$ vectors with positive entries
indexed by $M$ and $N$, and $\eta > 0$. There is exactly one pair $(x^*, y^*)$ of vectors indexed
by $M$ and $N$ whose entries are positive and sum to $1$ such that the regularized payoff
$(A y^*)_i - \eta \log (x^*_i / \mu_i)$ of the row player's action $i$ is the same for every
$i \in M$ and the regularized payoff $-(A^{\top} x^*)_j - \eta \log (y^*_j / \nu_j)$ of the column
player's action $j$ is the same for every $j \in N$.

Source: the uniqueness is stated in the remark after Theorem 5.2 of J. Perolat, R. Munos, J.-B.
Lespiau, S. Omidshafiei, M. Rowland, P. Ortega, N. Burch, T. Anthony, D. Balduzzi, B. De Vylder, G.
Piliouras, M. Lanctot and K. Tuyls, *From Poincaré Recurrence to Convergence in Imperfect
Information Games: Finding Equilibrium via Regularization*, Proceedings of the 38th International
Conference on Machine Learning, PMLR 139, 2021 (p. 7 of the PDF) (not read; unverified), for the
game with the transformed reward. For $\mu = \nu$ and $A^{\top} = -A$, the existence and the
uniqueness are the case of the regularized preference game of [R. Munos et al., *Nash Learning from
Human Feedback* (Section 3)][munos2024nash] (not read; unverified). For every real matrix and
positive references, the existence is also that of a logit, or quantal-response, equilibrium of the
two-player game with the payoffs $(Ay)_i + \eta \log \mu_i$ and $-(A^{\top} x)_j + \eta \log \nu_j$
at the noise level $\eta$, which R. D. McKelvey and T. R. Palfrey, *Quantal response equilibria for
normal form games*, Games and Economic Behavior 10 (1995), 6–38, give for every finite game (not
read; unverified). Derived here: the proofs. -/
theorem existsUnique_isEquilibrium [Nonempty M] [Nonempty N] (A : Matrix M N ℝ) {μ : M → ℝ}
    {ν : N → ℝ} (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) {η : ℝ} (hη : 0 < η) :
    ∃! z : (M → ℝ) × (N → ℝ), IsEquilibrium A μ ν η z.1 z.2 := by
  -- the references tilted by the payoffs of the unregularized game
  set a : (N → ℝ) → M → ℝ := fun y i => μ i * Real.exp ((∑ j, A i j * y j) / η) with ha
  set b : (M → ℝ) → N → ℝ := fun x j => ν j * Real.exp (-(∑ i, x i * A i j) / η) with hb
  have ha0 : ∀ y i, 0 < a y i := fun y i => mul_pos (hμ i) (Real.exp_pos _)
  have hb0 : ∀ x j, 0 < b x j := fun x j => mul_pos (hν j) (Real.exp_pos _)
  have hZa : ∀ y, 0 < ∑ i, a y i := fun y => sum_pos (fun i _ => ha0 y i) univ_nonempty
  have hZb : ∀ x, 0 < ∑ j, b x j := fun x => sum_pos (fun j _ => hb0 x j) univ_nonempty
  -- the regularized best responses, a continuous self-map of the product of the simplices
  set F : (M → ℝ) × (N → ℝ) → (M → ℝ) × (N → ℝ) :=
    fun z => (fun i => a z.2 i / ∑ k, a z.2 k, fun j => b z.1 j / ∑ l, b z.1 l) with hF
  have hFc : Continuous F := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun j => ?_)
    · exact Continuous.div (by fun_prop) (by fun_prop) fun z => (hZa z.2).ne'
    · exact Continuous.div (by fun_prop) (by fun_prop) fun z => (hZb z.1).ne'
  have hsum_a : ∀ y, ∑ i, a y i / ∑ k, a y k = 1 := fun y => by
    rw [← sum_div, div_self (hZa y).ne']
  have hsum_b : ∀ x, ∑ j, b x j / ∑ l, b x l = 1 := fun x => by
    rw [← sum_div, div_self (hZb x).ne']
  obtain ⟨hcM, hvM, hnM⟩ := isCompact_convex_nonempty_simplex (ι := M)
  obtain ⟨hcN, hvN, hnN⟩ := isCompact_convex_nonempty_simplex (ι := N)
  have hmaps : Set.MapsTo F ({p : M → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} ×ˢ
      {q : N → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1})
      ({p : M → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} ×ˢ
        {q : N → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1}) := fun z _ =>
    ⟨⟨fun i => (div_pos (ha0 _ i) (hZa _)).le, hsum_a _⟩,
      ⟨fun j => (div_pos (hb0 _ j) (hZb _)).le, hsum_b _⟩⟩
  obtain ⟨⟨xs, ys⟩, -, hfix⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (hcM.prod hcN) (hvM.prod hvN) (hnM.prod hnN) hFc.continuousOn hmaps
  have hx : ∀ i, xs i = a ys i / ∑ k, a ys k := fun i => (congrFun (congrArg Prod.fst hfix) i).symm
  have hy : ∀ j, ys j = b xs j / ∑ l, b xs l := fun j => (congrFun (congrArg Prod.snd hfix) j).symm
  -- a fixed point has positive entries and constant regularized payoffs
  have he : IsEquilibrium A μ ν η xs ys := by
    refine ⟨⟨fun i => ?_, ?_, η * Real.log (∑ k, a ys k), fun i => ?_⟩,
      ⟨fun j => ?_, ?_, η * Real.log (∑ l, b xs l), fun j => ?_⟩⟩
    · rw [hx i]
      exact div_pos (ha0 _ i) (hZa _)
    · simp only [hx, hsum_a]
    · have hxi : xs i / μ i = Real.exp ((∑ j, A i j * ys j) / η) / ∑ k, a ys k := by
        rw [hx i, ha]
        field_simp [(hμ i).ne']
      rw [rowPayoff, hxi, Real.log_div (Real.exp_pos _).ne' (hZa _).ne', Real.log_exp]
      field_simp
      ring
    · rw [hy j]
      exact div_pos (hb0 _ j) (hZb _)
    · simp only [hy, hsum_b]
    · have hyj : ys j / ν j = Real.exp (-(∑ i, xs i * A i j) / η) / ∑ l, b xs l := by
        rw [hy j, hb]
        field_simp [(hν j).ne']
      rw [colPayoff, hyj, Real.log_div (Real.exp_pos _).ne' (hZb _).ne', Real.log_exp]
      field_simp
      ring
  refine ⟨(xs, ys), he, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := eq_of_isEquilibrium hμ hν hη he hz
  exact Prod.ext h1 h2

/-- **Entropy-regularized replicator dynamics converge in zero-sum games.** Let $M$ and $N$ be
finite sets, $A$ a real $M \times N$ matrix, $\mu$ and $\nu$ vectors with positive entries
indexed by $M$ and $N$, and $\eta$ a real number. For a pair $(x, y)$ of vectors with positive
entries, let $u_i(x, y) = (A y)_i - \eta \log (x_i / \mu_i)$ and
$w_j(x, y) = -(A^{\top} x)_j - \eta \log (y_j / \nu_j)$ be the regularized payoffs. Let
$(x^*, y^*)$ be an equilibrium of the regularized game: the entries of $x^*$ and of $y^*$ are
positive and sum to $1$, $u_i(x^*, y^*)$ does not depend on $i$, and $w_j(x^*, y^*)$ does not
depend on $j$. Let $x$ and $y$ be curves on the real line that solve the entropy-regularized
replicator dynamics on $[0, \infty)$: for every $t \ge 0$, the entries of $x(t)$ and of $y(t)$
are positive and sum to $1$, and
$\dot x_i = x_i (u_i - \sum_k x_k u_k)$ and $\dot y_j = y_j (w_j - \sum_l y_l w_l)$ at $t$, with
$u$ and $w$ evaluated at $(x(t), y(t))$. For vectors $p$ and $q$ write
$\mathrm{KL}(p \,\|\, q) = \sum_i p_i \log (p_i / q_i)$, and let
$H(t) = \mathrm{KL}(x^* \,\|\, x(t)) + \mathrm{KL}(y^* \,\|\, y(t))$. Then:

1. for every $t \ge 0$, $H$ has a derivative at $t$, equal to
   $$-\eta \bigl(\mathrm{KL}(x^* \,\|\, x(t)) + \mathrm{KL}(x(t) \,\|\, x^*)
     {} + \mathrm{KL}(y^* \,\|\, y(t)) + \mathrm{KL}(y(t) \,\|\, y^*)\bigr);$$
2. if $\eta \ge 0$, then for every $t \ge 0$, $H(t) \le e^{-\eta t} H(0)$ and
   $$\Bigl(\sum_i |x_i(t) - x^*_i|\Bigr)^2 + \Bigl(\sum_j |y_j(t) - y^*_j|\Bigr)^2
     \le 2 e^{-\eta t} H(0);$$
3. if $\eta > 0$, then $x(t) \to x^*$ and $y(t) \to y^*$ as $t \to \infty$.

Source: for $\eta \ge 0$ the first bound of item 2, $H(t) \le e^{-\eta t} H(0)$ with $H' \le -\eta
H$, and with it the convergence of item 3, are J. Perolat, R. Munos, J.-B. Lespiau, S. Omidshafiei,
M. Rowland, P. Ortega, N. Burch, T. Anthony, D. Balduzzi, B. De Vylder, G. Piliouras, M. Lanctot and
K. Tuyls, *From Poincaré Recurrence to Convergence in Imperfect Information Games: Finding
Equilibrium via Regularization*, Proceedings of the 38th International Conference on Machine
Learning, PMLR 139, 2021, Theorem 5.1 (Section 5, p. 6 of the PDF) (not read; unverified), there for
monotone games, two-player zero-sum games included (Section 3.1), with the entropy regularizer,
under which the dynamics are the replicator dynamics (Section 2, p. 3 of the PDF), and the reward
$r-\eta\log(\pi/\mu)$. Derived here: the exact identity of item 1 with the four relative entropies,
for every real $\eta$, and the $\ell^1$ bound of item 2. -/
theorem regularizedReplicator_convergence {A : Matrix M N ℝ} {μ : M → ℝ} {ν : N → ℝ} {η : ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) {xs : M → ℝ} {ys : N → ℝ}
    (he : IsEquilibrium A μ ν η xs ys) {x : ℝ → M → ℝ} {y : ℝ → N → ℝ}
    (hs : IsSolution A μ ν η x y) :
    (∀ t, 0 ≤ t → HasDerivAt (fun s => relEntropy xs (x s) + relEntropy ys (y s))
        (-η * (relEntropy xs (x t) + relEntropy (x t) xs + relEntropy ys (y t) +
          relEntropy (y t) ys)) t) ∧
      (0 ≤ η → ∀ t, 0 ≤ t →
        relEntropy xs (x t) + relEntropy ys (y t) ≤
            Real.exp (-(η * t)) * (relEntropy xs (x 0) + relEntropy ys (y 0)) ∧
          (∑ i, |x t i - xs i|) ^ 2 + (∑ j, |y t j - ys j|) ^ 2 ≤
            2 * Real.exp (-(η * t)) * (relEntropy xs (x 0) + relEntropy ys (y 0))) ∧
      (0 < η → Tendsto x atTop (𝓝 xs) ∧ Tendsto y atTop (𝓝 ys)) := by
  have hxs := he.1.1
  have hxs1 := he.1.2.1
  have hys := he.2.1
  have hys1 := he.2.2.1
  set H : ℝ → ℝ := fun s => relEntropy xs (x s) + relEntropy ys (y s) with hH
  set D : ℝ → ℝ := fun s => relEntropy xs (x s) + relEntropy (x s) xs + relEntropy ys (y s) +
    relEntropy (y s) ys with hD
  -- the derivative of `H`
  have hderiv : ∀ t, 0 ≤ t → HasDerivAt H (-η * D t) t := by
    intro t ht
    obtain ⟨⟨hx, hx1, hdx⟩, ⟨hy, hy1, hdy⟩⟩ := hs t ht
    have h1 := hasDerivAt_relEntropy hxs hxs1 hx hdx
    have h2 := hasDerivAt_relEntropy hys hys1 hy hdy
    convert h1.add h2 using 1
    rw [← neg_add, key_identity hμ hν he hx hx1 hy hy1]
    ring
  -- `H ≤ D`, as the two extra relative entropies are nonnegative
  have hHD : ∀ t, 0 ≤ t → H t ≤ D t := by
    intro t ht
    obtain ⟨⟨hx, hx1, -⟩, ⟨hy, hy1, -⟩⟩ := hs t ht
    have a := (relEntropy_nonneg_and hx hxs hx1 hxs1).1
    have b := (relEntropy_nonneg_and hy hys hy1 hys1).1
    simp only [hH, hD]
    linarith
  -- exponential decay of `H` for `η ≥ 0`
  have hdecay : 0 ≤ η → ∀ t, 0 ≤ t → H t ≤ Real.exp (-(η * t)) * H 0 := by
    intro hη t ht
    have hF : ∀ s, 0 ≤ s → HasDerivAt (fun s => Real.exp (η * s) * H s)
        (η * Real.exp (η * s) * (H s - D s)) s := by
      intro s hs'
      have hexp : HasDerivAt (fun s => Real.exp (η * s)) (Real.exp (η * s) * η) s := by
        simpa using ((hasDerivAt_id s).const_mul η).exp
      convert hexp.mul (hderiv s hs') using 1
      ring
    have hanti : AntitoneOn (fun s => Real.exp (η * s) * H s) (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (f' := fun s => η * Real.exp (η * s) * (H s - D s)) ?_ ?_ ?_
      · exact fun s hs' => (hF s hs').continuousAt.continuousWithinAt
      · intro s hs'
        rw [interior_Ici] at hs'
        exact (hF s hs'.le).hasDerivWithinAt
      · intro s hs'
        rw [interior_Ici] at hs'
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη (Real.exp_pos _).le)
          (sub_nonpos.2 (hHD s hs'.le))
    have h := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    simp only [mul_zero, Real.exp_zero, one_mul] at h
    rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
    exact h
  -- the Csiszár–Kullback–Pinsker inequality for both players
  have hpinsker : ∀ t, 0 ≤ t →
      (∑ i, |x t i - xs i|) ^ 2 + (∑ j, |y t j - ys j|) ^ 2 ≤ 2 * H t := by
    intro t ht
    obtain ⟨⟨hx, hx1, -⟩, ⟨hy, hy1, -⟩⟩ := hs t ht
    have := nonempty_of_sum_eq_one hx1
    have := nonempty_of_sum_eq_one hy1
    have a := InformationTheory.Pinsker.csiszar_kullback_pinsker xs (x t) hxs hx hxs1 hx1
    have b := InformationTheory.Pinsker.csiszar_kullback_pinsker ys (y t) hys hy hys1 hy1
    simp only [abs_sub_comm (xs _), abs_sub_comm (ys _)] at a b
    simp only [hH, relEntropy]
    linarith
  -- the bounds of item 2
  have hbound : 0 ≤ η → ∀ t, 0 ≤ t →
      (∑ i, |x t i - xs i|) ^ 2 + (∑ j, |y t j - ys j|) ^ 2 ≤
        2 * Real.exp (-(η * t)) * H 0 := by
    intro hη t ht
    have := hdecay hη t ht
    have := hpinsker t ht
    nlinarith
  have hg : 0 < η →
      Tendsto (fun t => Real.sqrt (2 * Real.exp (-(η * t)) * H 0)) atTop (𝓝 0) := by
    intro hη
    have h1 : Tendsto (fun t => Real.exp (-(η * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη)
    have h3 := (Real.continuous_sqrt.tendsto _).comp ((h1.const_mul 2).mul_const (H 0))
    rw [mul_zero, zero_mul, Real.sqrt_zero] at h3
    exact h3
  refine ⟨hderiv, fun hη t ht => ⟨hdecay hη t ht, hbound hη t ht⟩, fun hη => ⟨?_, ?_⟩⟩
  · -- convergence, from the bound of item 2
    exact tendsto_of_sq_sum_abs_le (hg hη) fun t ht =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans (hbound hη.le t ht)
  · exact tendsto_of_sq_sum_abs_le (hg hη) fun t ht =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans (hbound hη.le t ht)

end MathlibExt.GameTheory.RegularizedReplicator
