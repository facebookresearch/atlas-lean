/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import MathlibExt.Probability.FiniteTransport

import CSLibExt.MachineLearning.IndividualFairnessBias
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The bisimulation metric of a finite Markov decision process

For a finite Markov decision process with stochastic transitions and nonempty actions, a reward
weight $c_R \ge 0$ and a transition weight $0 \le c_T < 1$, the Ferns–Panangaden–Precup operator
sends a real function $d$ on pairs of states to, with the rows $p_{s, a} = P(\cdot \mid s, a)$,

$$
F(d)(s, t) = \max_a \bigl( c_R |r(s, a) - r(t, a)| + c_T \mathrm{EM}_d(p_{s, a}, p_{t, a}) \bigr),
$$

where $\mathrm{EM}_d(p, q)$ is the earthmover value with the ground cost $d$, the Kantorovich
lifting of $d$ on a finite set: the least cost $\sum_{x, y} \pi(x, y)\, d(x, y)$ over the couplings
$\pi$ of $p$ and $q$, which for a pseudometric $d$ is also the supremum of the gaps
$\sum_x p(x) f(x) - \sum_x q(x) f(x)$ over the functions $f$ with $|f(x) - f(y)| \le d(x, y)$. For
every $\Delta$ at least every reward gap $|r(s, a) - r(t, a)|$ and $M_0 = c_R \Delta / (1 - c_T)$,
the operator keeps the pseudometrics with values in $[0, M_0]$, is monotone, and contracts the sup
distance by $c_T$. Its unique fixed point $d^*$, the bisimulation metric, is such a pseudometric,
and the iterates $d_k = F^k(0)$ increase to it, with $|d_k - d^*| \le c_T^k M_0$. The metric depends
on $c_R$ and $c_T$.

* `transitionDist`, `bisimulationStep`, `bisimulationMetric`: the rows, $F$ and $d^*$.
* `IsBoundedPseudometric`: pseudometrics with values in $[0, B]$.
* `bisimulationStep_spec`: $F$ keeps them for $B = M_0$, is monotone and a contraction.
* `bisimulationMetric_unique`: $d^*$ is the only fixed point; iterates from every start.
* `bisimulationMetric_isBoundedPseudometric`: $d^*$ and the iterates from $0$.
* `earthmover_eq_iSup_lipschitz`: the dual form of the earthmover value for a pseudometric.

## References

* N. Ferns, P. Panangaden and D. Precup, *Metrics for finite Markov decision processes*,
  UAI 2004.
* N. Ferns, P. Panangaden and D. Precup, *Bisimulation metrics for continuous Markov decision
  processes*, SIAM Journal on Computing 40 (2011).
* C. Dwork, M. Hardt, T. Pitassi, O. Reingold and R. Zemel, *Fairness through awareness*,
  ITCS 2012.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.BisimulationMetric

open MathlibExt.Probability.FiniteTransport

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}

omit [Fintype A] [Nonempty A] in
/-- **Row of the transitions as a probability vector.** For a Markov decision process with finitely
many states and stochastic transitions, a state $s$ and an action $a$, the row
$P(\cdot \mid s, a)$, which is nonnegative and sums to $1$.

Source: introduced here, as notation. -/
def transitionDist (hM : M.Stochastic) (s : S) (a : A) : {p : S → ℝ // IsDist p} :=
  ⟨M.prob s a, hM.1 s a, hM.2 s a⟩

/-- **Ferns–Panangaden–Precup operator.** For a finite Markov decision process with stochastic
transitions, a nonempty finite set of actions and reals $c_R$ and $c_T$, the operator sending a
real function $d$ on pairs of states to, with the rows $p_{s, a} = P(\cdot \mid s, a)$,

$$
F(d)(s, t) = \max_a \bigl( c_R |r(s, a) - r(t, a)| + c_T \mathrm{EM}_d(p_{s, a}, p_{t, a}) \bigr),
$$

where $\mathrm{EM}_d(p, q)$, the earthmover value with the ground cost $d$, is the least cost
$\sum_{x, y} \pi(x, y)\, d(x, y)$ over the couplings $\pi$ of $p$ and $q$.

Source: N. Ferns, P. Panangaden and D. Precup, *Metrics for finite Markov decision processes*,
UAI 2004, in substance; for general state spaces, N. Ferns, P. Panangaden and D. Precup,
*Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40
(2011). -/
noncomputable def bisimulationStep (M : MDP S A ℝ) (hM : M.Stochastic) (cR cT : ℝ)
    (d : S → S → ℝ) : S → S → ℝ :=
  fun s t => Finset.univ.sup' Finset.univ_nonempty fun a => cR * |M.reward s a - M.reward t a| +
    cT * earthmover d (transitionDist hM s a) (transitionDist hM t a)

omit [Fintype S] in
/-- **Pseudometric with values at most $B$.** For a set $S$ and a real $B$, a real function $d$ on
pairs of elements of $S$ is a pseudometric with values in $[0, B]$ when
$0 \le d(s, t) \le B$, $d(s, s) = 0$, $d(s, t) = d(t, s)$ and $d(s, t) \le d(s, u) + d(u, t)$
for all $s$, $t$, $u$.

Source: introduced here, as notation. -/
def IsBoundedPseudometric (B : ℝ) (d : S → S → ℝ) : Prop :=
  (∀ s t, 0 ≤ d s t ∧ d s t ≤ B) ∧ (∀ s, d s s = 0) ∧ (∀ s t, d s t = d t s) ∧
    ∀ s t u, d s t ≤ d s u + d u t

/-! ### The dual form of the earthmover value -/

-- Dividing the cost by `B > 0` divides the earthmover value by `B`.
private theorem earthmover_div {d : S → S → ℝ} {B : ℝ} (hB : 0 < B)
    (p q : {p : S → ℝ // IsDist p}) :
    earthmover (fun x y => d x y / B) p q = earthmover d p q / B := by
  have e : ∀ π, transportCost (fun x y => d x y / B) π = transportCost d π / B := fun π => by
    simp only [transportCost, Finset.sum_div, mul_div_assoc]
  refine le_antisymm ((le_div_iff₀ hB).2 (le_earthmover fun π hπ => ?_))
    (le_earthmover fun π hπ => ?_)
  · have := earthmover_le_transportCost (d := fun x y => d x y / B) hπ
    rwa [e, le_div_iff₀ hB] at this
  · rw [e]
    exact div_le_div_of_nonneg_right (earthmover_le_transportCost hπ) hB.le

/-- **For probability vectors on a finite set and a pseudometric cost, the earthmover value is the
supremum of the gaps of expectations of the $1$-Lipschitz functions.** For a real function $d$ on
pairs of points of a finite set with $d(x, x) = 0$, $d(x, y) = d(y, x)$ and
$d(x, z) \le d(x, y) + d(y, z)$ for all $x$, $y$, $z$, and probability vectors $p$ and $q$,

$$
\mathrm{EM}_d(p, q) = \sup_f \Bigl( \sum_x p(x) f(x) - \sum_x q(x) f(x) \Bigr),
$$

the supremum over the real functions $f$ with $|f(x) - f(y)| \le d(x, y)$ for all $x$, $y$.

Source: the Kantorovich–Rubinstein duality, in substance, on a finite set. Derived here, by
rescaling the cost, from the equality between the supremum of the statistical-parity biases of the
classifiers that are individually fair for a pseudometric at most $1$ and the earthmover value (C.
Dwork, M. Hardt, T. Pitassi, O. Reingold and R. Zemel, *Fairness through awareness*, ITCS 2012). -/
theorem earthmover_eq_iSup_lipschitz {d : S → S → ℝ} (hd0 : ∀ x, d x x = 0)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (p q : {p : S → ℝ // IsDist p}) :
    earthmover d p q = ⨆ f : {f : S → ℝ // ∀ x y, |f x - f y| ≤ d x y},
      (∑ x, p.1 x * f.1 x - ∑ x, q.1 x * f.1 x) := by
  have hn : ∀ x y, 0 ≤ d x y := fun x y => by
    have := htri x y x
    rw [hd0, hsymm y x] at this
    linarith
  set B := ∑ x, ∑ y, d x y + 1
  have hdB : ∀ x y, d x y ≤ B := fun x y => by
    have := (Finset.single_le_sum (f := fun y => d x y) (fun y _ => hn x y)
      (Finset.mem_univ y)).trans (Finset.single_le_sum (f := fun x => ∑ y, d x y)
        (fun x _ => Finset.sum_nonneg fun y _ => hn x y) (Finset.mem_univ x))
    simp only [B]
    linarith
  have hB : 0 < B := by
    have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => hn x y
    simp only [B]
    linarith
  have hgap : ∀ f : {f : S → ℝ // ∀ x y, |f x - f y| ≤ d x y},
      ∑ x, p.1 x * f.1 x - ∑ x, q.1 x * f.1 x ≤ earthmover d p q :=
    fun f => (le_abs_self _).trans (bias_le_earthmover f.2)
  have hbdd : BddAbove (Set.range fun f : {f : S → ℝ // ∀ x y, |f x - f y| ≤ d x y} =>
      ∑ x, p.1 x * f.1 x - ∑ x, q.1 x * f.1 x) := ⟨_, by rintro _ ⟨f, rfl⟩; exact hgap f⟩
  have h0 : 0 ≤ ⨆ f : {f : S → ℝ // ∀ x y, |f x - f y| ≤ d x y},
      (∑ x, p.1 x * f.1 x - ∑ x, q.1 x * f.1 x) :=
    le_trans (by simp) (le_ciSup hbdd ⟨0, fun x y => by simpa using hn x y⟩)
  refine le_antisymm ?_ (Real.iSup_le hgap (earthmover_nonneg hn p q))
  have hD := Cslib.MachineLearning.IndividualFairness.maximalBias_eq_earthmover
    (d := fun x y => d x y / B) (fun x => by simp [hd0]) (fun x y => by rw [hsymm])
    (fun x y z => by rw [← add_div]; exact div_le_div_of_nonneg_right (htri x y z) hB.le)
    (fun x y => (div_le_one hB).2 (hdB x y)) p.2 q.2
  rw [earthmover_div hB] at hD
  rw [← div_le_div_iff_of_pos_right hB, ← hD]
  refine Real.iSup_le (fun M => (le_div_iff₀ hB).2 ?_) (div_nonneg h0 hB.le)
  refine le_trans (le_of_eq ?_) (le_ciSup hbdd ⟨fun x => B * M.1 x 0, fun x y => ?_⟩)
  · simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => by ring
  · have h1 := M.2.2 x y
    have h2 := MathlibExt.Probability.FiniteTransport.abs_event_sub_le_tvDist (M.1 x) (M.1 y)
      (((M.2.1 x).2).trans ((M.2.1 y).2).symm) {0}
    simp only [Finset.sum_singleton] at h2
    rw [← mul_sub, abs_mul, abs_of_pos hB]
    calc B * |M.1 x 0 - M.1 y 0| ≤ B * (d x y / B) :=
          mul_le_mul_of_nonneg_left (h2.trans h1) hB.le
      _ = d x y := by field_simp

/-! ### The operator -/

-- One step moves functions at sup distance at most `δ` to sup distance at most `c_T δ`.
private theorem abs_step_sub_le (hM : M.Stochastic) {cR cT : ℝ} (hcT : 0 ≤ cT) {d d' : S → S → ℝ}
    {δ : ℝ} (h : ∀ x y, |d x y - d' x y| ≤ δ) (s t : S) :
    |bisimulationStep M hM cR cT d s t - bisimulationStep M hM cR cT d' s t| ≤ cT * δ := by
  have one : ∀ d d' : S → S → ℝ, (∀ x y, |d x y - d' x y| ≤ δ) →
      bisimulationStep M hM cR cT d s t ≤ bisimulationStep M hM cR cT d' s t + cT * δ := by
    intro d d' h
    refine Finset.sup'_le _ _ fun a _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (earthmover_le_add (d := d) (d' := d') (k := δ)
      (fun x y => by linarith [(abs_le.1 (h x y)).2]) (transitionDist hM s a)
      (transitionDist hM t a)) hcT
    have h2 := Finset.le_sup' (fun a => cR * |M.reward s a - M.reward t a| +
      cT * earthmover d' (transitionDist hM s a) (transitionDist hM t a)) (Finset.mem_univ a)
    change _ ≤ Finset.univ.sup' _ _ + cT * δ
    linarith
  rw [abs_le]
  constructor
  · linarith [one d' d fun x y => by rw [abs_sub_comm]; exact h x y]
  · linarith [one d d' h]

-- One step keeps the pseudometrics with values at most `B` when `c_R Δ + c_T B ≤ B`.
private theorem step_bounded (hM : M.Stochastic) {cR cT Δ B : ℝ} (hcR : 0 ≤ cR) (hcT : 0 ≤ cT)
    (hΔ : ∀ s t a, |M.reward s a - M.reward t a| ≤ Δ) (hB : cR * Δ + cT * B ≤ B)
    {d : S → S → ℝ} (hd : IsBoundedPseudometric B d) :
    IsBoundedPseudometric B (bisimulationStep M hM cR cT d) := by
  obtain ⟨h0, hdiag, hsymm, htri⟩ := hd
  have hn : ∀ x y, 0 ≤ d x y := fun x y => (h0 x y).1
  refine ⟨fun s t => ⟨?_, Finset.sup'_le _ _ fun a _ => ?_⟩, fun s => ?_, fun s t => ?_,
    fun s t u => ?_⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    exact le_trans (add_nonneg (mul_nonneg hcR (abs_nonneg (M.reward s a - M.reward t a)))
      (mul_nonneg hcT (earthmover_nonneg hn (transitionDist hM s a) (transitionDist hM t a))))
      (Finset.le_sup' (fun a => cR * |M.reward s a - M.reward t a| + cT * earthmover d
        (transitionDist hM s a) (transitionDist hM t a)) (Finset.mem_univ a))
  · have := mul_le_mul_of_nonneg_left (earthmover_le_of_le (fun x y => (h0 x y).2)
      (transitionDist hM s a) (transitionDist hM t a)) hcT
    nlinarith [mul_le_mul_of_nonneg_left (hΔ s t a) hcR]
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) (le_trans ?_ (Finset.le_sup' _
      (Finset.mem_univ a₀))) <;>
      rw [sub_self, abs_zero, earthmover_self hdiag hn, mul_zero, mul_zero, add_zero]
  · simp only [bisimulationStep]
    congr 1
    funext a
    rw [abs_sub_comm, earthmover_comm hsymm]
  · refine Finset.sup'_le _ _ fun a _ => ?_
    have h1 := Finset.le_sup' (fun a => cR * |M.reward s a - M.reward u a| +
      cT * earthmover d (transitionDist hM s a) (transitionDist hM u a)) (Finset.mem_univ a)
    have h2 := Finset.le_sup' (fun a => cR * |M.reward u a - M.reward t a| +
      cT * earthmover d (transitionDist hM u a) (transitionDist hM t a)) (Finset.mem_univ a)
    have h3 := mul_le_mul_of_nonneg_left (abs_sub_le (M.reward s a) (M.reward u a)
      (M.reward t a)) hcR
    have h4 := mul_le_mul_of_nonneg_left (earthmover_triangle (fun x y z => htri x z y)
      (transitionDist hM s a) (transitionDist hM u a) (transitionDist hM t a)) hcT
    change _ ≤ Finset.univ.sup' _ _ + Finset.univ.sup' _ _
    linarith

/-- **For a finite MDP with stochastic transitions, $c_R \ge 0$ and $0 \le c_T < 1$, the
Ferns–Panangaden–Precup operator keeps the pseudometrics with values in $[0, M_0]$, is monotone
and contracts the sup distance by $c_T$.** With a nonempty finite set of actions, a real $\Delta$
with $|r(s, a) - r(t, a)| \le \Delta$ for all states $s$, $t$ and actions $a$, and
$M_0 = c_R \Delta / (1 - c_T)$: $F(d)$ is a pseudometric with values in $[0, M_0]$ whenever $d$
is one; $d \le d'$ at every pair gives $F(d) \le F(d')$ at every pair; and
$|d - d'| \le \delta$ at every pair gives $|F(d) - F(d')| \le c_T \delta$ at every pair.

Source: N. Ferns, P. Panangaden and D. Precup, *Metrics for finite Markov decision processes*,
UAI 2004, in substance; for general state spaces, N. Ferns, P. Panangaden and D. Precup,
*Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40
(2011). -/
theorem bisimulationStep_spec (hM : M.Stochastic) {cR cT Δ : ℝ} (hcR : 0 ≤ cR) (hcT0 : 0 ≤ cT)
    (hcT1 : cT < 1) (hΔ : ∀ s t a, |M.reward s a - M.reward t a| ≤ Δ) :
    (∀ d, IsBoundedPseudometric (cR * Δ / (1 - cT)) d →
      IsBoundedPseudometric (cR * Δ / (1 - cT)) (bisimulationStep M hM cR cT d)) ∧
    (∀ d d', d ≤ d' → bisimulationStep M hM cR cT d ≤ bisimulationStep M hM cR cT d') ∧
    ∀ (d d' : S → S → ℝ) (δ : ℝ), (∀ x y, |d x y - d' x y| ≤ δ) →
      ∀ s t, |bisimulationStep M hM cR cT d s t - bisimulationStep M hM cR cT d' s t| ≤ cT * δ := by
  refine ⟨fun d hd => step_bounded hM hcR hcT0 hΔ (le_of_eq ?_) hd, fun d d' h s t => ?_,
    fun d d' δ h => abs_step_sub_le hM hcT0 h⟩
  · field_simp [show (1 : ℝ) - cT ≠ 0 by linarith]
    ring
  · refine Finset.sup'_le _ _ fun a _ => le_trans ?_ (Finset.le_sup' (fun a =>
      cR * |M.reward s a - M.reward t a| + cT * earthmover d' (transitionDist hM s a)
        (transitionDist hM t a)) (Finset.mem_univ a))
    have := earthmover_le_add (d := d) (d' := d') (k := 0) (fun x y => by
      rw [add_zero]; exact h x y) (transitionDist hM s a) (transitionDist hM t a)
    rw [add_zero] at this
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left this hcT0)

/-! ### The fixed point -/

-- The step is a contraction with constant `c_T` in the sup distance.
private theorem contracting (hM : M.Stochastic) (cR : ℝ) {cT : ℝ} (hcT0 : 0 ≤ cT) (hcT1 : cT < 1) :
    ContractingWith cT.toNNReal (bisimulationStep M hM cR cT) := by
  refine ⟨Real.toNNReal_lt_one.2 hcT1, LipschitzWith.of_dist_le_mul fun d d' => ?_⟩
  rw [Real.coe_toNNReal cT hcT0, dist_pi_le_iff (by positivity)]
  intro s
  rw [dist_pi_le_iff (by positivity)]
  intro t
  rw [Real.dist_eq]
  refine abs_step_sub_le hM hcT0 (fun x y => ?_) s t
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (d x) (d' x) y).trans (dist_le_pi_dist d d' x)

/-- **Bisimulation metric.** For a finite Markov decision process with stochastic transitions, a
nonempty finite set of actions, a real $c_R$ and $0 \le c_T < 1$, the unique fixed point $d^*$
of the Ferns–Panangaden–Precup operator with the weights $c_R$ and $c_T$, a contraction with
constant $c_T$ in the sup distance. For $c_R \ge 0$ this fixed point is a pseudometric. For
negative $c_R$ it need not be one.

Source: N. Ferns, P. Panangaden and D. Precup, *Metrics for finite Markov decision processes*,
UAI 2004, in substance; for general state spaces, N. Ferns, P. Panangaden and D. Precup,
*Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40
(2011). -/
noncomputable def bisimulationMetric (M : MDP S A ℝ) (hM : M.Stochastic) (cR : ℝ) {cT : ℝ}
    (hcT0 : 0 ≤ cT) (hcT1 : cT < 1) : S → S → ℝ :=
  ContractingWith.fixedPoint (bisimulationStep M hM cR cT) (K := cT.toNNReal)
    (by exact contracting hM cR hcT0 hcT1)

/-- **For a finite MDP with stochastic transitions and $0 \le c_T < 1$, the bisimulation metric is
the only fixed point of its operator, and the iterates from every start approach it at the rate
$c_T^n$.** With a nonempty finite set of actions and any real $c_R$: $F(d^*) = d^*$; every $d$
with $F(d) = d$ equals $d^*$; and for every start $d$ and every $B$ with
$|d(s, t) - d^*(s, t)| \le B$ at every pair, $|F^n(d)(s, t) - d^*(s, t)| \le c_T^n B$ at every
pair and every $n$.

Source: N. Ferns, P. Panangaden and D. Precup, *Metrics for finite Markov decision processes*,
UAI 2004, in substance; for general state spaces, N. Ferns, P. Panangaden and D. Precup,
*Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40
(2011). Derived here: the rate from every start. -/
theorem bisimulationMetric_unique (hM : M.Stochastic) (cR : ℝ) {cT : ℝ} (hcT0 : 0 ≤ cT)
    (hcT1 : cT < 1) :
    bisimulationStep M hM cR cT (bisimulationMetric M hM cR hcT0 hcT1) =
      bisimulationMetric M hM cR hcT0 hcT1 ∧
    (∀ d, bisimulationStep M hM cR cT d = d → d = bisimulationMetric M hM cR hcT0 hcT1) ∧
    ∀ (d : S → S → ℝ) (B : ℝ), (∀ s t, |d s t - bisimulationMetric M hM cR hcT0 hcT1 s t| ≤ B) →
      ∀ n s t, |(bisimulationStep M hM cR cT)^[n] d s t -
        bisimulationMetric M hM cR hcT0 hcT1 s t| ≤ cT ^ n * B := by
  have hfix : bisimulationStep M hM cR cT (bisimulationMetric M hM cR hcT0 hcT1) =
      bisimulationMetric M hM cR hcT0 hcT1 :=
    ContractingWith.fixedPoint_isFixedPt (contracting hM cR hcT0 hcT1)
  refine ⟨hfix, fun d hd => ContractingWith.fixedPoint_unique (contracting hM cR hcT0 hcT1) hd,
    fun d B hB n => ?_⟩
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    intro s t
    rw [Function.iterate_succ_apply', ← hfix, pow_succ, mul_comm (cT ^ n), mul_assoc]
    exact abs_step_sub_le hM hcT0 ih s t

-- A real number below every `b + c ^ n K` with `0 ≤ c < 1` is at most `b`.
private theorem le_of_forall_pow {a b c K : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h : ∀ n : ℕ, a ≤ b + c ^ n * K) : a ≤ b := by
  have ht : Filter.Tendsto (fun n : ℕ => b + c ^ n * K) Filter.atTop (nhds (b + 0 * K)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const K)
  rw [zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht h

/-- **For a finite MDP with stochastic transitions, $c_R \ge 0$ and $0 \le c_T < 1$, the
bisimulation metric is a pseudometric with values in $[0, M_0]$, and the iterates from $0$
increase to it at the rate $c_T^k M_0$.** With a nonempty finite set of actions, a real
$\Delta$ with $|r(s, a) - r(t, a)| \le \Delta$ for all states $s$, $t$ and actions $a$,
$M_0 = c_R \Delta / (1 - c_T)$ and $d_k = F^k(0)$: $d^*$ is a pseudometric with values in
$[0, M_0]$; $d_k \le d_{k+1}$ and $d_k \le d^*$ at every pair; and
$|d_k(s, t) - d^*(s, t)| \le c_T^k M_0$ at every pair and every $k$.

Source: N. Ferns, P. Panangaden and D. Precup, *Metrics for finite Markov decision processes*,
UAI 2004, in substance; for general state spaces, N. Ferns, P. Panangaden and D. Precup,
*Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40
(2011). -/
theorem bisimulationMetric_isBoundedPseudometric (hM : M.Stochastic) {cR cT Δ : ℝ} (hcR : 0 ≤ cR)
    (hcT0 : 0 ≤ cT) (hcT1 : cT < 1) (hΔ : ∀ s t a, |M.reward s a - M.reward t a| ≤ Δ) :
    IsBoundedPseudometric (cR * Δ / (1 - cT)) (bisimulationMetric M hM cR hcT0 hcT1) ∧
    Monotone (fun k => (bisimulationStep M hM cR cT)^[k] 0) ∧
    (∀ k, (bisimulationStep M hM cR cT)^[k] 0 ≤ bisimulationMetric M hM cR hcT0 hcT1) ∧
    ∀ k s t, |(bisimulationStep M hM cR cT)^[k] 0 s t - bisimulationMetric M hM cR hcT0 hcT1 s t| ≤
      cT ^ k * (cR * Δ / (1 - cT)) := by
  set D := bisimulationMetric M hM cR hcT0 hcT1
  set F := bisimulationStep M hM cR cT
  set B0 := cR * Δ / (1 - cT)
  obtain ⟨hstep, hmono, -⟩ := bisimulationStep_spec hM hcR hcT0 hcT1 hΔ
  obtain ⟨hfix, -, hrate⟩ := bisimulationMetric_unique hM cR hcT0 hcT1
  have hP : ∀ n, IsBoundedPseudometric B0 (F^[n] 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun s t => ⟨le_rfl, ?_⟩, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by simp⟩
      obtain ⟨a⟩ := ‹Nonempty A›
      have := (abs_nonneg _).trans (hΔ s s a)
      exact div_nonneg (mul_nonneg hcR this) (by linarith)
    | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  set K := ∑ x, ∑ y, |D x y|
  have hK : ∀ s t, |(0 : S → S → ℝ) s t - D s t| ≤ K := fun s t => by
    rw [Pi.zero_apply, Pi.zero_apply, zero_sub, abs_neg]
    exact (Finset.single_le_sum (f := fun y => |D s y|) (fun y _ => abs_nonneg _)
      (Finset.mem_univ t)).trans (Finset.single_le_sum (f := fun x => ∑ y, |D x y|)
        (fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _) (Finset.mem_univ s))
  have lo := fun n s t => (abs_le.1 (hrate 0 K hK n s t)).1
  have hi := fun n s t => (abs_le.1 (hrate 0 K hK n s t)).2
  have hD : IsBoundedPseudometric B0 D := by
    refine ⟨fun s t => ⟨le_of_forall_pow hcT0 hcT1 (K := K) fun n => ?_,
      le_of_forall_pow hcT0 hcT1 (K := K) fun n => ?_⟩, fun s => ?_, fun s t => ?_,
      fun s t u => le_of_forall_pow hcT0 hcT1 (K := 3 * K) fun n => ?_⟩
    · linarith [hi n s t, ((hP n).1 s t).1]
    · linarith [lo n s t, ((hP n).1 s t).2]
    · refine le_antisymm (le_of_forall_pow hcT0 hcT1 (K := K) fun n => ?_)
        (le_of_forall_pow hcT0 hcT1 (K := K) fun n => ?_)
      · linarith [lo n s s, (hP n).2.1 s]
      · linarith [hi n s s, (hP n).2.1 s]
    · refine le_antisymm (le_of_forall_pow hcT0 hcT1 (K := 2 * K) fun n => ?_)
        (le_of_forall_pow hcT0 hcT1 (K := 2 * K) fun n => ?_)
      · linarith [lo n s t, hi n t s, (hP n).2.2.1 s t]
      · linarith [lo n t s, hi n s t, (hP n).2.2.1 s t]
    · linarith [lo n s t, hi n s u, hi n u t, (hP n).2.2.2 s t u]
  refine ⟨hD, monotone_nat_of_le_succ fun n => ?_, fun n => ?_, fun n s t => hrate 0 B0
    (fun s t => ?_) n s t⟩
  · induction n with
    | zero => exact fun s t => ((hP 1).1 s t).1
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (n + 1)]
      exact hmono _ _ ih
  · induction n with
    | zero => exact fun s t => (hD.1 s t).1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hmono _ _ ih).trans (le_of_eq hfix)
  · rw [Pi.zero_apply, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg (hD.1 s t).1]
    exact (hD.1 s t).2

end Cslib.Algorithms.Lean.MarkovDecision.BisimulationMetric
