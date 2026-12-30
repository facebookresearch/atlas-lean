/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability

/-! # On which statistic should importance weights be conditioned?

Off-policy evaluation estimates the expected return of a target policy `π` from trajectories of a
behaviour policy `μ`. If the target trajectory law vanishes wherever the behaviour trajectory law
does, weighting the return `G(ω)` of a trajectory `ω` by the ratio `ρ(ω) = P_π(ω) / P_μ(ω)` of the
laws of trajectories gives an unbiased estimate, whose variance can be huge over long horizons. The
ratio can be replaced by its conditional expectation under `μ` given a statistic `f` of the
trajectory, which is the weight `w_f(ω) = P_π(f = f(ω)) / P_μ(f = f(ω))` (`condWeight`). This file
compares the statistics, on a finite set of trajectories, with expectations and variances as finite
sums (`expectation`, `variance` of `FiniteProbability`).

* `condWeight_unbiased_variance_le`: among the statistics that determine the return, the return
  itself is the best one, and every such statistic does better than the full ratio. More precisely,
  if the return is a function of `f`, then `w_f G` is unbiased, and conditioning on a coarser
  statistic that still determines the return does not increase the variance.
* `marginalizedWeights_sum_variance`: for a return that is a sum over times, weighting each reward
  by the weight conditioned on the action of its time can increase the variance of the sum compared
  with the per-decision weights (conditioned on the actions up to that time), although it does not
  increase the variance of any single term. The example has two decisions in one state, rewards `-1`
  then `+1`, and `π = μ` at the second time: the per-decision estimate has variance `0`, while the
  other has the variance `∑ π₀² / μ₀ - 1 > 0`.

The proofs use a conditional expectation given `f` written as a ratio of sums over the fibres of
`f` (private): it is a projection (`∑ P E[X | f] H = ∑ P X H` for `H` constant on the fibres), it
satisfies the tower property, and its second moment is at most that of `X`. The weight `w_f` is the
conditional expectation of `ρ` given `f`, and for `f'` coarser than `f` with the return a function
of `f'`, `w_{f'} G` is the conditional expectation of `w_f G` given `f'`.

## References

* M. Rowland, A. Harutyunyan, H. van Hasselt, D. Borsa, T. Schaul, R. Munos and W. Dabney,
  *Conditional Importance Sampling for Off-Policy Learning*, International Conference on Artificial
  Intelligence and Statistics (AISTATS), 2020: Section 4.1, Propositions 4.2, 4.3 and 4.4, proofs in
  Appendix A; Proposition 5.1 (not read; unverified).
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteProbability

namespace Cslib.Algorithms.Lean.MarkovDecision.ConditionalImportanceWeights

variable {Ω B : Type*} [Fintype Ω] [DecidableEq B]

/-- **The mass of the fibre of a statistic through a point.** Let $\Omega$ be a finite set, $P :
\Omega \to \mathbb{R}$ real masses, $f : \Omega \to B$ a statistic and $\omega \in \Omega$. The mass
of the fibre of $f$ through $\omega$ is $P(f = f(\omega)) = \sum_{\omega' : f(\omega') = f(\omega)}
P(\omega')$.

Source: introduced here as notation. -/
def fiberMass (P : Ω → ℝ) (f : Ω → B) (ω : Ω) : ℝ :=
  ∑ ω', if f ω' = f ω then P ω' else 0

/-- **The importance weight conditioned on a statistic.** Let $\Omega$ be a finite set of
trajectories, $P_\pi$ and $P_\mu$ real masses on $\Omega$ and $f$ a statistic of the trajectories.
The weight conditioned on $f$ is $w_f(\omega) = P_\pi(f = f(\omega)) / P_\mu(f = f(\omega))$, where
a quotient by $0$ is read as $0$.

Source: the conditioned importance weight of M. Rowland, A. Harutyunyan, H. van Hasselt, D. Borsa,
T. Schaul, R. Munos and W. Dabney, *Conditional Importance Sampling for Off-Policy Learning*,
International Conference on Artificial Intelligence and Statistics (AISTATS), 2020, whose
Proposition 5.1 writes it as the ratio of the probabilities of the observed value of the statistic
under the two policies (not read; unverified). -/
noncomputable def condWeight (Pπ Pμ : Ω → ℝ) (f : Ω → B) (ω : Ω) : ℝ :=
  fiberMass Pπ f ω / fiberMass Pμ f ω

/-- **The product of two mass functions.** For a set $A$ and $p, q : A \to \mathbb{R}$, the product
is the function $(a, b) \mapsto p(a)\, q(b)$ on $A \times A$; for probability laws it is the law of
two independent draws.

Source: introduced here as notation. -/
def productMass {A : Type*} (p q : A → ℝ) : A × A → ℝ := fun ω ↦ p ω.1 * q ω.2

/-! ### Conditional expectations by finite sums -/

-- The conditional expectation of `X` given `f` under `P`: the average of `X` over the fibre.
private noncomputable def condExpFin (P : Ω → ℝ) (f : Ω → B) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ ω', if f ω' = f ω then P ω' * X ω' else 0) / fiberMass P f ω

-- The fibre mass depends only on the value of `f`.
private theorem fiberMass_congr (P : Ω → ℝ) (f : Ω → B) {ω ω' : Ω} (h : f ω' = f ω) :
    fiberMass P f ω' = fiberMass P f ω := by
  simp only [fiberMass, h]

-- The conditional expectation depends only on the value of `f`.
private theorem condExpFin_congr (P : Ω → ℝ) (f : Ω → B) (X : Ω → ℝ) {ω ω' : Ω}
    (h : f ω' = f ω) : condExpFin P f X ω' = condExpFin P f X ω := by
  simp only [condExpFin, fiberMass, h]

-- A point has at most the mass of its fibre.
private theorem le_fiberMass {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (f : Ω → B) (ω : Ω) :
    P ω ≤ fiberMass P f ω := by
  have := single_le_sum (f := fun ω' ↦ if f ω' = f ω then P ω' else 0)
    (fun ω' _ ↦ by split_ifs <;> simp [hP]) (mem_univ ω)
  simpa [fiberMass] using this

-- Projection: for `H` constant on the fibres, `∑ P (E[X | f] H) = ∑ P (X H)`.
private theorem sum_condExpFin_mul {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (f : Ω → B) (X H : Ω → ℝ)
    (hH : ∀ ω ω', f ω = f ω' → H ω = H ω') :
    ∑ ω, P ω * (condExpFin P f X ω * H ω) = ∑ ω, P ω * (X ω * H ω) := by
  have h1 : ∀ ω, P ω * (condExpFin P f X ω * H ω) =
      ∑ ω', if f ω' = f ω then P ω * H ω / fiberMass P f ω * (P ω' * X ω') else 0 := by
    intro ω
    rw [condExpFin, sum_div, sum_mul, mul_sum]
    refine sum_congr rfl fun ω' _ ↦ ?_
    split_ifs <;> ring
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ ↦ ?_
  have h2 : ∀ ω, (if f ω' = f ω then P ω * H ω / fiberMass P f ω * (P ω' * X ω') else 0) =
      (if f ω = f ω' then P ω else 0) * (H ω' / fiberMass P f ω' * (P ω' * X ω')) := by
    intro ω
    by_cases h : f ω' = f ω
    · simp only [h, ite_true, hH ω ω' h.symm, fiberMass_congr P f h]
      ring
    · simp [h, Ne.symm h]
  simp only [h2, ← sum_mul]
  change fiberMass P f ω' * _ = _
  rcases (hP ω').eq_or_lt with h0 | h0
  · rw [← h0]
    by_cases hD : fiberMass P f ω' = 0
    · rw [hD]; ring
    · field_simp
  · have hD : fiberMass P f ω' ≠ 0 := (h0.trans_le (le_fiberMass hP f ω')).ne'
    field_simp

-- Second moments: `∑ P E[X | f]² ≤ ∑ P X²`.
private theorem sum_condExpFin_sq_le {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (f : Ω → B) (X : Ω → ℝ) :
    ∑ ω, P ω * condExpFin P f X ω ^ 2 ≤ ∑ ω, P ω * X ω ^ 2 := by
  set c := condExpFin P f X
  have hc : ∑ ω, P ω * (c ω * c ω) = ∑ ω, P ω * (X ω * c ω) :=
    sum_condExpFin_mul hP f X c fun ω ω' h ↦ (condExpFin_congr P f X h.symm).symm
  have h0 : 0 ≤ ∑ ω, P ω * (X ω - c ω) ^ 2 :=
    sum_nonneg fun ω _ ↦ mul_nonneg (hP ω) (sq_nonneg _)
  have e : ∑ ω, P ω * (X ω - c ω) ^ 2 =
      ∑ ω, P ω * X ω ^ 2 - 2 * ∑ ω, P ω * (X ω * c ω) + ∑ ω, P ω * (c ω * c ω) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ ↦ by ring
  have e2 : ∑ ω, P ω * c ω ^ 2 = ∑ ω, P ω * (c ω * c ω) :=
    sum_congr rfl fun ω _ ↦ by ring
  linarith

-- Tower property: for `f'` coarser than `f`, `E[E[X | f] | f'] = E[X | f']`.
private theorem condExpFin_condExpFin {B' : Type*} [DecidableEq B'] {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) (f : Ω → B) (f' : Ω → B') (hff : ∀ ω ω', f ω = f ω' → f' ω = f' ω')
    (X : Ω → ℝ) (ω : Ω) : condExpFin P f' (condExpFin P f X) ω = condExpFin P f' X ω := by
  have hdef : ∀ Z : Ω → ℝ, condExpFin P f' Z ω =
      (∑ ω', P ω' * (Z ω' * if f' ω' = f' ω then 1 else 0)) / fiberMass P f' ω := by
    intro Z
    simp only [condExpFin]
    congr 1
    refine sum_congr rfl fun ω' _ ↦ ?_
    split_ifs <;> ring
  rw [hdef, hdef, sum_condExpFin_mul hP f X _ fun a a' h ↦ by simp only [hff a a' h]]

-- Pulling out: for `G` constant on the fibres, `E[Y G | f] = E[Y | f] G`.
private theorem condExpFin_mul (P : Ω → ℝ) (f : Ω → B) (Y G : Ω → ℝ)
    (hG : ∀ ω ω', f ω = f ω' → G ω = G ω') (ω : Ω) :
    condExpFin P f (fun ω ↦ Y ω * G ω) ω = condExpFin P f Y ω * G ω := by
  simp only [condExpFin, div_mul_eq_mul_div, sum_mul]
  congr 1
  refine sum_congr rfl fun ω' _ ↦ ?_
  split_ifs with h
  · rw [hG ω' ω h]; ring
  · ring

-- The conditioned weight is the conditional expectation of the ratio `P_π / P_μ` given `f`.
private theorem condWeight_eq_condExpFin {Pπ Pμ : Ω → ℝ} (hac : ∀ ω, Pμ ω = 0 → Pπ ω = 0)
    (f : Ω → B) (ω : Ω) :
    condWeight Pπ Pμ f ω = condExpFin Pμ f (fun ω ↦ Pπ ω / Pμ ω) ω := by
  simp only [condWeight, condExpFin, fiberMass]
  congr 1
  refine sum_congr rfl fun ω' _ ↦ ?_
  split_ifs
  · by_cases h0 : Pμ ω' = 0
    · rw [h0, hac ω' h0]; simp
    · field_simp
  · rfl

-- Conditioning on a coarser statistic does not increase the variance of the weighted return.
private theorem variance_condWeight_le {B' : Type*} [DecidableEq B'] {Pπ Pμ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ Pμ ω) (hμ1 : ∑ ω, Pμ ω = 1) (hac : ∀ ω, Pμ ω = 0 → Pπ ω = 0) (G : Ω → ℝ)
    (f : Ω → B) (f' : Ω → B') (hff : ∀ ω ω', f ω = f ω' → f' ω = f' ω')
    (hG : ∀ ω ω', f' ω = f' ω' → G ω = G ω') :
    variance Pμ (fun ω ↦ condWeight Pπ Pμ f' ω * G ω) ≤
      variance Pμ (fun ω ↦ condWeight Pπ Pμ f ω * G ω) := by
  set Y := fun ω ↦ condWeight Pπ Pμ f ω * G ω
  -- The coarser weighted return is the conditional expectation of the finer one.
  have hc : (fun ω ↦ condWeight Pπ Pμ f' ω * G ω) = condExpFin Pμ f' Y := by
    funext ω
    rw [condExpFin_mul Pμ f' _ G hG ω]
    congr 1
    rw [condWeight_eq_condExpFin hac]
    have : (fun ω ↦ condWeight Pπ Pμ f ω) = condExpFin Pμ f (fun ω ↦ Pπ ω / Pμ ω) :=
      funext fun ω ↦ condWeight_eq_condExpFin hac f ω
    simp only [this]
    exact (condExpFin_condExpFin hμ f f' hff _ ω).symm
  rw [hc, variance_eq_sub hμ1, variance_eq_sub hμ1]
  have hmean : expectation Pμ (condExpFin Pμ f' Y) = expectation Pμ Y := by
    have := sum_condExpFin_mul hμ f' Y (fun _ ↦ 1) fun _ _ _ ↦ rfl
    simpa [expectation] using this
  have hsq := sum_condExpFin_sq_le hμ f' Y
  simp only [expectation] at hmean ⊢
  rw [hmean]
  linarith

-- The weight conditioned on the whole trajectory is the ratio `P_π / P_μ`.
private theorem condWeight_id [DecidableEq Ω] (Pπ Pμ : Ω → ℝ) (ω : Ω) :
    condWeight Pπ Pμ id ω = Pπ ω / Pμ ω := by
  simp [condWeight, fiberMass]

/-! ### The theorems -/

/-- **Among the statistics that determine the return, conditioning the importance weight on the
return itself gives the smallest variance, and every such statistic does better than the full
ratio.** Let $\Omega$ be a finite set of trajectories, $P_\mu$ a probability law on $\Omega$
(the behaviour policy), $P_\pi$ real masses on $\Omega$ (the target policy) that vanish wherever
$P_\mu$ does, and $G : \Omega \to \mathbb{R}$ the return. Write $E_\mu[X] = \sum_\omega
P_\mu(\omega) X(\omega)$, $E_\pi$ likewise, and $\mathrm{Var}_\mu(X) = E_\mu[(X - E_\mu[X])^2]$.
For a statistic $f$ of the trajectories, the weight conditioned on $f$ is
$w_f(\omega) = P_\pi(f = f(\omega)) / P_\mu(f = f(\omega))$ (with $x/0 = 0$); for $f$ the identity
it is the ratio $\rho(\omega) = P_\pi(\omega)/P_\mu(\omega)$.

1. If $G$ is a function of $f$, then $E_\mu[w_f G] = E_\pi[G]$.
2. If $f'$ is a function of $f$ and $G$ is a function of $f'$, then
   $\mathrm{Var}_\mu(w_{f'} G) \le \mathrm{Var}_\mu(w_f G)$.
3. If $G$ is a function of $f$, then
   $\mathrm{Var}_\mu(w_G G) \le \mathrm{Var}_\mu(w_f G) \le \mathrm{Var}_\mu(\rho G)$.

Source: item 1 and the right inequality of item 3 are Proposition 4.2, item 2 is Proposition 4.3,
and the left inequality of item 3 is Proposition 4.4 of M. Rowland, A. Harutyunyan, H. van Hasselt,
D. Borsa, T. Schaul, R. Munos and W. Dabney, *Conditional Importance Sampling for Off-Policy
Learning*, International Conference on Artificial Intelligence and Statistics (AISTATS), 2020,
Section 4.1, proofs in Appendix A (not read; unverified), there for the trajectories of a decision
process with finitely many states and actions and finitely supported rewards. Derived here: the
statements on any finite set with a probability law $P_\mu$ that need not come from a decision
process and with real masses $P_\pi$ that vanish where $P_\mu$ does, with their proofs. -/
theorem condWeight_unbiased_variance_le {B' : Type*} [DecidableEq B']
    {Pπ Pμ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ Pμ ω) (hμ1 : ∑ ω, Pμ ω = 1)
    (hac : ∀ ω, Pμ ω = 0 → Pπ ω = 0) (G : Ω → ℝ) :
    (∀ f : Ω → B, (∀ ω ω', f ω = f ω' → G ω = G ω') →
      expectation Pμ (fun ω ↦ condWeight Pπ Pμ f ω * G ω) = expectation Pπ G) ∧
    (∀ (f : Ω → B) (f' : Ω → B'), (∀ ω ω', f ω = f ω' → f' ω = f' ω') →
      (∀ ω ω', f' ω = f' ω' → G ω = G ω') →
      variance Pμ (fun ω ↦ condWeight Pπ Pμ f' ω * G ω) ≤
        variance Pμ (fun ω ↦ condWeight Pπ Pμ f ω * G ω)) ∧
    (∀ f : Ω → B, (∀ ω ω', f ω = f ω' → G ω = G ω') →
      variance Pμ (fun ω ↦ condWeight Pπ Pμ G ω * G ω) ≤
          variance Pμ (fun ω ↦ condWeight Pπ Pμ f ω * G ω) ∧
        variance Pμ (fun ω ↦ condWeight Pπ Pμ f ω * G ω) ≤
          variance Pμ (fun ω ↦ Pπ ω / Pμ ω * G ω)) := by
  classical
  refine ⟨fun f hG ↦ ?_, fun f f' hff hG ↦ variance_condWeight_le hμ hμ1 hac G f f' hff hG,
    fun f hG ↦ ⟨variance_condWeight_le hμ hμ1 hac G f G hG fun _ _ h ↦ h, ?_⟩⟩
  · -- Unbiasedness: project the ratio on the fibres of `f`.
    simp only [expectation, condWeight_eq_condExpFin hac]
    rw [sum_condExpFin_mul hμ f _ G hG]
    refine sum_congr rfl fun ω _ ↦ ?_
    by_cases h0 : Pμ ω = 0
    · rw [h0, hac ω h0]; ring
    · field_simp
  · have h := variance_condWeight_le hμ hμ1 hac G (id : Ω → Ω) f
      (fun ω ω' h ↦ by rw [show ω = ω' from h]) hG
    simpa only [condWeight_id] using h

section TwoDecisions

variable {A : Type*} [Fintype A] [DecidableEq A]

-- The fibre of the first action under a product law has the mass of that action.
private theorem fiberMass_fst {p ν : A → ℝ} (hν₁ : ∑ a, ν a = 1) (ω : A × A) :
    fiberMass (productMass p ν) Prod.fst ω = p ω.1 := by
  simp only [fiberMass, productMass, Fintype.sum_prod_type]
  rw [sum_eq_single ω.1 (fun a _ ha ↦ by simp [ha]) (by simp)]
  simp [← mul_sum, hν₁]

-- The fibre of the second action under a product law has the mass of that action.
private theorem fiberMass_snd {p ν : A → ℝ} (hp₁ : ∑ a, p a = 1) (ω : A × A) :
    fiberMass (productMass p ν) Prod.snd ω = ν ω.2 := by
  simp only [fiberMass, productMass, Fintype.sum_prod_type]
  have : ∀ a, (∑ b, if b = ω.2 then p a * ν b else 0) = p a * ν ω.2 := fun a ↦ by simp
  simp only [this, ← sum_mul, hp₁, one_mul]

/-- **For a sum of rewards over two times, weights conditioned on the action of each time can give a
larger variance than the per-decision weights.** Consider trajectories of two decisions in a single
state: actions $a_0$ and $a_1$ from a finite set $A$, drawn independently. The behaviour policy
draws $a_0$ from $\mu_0$ and the target weighting uses real masses $\pi_0$ summing to $1$, with
$\mu_0>0$ a probability law and $\pi_0\ne\mu_0$. Both use the same probability law $\nu$ at the
second decision. When $\pi_0\ge0$, it is the law of a target policy; otherwise the target
expressions are signed weighted sums. The rewards are $-1$ at time $0$ and $+1$ at time $1$. For a
statistic $f$ of the trajectory, let $w_f$ be the target mass of the observed fibre divided by its
behaviour probability, with division by zero read as zero. When the target masses are nonnegative,
this is the ratio of the two fibre probabilities; for signed target masses it is a signed weight.
The per-decision estimate weighs the reward of each time by the weight conditioned on the actions up
to that time, $-w_{a_0} + w_{(a_0, a_1)}$, and the marginalized estimate by the weight conditioned
on the action of that time, $-w_{a_0} + w_{a_1}$. Variances are taken under the behaviour law.

1. At time $1$ the term of the marginalized estimate has variance at most that of the per-decision
   term: $\mathrm{Var}(w_{a_1}) \le \mathrm{Var}(w_{(a_0, a_1)})$ (the terms at time $0$ agree).
2. The per-decision estimate has variance $0$.
3. The marginalized estimate has variance $\sum_a \pi_0(a)^2/\mu_0(a) - 1$.
4. This variance is positive.

The first item compares one term, the others compare the sums.

Source: item 1 is a case of Proposition 4.3 of M. Rowland, A. Harutyunyan, H. van Hasselt, D. Borsa,
T. Schaul, R. Munos and W. Dabney, *Conditional Importance Sampling for Off-Policy Learning*,
International Conference on Artificial Intelligence and Statistics (AISTATS), 2020 (not read;
unverified). Derived here: the example with two decisions in one state, items 2 to 4, with their
proofs. -/
theorem marginalizedWeights_sum_variance {μ₀ π₀ ν : A → ℝ} (hμ₀ : ∀ a, 0 < μ₀ a)
    (hν : ∀ a, 0 ≤ ν a) (hμ₁ : ∑ a, μ₀ a = 1) (hπ₁ : ∑ a, π₀ a = 1)
    (hν₁ : ∑ a, ν a = 1) (hne : π₀ ≠ μ₀) :
    variance (productMass μ₀ ν) (condWeight (productMass π₀ ν) (productMass μ₀ ν) Prod.snd) ≤
        variance (productMass μ₀ ν) (condWeight (productMass π₀ ν) (productMass μ₀ ν) id) ∧
    variance (productMass μ₀ ν) (fun ω ↦ condWeight (productMass π₀ ν) (productMass μ₀ ν)
        Prod.fst ω * (-1) + condWeight (productMass π₀ ν) (productMass μ₀ ν) id ω * 1) = 0 ∧
    variance (productMass μ₀ ν) (fun ω ↦ condWeight (productMass π₀ ν) (productMass μ₀ ν)
        Prod.fst ω * (-1) + condWeight (productMass π₀ ν) (productMass μ₀ ν) Prod.snd ω * 1) =
      ∑ a, π₀ a ^ 2 / μ₀ a - 1 ∧
    0 < ∑ a, π₀ a ^ 2 / μ₀ a - 1 := by
  set Pμ := productMass μ₀ ν
  set Pπ := productMass π₀ ν
  have hPμ : ∀ ω, 0 ≤ Pμ ω := fun ω ↦ mul_nonneg (hμ₀ ω.1).le (hν ω.2)
  have hPμ1 : ∑ ω, Pμ ω = 1 := by
    simp only [Pμ, productMass, Fintype.sum_prod_type, ← mul_sum, hν₁, mul_one, hμ₁]
  have hac : ∀ ω, Pμ ω = 0 → Pπ ω = 0 := fun ω h ↦ by
    have hν0 : ν ω.2 = 0 := (mul_eq_zero.1 h).resolve_left (hμ₀ ω.1).ne'
    simp [Pπ, productMass, hν0]
  -- The weights, on the support of the behaviour law.
  have hfst : ∀ ω, condWeight Pπ Pμ Prod.fst ω = π₀ ω.1 / μ₀ ω.1 := fun ω ↦ by
    simp only [condWeight, Pπ, Pμ, fiberMass_fst hν₁]
  have hid : ∀ ω, Pμ ω ≠ 0 → condWeight Pπ Pμ id ω = π₀ ω.1 / μ₀ ω.1 := fun ω h ↦ by
    have hν0 : ν ω.2 ≠ 0 := right_ne_zero_of_mul h
    rw [condWeight_id]
    simp only [Pπ, Pμ, productMass]
    field_simp
  have hsnd : ∀ ω, Pμ ω ≠ 0 → condWeight Pπ Pμ Prod.snd ω = 1 := fun ω h ↦ by
    have hν0 : ν ω.2 ≠ 0 := right_ne_zero_of_mul h
    simp only [condWeight, Pπ, Pμ, fiberMass_snd hπ₁, fiberMass_snd hμ₁, div_self hν0]
  -- A function that agrees with `X` on the support has the same variance.
  have hcongr : ∀ X Y : A × A → ℝ, (∀ ω, Pμ ω ≠ 0 → X ω = Y ω) →
      variance Pμ X = variance Pμ Y := fun X Y h ↦ by
    have he : ∀ Z : A × A → ℝ → ℝ, ∑ ω, Pμ ω * Z ω (X ω) = ∑ ω, Pμ ω * Z ω (Y ω) :=
      fun Z ↦ sum_congr rfl fun ω _ ↦ by
        by_cases h0 : Pμ ω = 0
        · simp [h0]
        · rw [h ω h0]
    simp only [variance, expectation]
    rw [he fun _ x ↦ x]
    exact he fun _ x ↦ (x - ∑ ω, Pμ ω * Y ω) ^ 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- One term: conditioning on the action of its time instead of both actions.
    have h := variance_condWeight_le hPμ hPμ1 hac (fun _ ↦ 1) (id : A × A → A × A) Prod.snd
      (fun ω ω' h ↦ by rw [show ω = ω' from h]) fun _ _ _ ↦ rfl
    simpa only [mul_one] using h
  · -- The per-decision sum vanishes on the support.
    rw [hcongr _ (fun _ ↦ 0) fun ω h ↦ by rw [hfst, hid ω h]; ring]
    simp [variance, expectation]
  · -- The marginalized sum is `1 - π₀ / μ₀` of the first action.
    rw [hcongr _ (fun ω ↦ 1 - π₀ ω.1 / μ₀ ω.1) fun ω h ↦ by rw [hfst, hsnd ω h]; ring,
      variance_eq_sub hPμ1]
    have hE : expectation Pμ (fun ω ↦ 1 - π₀ ω.1 / μ₀ ω.1) = 0 := by
      simp only [expectation, Pμ, productMass, Fintype.sum_prod_type]
      have : ∀ a, (∑ b, μ₀ a * ν b * (1 - π₀ a / μ₀ a)) = μ₀ a - π₀ a := fun a ↦ by
        rw [← sum_mul, ← mul_sum, hν₁, mul_one]
        field_simp [(hμ₀ a).ne']
      simp only [this, sum_sub_distrib, hμ₁, hπ₁, sub_self]
    have hE2 : expectation Pμ (fun ω ↦ (1 - π₀ ω.1 / μ₀ ω.1) ^ 2) =
        ∑ a, π₀ a ^ 2 / μ₀ a - 1 := by
      simp only [expectation, Pμ, productMass, Fintype.sum_prod_type]
      have : ∀ a, (∑ b, μ₀ a * ν b * (1 - π₀ a / μ₀ a) ^ 2) =
          μ₀ a - 2 * π₀ a + π₀ a ^ 2 / μ₀ a := fun a ↦ by
        rw [← sum_mul, ← mul_sum, hν₁, mul_one]
        field_simp [(hμ₀ a).ne']
        ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ₁, hπ₁]
      ring
    rw [hE, hE2]
    ring
  · -- The chi-square divergence of `π₀` from `μ₀` is positive.
    have e : ∑ a, π₀ a ^ 2 / μ₀ a - 1 = ∑ a, (π₀ a - μ₀ a) ^ 2 / μ₀ a := by
      have : ∀ a, (π₀ a - μ₀ a) ^ 2 / μ₀ a = π₀ a ^ 2 / μ₀ a - 2 * π₀ a + μ₀ a := fun a ↦ by
        field_simp [(hμ₀ a).ne']
        ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ₁, hπ₁]
      ring
    rw [e]
    obtain ⟨a, ha⟩ : ∃ a, π₀ a ≠ μ₀ a := by
      by_contra h
      push Not at h
      exact hne (funext h)
    exact sum_pos' (fun b _ ↦ div_nonneg (sq_nonneg _) (hμ₀ b).le)
      ⟨a, mem_univ a, div_pos (by positivity [sub_ne_zero.2 ha]) (hμ₀ a)⟩

end TwoDecisions

end Cslib.Algorithms.Lean.MarkovDecision.ConditionalImportanceWeights
