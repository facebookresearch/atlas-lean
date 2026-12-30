/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
public import MathlibExt.InformationTheory.BlahutArimoto
import MathlibExt.InformationTheory.InformationMeasures
import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# How many skills the visited states can tell apart

A method that learns skills chooses stationary policies of a Markov decision process and weights on
them; a skill is a stationary policy, drawn once from the weights before the run. The method makes
the visited state tell as much as possible about the skill: it maximizes the mutual information
between the index of the skill and the visited state. How many skills can this objective use, and
does it ever need policies that randomize?

**Setting.** A finite set $S$ of states. A family of probability laws $W_x$ on $S$, indexed by a
finite set $X$ (the states that skill $x$ visits), and weights $p$, a probability law on $X$, have
the information $I(p) = \sum_{x : p(x) > 0} p(x) D(W_x \Vert q)$ in nats, where
$q = \sum_x p(x) W_x$ is the mixture and $D$ the relative entropy: the mutual information of an
index drawn once from $p$ and a state drawn from the law of the index. Its supremum over all weights
is the capacity $C$ of the family. For a Markov decision process with finite sets of states and
actions, $0 \le \gamma < 1$ and a start law $\mu$, the law of a stationary policy $\pi$ is its
normalized discounted occupancy of the states from $\mu$,
$d^\pi(t) = (1 - \gamma) \sum_{n \ge 0} \gamma^n \Pr(S_n = t)$: the policy of the skill runs from a
state drawn from $\mu$, and the visited state is read at a time drawn with the weights
$(1 - \gamma) \gamma^n$.

* `exists_few_laws`: weights on any finite family of laws on $S$ can be moved to at most $|S|$ of
  the laws, only where the weights are positive, with the same mixture and at least the same
  information; for a nonempty family, some weights on at most $|S|$ laws attain the largest
  information.
* `optimal_weights`: $I(p) = \sum_{x : p(x) > 0} p(x) D(W_x \Vert q)$; weights attain $C$ exactly
  when $D(W_x \Vert q) \le I(p)$ for every $x$; then $D(W_x \Vert q) = C$ wherever $p(x) > 0$.
* `visitLaw`: the law $d^\pi$ of the states visited by a stationary policy from the start law.
* `detVisitLaw`: the law $d^\sigma$ for a deterministic stationary policy $\sigma$.
* `deterministic_skills`: for $0 \le \gamma < 1$ and a start law, weights on finitely many
  stationary policies can be replaced by weights on at most $|S|$ deterministic stationary policies
  with the same mixture and at least the same information.
* `best_skills`: for $0 \le \gamma < 1$ and a start law, the capacity $C$ of the laws of the
  deterministic stationary policies bounds the information of weights on any finitely many
  stationary policies, is attained on at most $|S|$ deterministic stationary policies when there is
  an action, and at all weights on deterministic stationary policies that attain it every stationary
  policy has $D(d^\pi \Vert q) \le C$, the policies of positive weight have $D(d^\sigma \Vert q) =
  C$; and $C \le \log |S|$.
* `starProcess`: the star process, in which the centre leads to any state and the other states keep
  themselves.
* `exists_needing_card_skills`: for $n \ge 2$ and $1 - 1/n < \gamma < 1$, in the star process with
  $n$ states started at its centre, all weights on deterministic stationary policies that attain the
  largest information are positive on at least $n$ of them, and some on exactly $n$.

**Reading.** For finitely many laws on a finite set $S$, weights on at most $|S|$ of them give at
least the information of any weights. For the states visited from a start law in a finite Markov
decision process with $0 \le \gamma < 1$ and at least one action, weights on at most $|S|$
deterministic stationary policies attain the largest information of weights on finitely many
stationary policies: more skills than states, or skills that randomize, do not increase this
objective. Among deterministic stationary policies, $|S|$ skills can be needed: in the star process
with $n \ge 2$ states and $1 - 1/n < \gamma < 1$, all weights on deterministic stationary policies
that attain the largest information are positive on at least $n$ of them, and some on exactly $n$.
The count concerns the objective only, not the use of further skills for later tasks. When weights
on the deterministic stationary policies attain the capacity $C$, no stationary policy visits states
further from the mixture than $C$ in relative entropy, and the skills of positive weight are all
exactly at $C$. In the process with two states in which the start state can be kept or left for a
state that keeps itself, started in the first state with $\gamma = 1/2$, the deterministic laws are
$(1, 0)$ and $(1/2, 1/2)$, the weights $3/5$ on keeping and $2/5$ on leaving attain $C = \log(5/4)$,
and both laws are at $\log(5/4)$ from the mixture $(4/5, 1/5)$ (a test).

**Not claimed:** that a learning method finds weights of largest information, skills that depend on
time or on the history, information about actions or whole trajectories, and the least number of
skills needed in a given process.

## References

* Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
  Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication version
  of August 16, 2024 (not read; unverified)
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025 (not read; unverified)
* R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968 (not read;
  unverified), for the conditions on an input law that attains the capacity
* B. Eysenbach, R. Salakhutdinov and S. Levine, *The Information Geometry of Unsupervised
  Reinforcement Learning*, International Conference on Learning Representations (ICLR), 2022 (not
  read; unverified), on skills learned with a mutual information
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.DistinguishableSkills

open Finset MeasureTheory InformationTheory InformationTheory.BlahutArimoto
open MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange (expectation)
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)
open MetaMathlibExt (pmfReal)
open scoped ENNReal

section Laws

variable {X S : Type*} [Fintype X] [Fintype S]

-- Masses are nonnegative.
private theorem mass_nonneg {Z : Type*} (p : PMF Z) (z : Z) : 0 ≤ mass p z := ENNReal.toReal_nonneg

-- Masses are at most one.
private theorem mass_le_one {Z : Type*} (p : PMF Z) (z : Z) : mass p z ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one z)

-- A mass is zero exactly when the law gives the point no weight.
private theorem mass_eq_zero_iff {Z : Type*} (p : PMF Z) (z : Z) : mass p z = 0 ↔ p z = 0 := by
  simp [mass, pmfReal, ENNReal.toReal_eq_zero_iff, p.apply_ne_top z]

-- Two laws with the same masses are equal.
private theorem ext_mass {Z : Type*} {p q : PMF Z} (h : ∀ z, mass p z = mass q z) : p = q :=
  PMF.ext fun z => (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top z) (q.apply_ne_top z)).1 (h z)

-- The law with given real weights.
private noncomputable def ofWeights {Z : Type*} [Fintype Z] (w : Z → ℝ) (h0 : ∀ z, 0 ≤ w z)
    (h1 : ∑ z, w z = 1) : PMF Z :=
  PMF.ofFintype (fun z => ENNReal.ofReal (w z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => h0 z, h1, ENNReal.ofReal_one])

-- The masses of the law with given weights.
private theorem mass_ofWeights {Z : Type*} [Fintype Z] (w : Z → ℝ) (h0 : ∀ z, 0 ≤ w z)
    (h1 : ∑ z, w z = 1) (z : Z) : mass (ofWeights w h0 h1) z = w z := by
  simp [mass, pmfReal, ofWeights, ENNReal.toReal_ofReal (h0 z)]

-- The entropy of a law, in nats.
private noncomputable def ent {Z : Type*} [Fintype Z] (r : PMF Z) : ℝ :=
  ∑ z, Real.negMulLog (mass r z)

-- The entropy is nonnegative.
private theorem ent_nonneg {Z : Type*} [Fintype Z] (r : PMF Z) : 0 ≤ ent r :=
  sum_nonneg fun z _ => Real.negMulLog_nonneg (mass_nonneg r z) (mass_le_one r z)

-- The entropy is minus the cross term of a law with itself.
private theorem ent_eq_neg_cross {Z : Type*} [Fintype Z] (r : PMF Z) : ent r = -cross r r := by
  simp only [ent, cross, avg, expectation, Real.negMulLog, neg_mul, sum_neg_distrib]

-- The information as the entropy of the mixture minus the mean entropy of the laws, from
-- `information_eq` in the notation of this module.
private theorem information_eq_ent (W : X → PMF S) (p : PMF X) :
    information W p = ent (p.bind W) - ∑ x, mass p x * ent (W x) := by
  simp only [information_eq, avg, expectation, ent_eq_neg_cross]
  simp only [mul_neg, sum_neg_distrib]
  ring

-- One step of the descent: weights with more than `|S|` nonzero entries can be replaced by weights
-- with fewer nonzero entries, the same mixture and at least the same information.
private theorem descent_step (W : X → PMF S) (p' : PMF X)
    (hcard : Fintype.card S < #{x | p' x ≠ 0}) :
    ∃ p'' : PMF X, (∀ x, p'' x ≠ 0 → p' x ≠ 0) ∧ #{x | p'' x ≠ 0} < #{x | p' x ≠ 0} ∧
      p''.bind W = p'.bind W ∧ information W p' ≤ information W p'' := by
  classical
  set T := ({x | p' x ≠ 0} : Finset X) with hT
  -- the laws of the support are linearly dependent
  have hdep : ¬ LinearIndependent ℝ (fun i : T => fun y => mass (W i) y) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  set v : X → ℝ := fun x => if h : x ∈ T then g ⟨x, h⟩ else 0 with hv
  have hvT : ∀ x, x ∉ T → v x = 0 := fun x hx => by simp [hv, hx]
  have hsumT : ∀ f : X → ℝ, ∑ x, v x * f x = ∑ i : T, g i * f i := fun f => by
    rw [← sum_subset (subset_univ T) fun x _ hx => by rw [hvT x hx, zero_mul],
      ← sum_coe_sort T]
    refine sum_congr rfl fun i _ => ?_
    simp [hv, i.2]
  have hcomb : ∀ y, ∑ x, v x * mass (W x) y = 0 := fun y => by
    rw [hsumT fun x => mass (W x) y]
    have := congrFun hg y
    simpa [Finset.sum_apply] using this
  have hsum0 : ∑ x, v x = 0 := by
    have h : ∑ y, ∑ x, v x * mass (W x) y = 0 := sum_eq_zero fun y _ => hcomb y
    rw [sum_comm] at h
    simpa [← mul_sum, sum_toReal_eq_one] using h
  have hvne : v i₀ ≠ 0 := by simp [hv, i₀.2, hi₀]
  -- choose the direction in which the mean entropy does not increase
  set u : X → ℝ := if ∑ x, v x * ent (W x) ≤ 0 then v else -v with hu
  have hu_ent : ∑ x, u x * ent (W x) ≤ 0 := by
    by_cases h : ∑ x, v x * ent (W x) ≤ 0
    · simp [hu, h]
    · simp only [hu, h, ↓reduceIte, Pi.neg_apply, neg_mul, sum_neg_distrib, neg_nonpos]
      linarith
  have hu_comb : ∀ y, ∑ x, u x * mass (W x) y = 0 := fun y => by
    by_cases h : ∑ x, v x * ent (W x) ≤ 0
    · simpa [hu, h] using hcomb y
    · simp [hu, h, hcomb y]
  have hu_sum : ∑ x, u x = 0 := by
    by_cases h : ∑ x, v x * ent (W x) ≤ 0
    · simp [hu, h, hsum0]
    · simp [hu, h, hsum0]
  have hu_T : ∀ x, x ∉ T → u x = 0 := fun x hx => by
    by_cases h : ∑ x, v x * ent (W x) ≤ 0 <;> simp [hu, h, hvT x hx]
  have hu_ne : u i₀ ≠ 0 := by
    by_cases h : ∑ x, v x * ent (W x) ≤ 0 <;> simp [hu, h, hvne]
  -- some entry of the direction is negative
  have hneg : ({x | u x < 0} : Finset X).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hnn : ∀ x, 0 ≤ u x := fun x => by
      by_contra hx
      have : x ∈ ({x | u x < 0} : Finset X) := by simp; linarith
      rw [hcon] at this
      simp at this
    have := (sum_eq_zero_iff_of_nonneg fun x _ => hnn x).1 hu_sum (↑i₀) (mem_univ _)
    exact hu_ne this
  obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image _ (fun x => mass p' x / (-u x)) hneg
  have hx₀neg : u x₀ < 0 := by simpa using hx₀
  set τ := mass p' x₀ / (-u x₀) with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (mass_nonneg p' x₀) (by linarith)
  set w : X → ℝ := fun x => mass p' x + τ * u x with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    by_cases hx : u x < 0
    · have h1 := hmin x (by simpa using hx)
      have h2 : τ * (-u x) ≤ mass p' x := by
        rw [hτ]
        calc mass p' x₀ / -u x₀ * -u x ≤ mass p' x / -u x * -u x :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = mass p' x := div_mul_cancel₀ _ (by linarith)
      simp only [hw]
      linarith
    · exact add_nonneg (mass_nonneg p' x) (mul_nonneg hτ0 (not_lt.1 hx))
  have hw1 : ∑ x, w x = 1 := by
    simp only [hw, sum_add_distrib, ← mul_sum, hu_sum, mul_zero, add_zero, sum_toReal_eq_one]
  set p'' := ofWeights w hw0 hw1 with hp''
  have hm : ∀ x, mass p'' x = w x := mass_ofWeights w hw0 hw1
  have hbind : p''.bind W = p'.bind W := ext_mass fun y => by
    simp only [PMF.toReal_bind_apply_of_fintype]
    simp only [hm, hw, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hu_comb, mul_zero,
      add_zero]
  have hsupp : ∀ x, p'' x ≠ 0 → p' x ≠ 0 := fun x hx => by
    intro h0
    have hxT : x ∉ T := by simp [hT, h0]
    apply hx
    rw [← mass_eq_zero_iff, hm]
    simp only [hw, hu_T x hxT, mul_zero, add_zero]
    exact (mass_eq_zero_iff p' x).2 h0
  refine ⟨p'', hsupp, ?_, hbind, ?_⟩
  · apply card_lt_card
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [hT, Finset.mem_filter, mem_univ, true_and] at hx ⊢
      exact hsupp x hx
    · have hx₀T : x₀ ∈ T := by
        by_contra h
        exact hx₀neg.ne (hu_T x₀ h)
      have := hsub hx₀T
      simp only [Finset.mem_filter, mem_univ, true_and] at this
      apply this
      rw [← mass_eq_zero_iff, hm]
      have hτu : τ * u x₀ = -mass p' x₀ := by
        have hne : u x₀ ≠ 0 := hx₀neg.ne
        rw [hτ, div_neg, neg_mul, div_mul_cancel₀ _ hne]
      simp only [hw, hτu]
      ring
  · rw [information_eq_ent, information_eq_ent, hbind]
    have : ∑ x, mass p'' x * ent (W x) = ∑ x, mass p' x * ent (W x) + τ * ∑ x, u x * ent (W x) := by
      simp only [hm, hw, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [this]
    nlinarith

-- The information as a function of real weights.
private noncomputable def infoOfWeights (W : X → PMF S) (w : X → ℝ) : ℝ :=
  ∑ y, Real.negMulLog (∑ x, w x * mass (W x) y) - ∑ x, w x * ent (W x)

-- The information of weights is the function of their masses.
private theorem information_eq_infoOfWeights (W : X → PMF S) (u : PMF X) :
    information W u = infoOfWeights W (fun x => mass u x) := by
  rw [information_eq_ent, infoOfWeights]
  simp only [ent, PMF.toReal_bind_apply_of_fintype]

-- Some weights attain the largest information: the information is continuous on the compact set
-- of weights.
private theorem exists_capacity [Nonempty X] (W : X → PMF S) :
    ∃ p : PMF X, information W p = capacity W := by
  classical
  set K : Set (X → ℝ) := {w | ∀ x, 0 ≤ w x} ∩ {w | ∑ x, w x = 1} with hK
  have hclosed : IsClosed K := by
    refine IsClosed.inter ?_
      (isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  have hcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed fun w hw =>
    ⟨fun x => hw.1 x, fun x => by
      have h := single_le_sum (fun x _ => hw.1 x) (mem_univ x)
      rw [hw.2] at h
      exact h⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : K.Nonempty :=
    ⟨fun x => mass (PMF.pure x₀) x, fun x => mass_nonneg _ x, sum_toReal_eq_one _⟩
  have hcont : Continuous (infoOfWeights W) := by
    unfold infoOfWeights
    exact (continuous_finsetSum _ fun y _ => Real.continuous_negMulLog.comp
      (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const)).sub
      (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const)
  obtain ⟨w, hwK, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  set p := ofWeights w hwK.1 hwK.2 with hpdef
  have hp : information W p = infoOfWeights W w := by
    rw [information_eq_infoOfWeights]
    congr 1
    funext x
    exact mass_ofWeights w hwK.1 hwK.2 x
  refine ⟨p, le_antisymm (information_le_capacity W p) ?_⟩
  refine ciSup_le fun u => ?_
  rw [hp, information_eq_infoOfWeights]
  exact isMaxOn_iff.1 hmax _ ⟨fun x => mass_nonneg u x, sum_toReal_eq_one u⟩

-- The descent repeated until at most `|S|` weights are positive.
private theorem few_laws_aux (W : X → PMF S) (p : PMF X) :
    ∃ p' : PMF X, (∀ x, p' x ≠ 0 → p x ≠ 0) ∧ #{x | p' x ≠ 0} ≤ Fintype.card S ∧
      p'.bind W = p.bind W ∧ information W p ≤ information W p' := by
  classical
  suffices h : ∀ n, ∀ p' : PMF X, #{x | p' x ≠ 0} = n → (∀ x, p' x ≠ 0 → p x ≠ 0) →
      p'.bind W = p.bind W → information W p ≤ information W p' →
      ∃ p'' : PMF X, (∀ x, p'' x ≠ 0 → p x ≠ 0) ∧ #{x | p'' x ≠ 0} ≤ Fintype.card S ∧
        p''.bind W = p.bind W ∧ information W p ≤ information W p'' from
    h _ p rfl (fun _ h => h) rfl le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p' hn hsub hbind hinfo
    by_cases hc : #{x | p' x ≠ 0} ≤ Fintype.card S
    · exact ⟨p', hsub, hc, hbind, hinfo⟩
    · obtain ⟨p'', h1, h2, h3, h4⟩ := descent_step W p' (not_le.1 hc)
      exact ih _ (hn ▸ h2) p'' rfl (fun x hx => hsub x (h1 x hx)) (h3.trans hbind)
        (hinfo.trans h4)

/-- **For finitely many laws on a finite set $S$, any weights can be moved to at most $|S|$ of the
laws with the same mixture and at least the same information, and, when there is at least one law,
some weights on at most $|S|$ of them attain the largest information.** Let $X$ and $S$ be finite
sets, $W_x$ a probability law on $S$ for every $x \in X$ and, for a probability law $p$ on $X$, the
information $I(p) = \sum_{(x, y) : p(x) W_x(y) > 0} p(x) W_x(y) \log \frac{W_x(y)}{q(y)}$ in nats,
the mutual information of an index $x$ drawn from $p$ and a point $y$ drawn from $W_x$, with
$q = \sum_x p(x) W_x$ the mixture; every denominator is positive. Then

1. for every probability law $p$ on $X$ there is a probability law $p'$ on $X$ with $p'(x) > 0$ only
   where $p(x) > 0$, $p'(x) > 0$ for at most $|S|$ points $x$, the same mixture,
   $\sum_x p'(x) W_x = \sum_x p(x) W_x$, and $I(p') \ge I(p)$;
2. if $X$ is nonempty, there is a probability law $p$ on $X$ with $p(x) > 0$ for at most $|S|$
   points $x$ and $I(p) = \sup_u I(u)$, the supremum over the probability laws $u$ on $X$: the
   largest information is attained.

Source: derived here, except that a law that attains the capacity of a channel with finitely many
inputs and outputs and is positive on at most as many inputs as there are outputs is in R. G.
Gallager, *Information Theory and Reliable Communication*, Wiley, 1968 (not read; unverified). -/
theorem exists_few_laws (W : X → PMF S) :
    (∀ p : PMF X, ∃ p' : PMF X, (∀ x, p' x ≠ 0 → p x ≠ 0) ∧ #{x | p' x ≠ 0} ≤ Fintype.card S ∧
      p'.bind W = p.bind W ∧ information W p ≤ information W p') ∧
    (Nonempty X → ∃ p : PMF X, #{x | p x ≠ 0} ≤ Fintype.card S ∧
      information W p = capacity W) := by
  classical
  have hfew : ∀ p : PMF X, ∃ p' : PMF X, (∀ x, p' x ≠ 0 → p x ≠ 0) ∧
      #{x | p' x ≠ 0} ≤ Fintype.card S ∧ p'.bind W = p.bind W ∧
        information W p ≤ information W p' := few_laws_aux W
  refine ⟨hfew, fun hX => ?_⟩
  have := hX
  obtain ⟨p, hp⟩ := exists_capacity W
  obtain ⟨p', -, hcard, -, hinfo⟩ := hfew p
  exact ⟨p', hcard, le_antisymm (information_le_capacity W p') (hp.symm.le.trans hinfo)⟩

-- Gibbs' inequality for one term.
private theorem mul_log_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 → b ≠ 0) :
    a * (Real.log b - Real.log a) ≤ b - a := by
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using hb
  · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm (hab ha'.ne'))
    rw [← Real.log_div hb'.ne' ha'.ne']
    calc a * Real.log (b / a) ≤ a * (b / a - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb' ha')) ha
      _ = b - a := by field_simp

-- At weights of largest information, every law is absolutely continuous with respect to the
-- mixture and its divergence from the mixture, in real form, is at most the information.
private theorem row_bound (W : X → PMF S) (p : PMF X)
    (hopt : ∀ u, information W u ≤ information W p) (x : X) :
    (∀ y, W x y ≠ 0 → (p.bind W) y ≠ 0) ∧
      -ent (W x) - ∑ y, mass (W x) y * Real.log (mass (p.bind W) y) ≤ information W p := by
  classical
  set q := p.bind W with hq
  set C := information W p with hC
  set w : S → ℝ := fun y => mass (W x) y with hw
  have hCq : C = ent q - ∑ z, mass p z * ent (W z) := information_eq_ent W p
  -- the weights moved by `t` towards `x`
  have key : ∀ t, 0 < t → t < 1 →
      -ent (W x) - ∑ y, w y * Real.log ((1 - t) * mass q y + t * w y) ≤ C := by
    intro t ht0 ht1
    set wt : X → ℝ := fun z => (1 - t) * mass p z + t * (if z = x then 1 else 0) with hwt
    have h0 : ∀ z, 0 ≤ wt z := fun z => add_nonneg
      (mul_nonneg (by linarith) (mass_nonneg p z)) (mul_nonneg ht0.le (by split_ifs <;> norm_num))
    have h1 : ∑ z, wt z = 1 := by
      simp only [hwt, sum_add_distrib, ← mul_sum, sum_toReal_eq_one, sum_ite_eq', mem_univ,
        ↓reduceIte]
      ring
    set pt := ofWeights wt h0 h1 with hpt
    set qt : S → ℝ := fun y => (1 - t) * mass q y + t * w y with hqt
    have hqt_eq : ∀ y, mass (pt.bind W) y = qt y := fun y => by
      simp only [PMF.toReal_bind_apply_of_fintype]
      simp only [hqt, hq, PMF.toReal_bind_apply_of_fintype, hpt, mass_ofWeights, hwt, add_mul,
        sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
        ↓reduceIte, hw]
    have hent : ent (pt.bind W) =
        -(1 - t) * ∑ y, mass q y * Real.log (qt y) - t * ∑ y, w y * Real.log (qt y) := by
      simp only [ent, hqt_eq, Real.negMulLog, hqt, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      ring
    have hgibbs : ∑ y, mass q y * Real.log (qt y) ≤ ∑ y, mass q y * Real.log (mass q y) := by
      have h := sum_le_sum fun y (_ : y ∈ univ) => mul_log_sub_le (mass_nonneg q y)
        (show 0 ≤ qt y from add_nonneg (mul_nonneg (by linarith) (mass_nonneg q y))
          (mul_nonneg ht0.le (mass_nonneg _ y)))
        (fun hy => (show 0 < qt y from add_pos_of_pos_of_nonneg
          (mul_pos (by linarith) (lt_of_le_of_ne (mass_nonneg q y) (Ne.symm hy)))
          (mul_nonneg ht0.le (mass_nonneg _ y))).ne')
      have hqt1 : ∑ y, qt y = 1 := by
        simp only [hqt, hw, sum_add_distrib, ← mul_sum, sum_toReal_eq_one]
        ring
      simp only [mul_sub, sum_sub_distrib, hqt1, sum_toReal_eq_one, sub_self] at h
      linarith
    have hmean : ∑ z, mass pt z * ent (W z) =
        (1 - t) * ∑ z, mass p z * ent (W z) + t * ent (W x) := by
      simp only [hpt, mass_ofWeights, hwt, add_mul, sum_add_distrib, mul_assoc, ← mul_sum,
        ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    have hinfo := hopt pt
    rw [information_eq_ent, hent, hmean] at hinfo
    have hentq : ent q = -∑ y, mass q y * Real.log (mass q y) := by
      simp only [ent, Real.negMulLog, neg_mul, sum_neg_distrib]
    have : t * (-ent (W x) - ∑ y, w y * Real.log (qt y)) ≤ t * C := by
      rw [hCq] at hinfo ⊢
      nlinarith
    exact le_of_mul_le_mul_left this ht0
  -- every law is absolutely continuous with respect to the mixture
  have hac : ∀ y, W x y ≠ 0 → q y ≠ 0 := by
    intro y₀ hy₀
    by_contra hq0
    have hw0 : 0 < w y₀ := lt_of_le_of_ne (mass_nonneg _ _)
      (Ne.symm ((mass_eq_zero_iff _ _).not.2 hy₀))
    have hqm : mass q y₀ = 0 := (mass_eq_zero_iff q y₀).2 hq0
    set K := (C + ent (W x)) / w y₀ with hK
    set t := min (1 / 2) (Real.exp (-K - 1) / w y₀) with ht
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (Real.exp_pos _) hw0)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hk := key t ht0 ht1
    have hrest : ∑ y, w y * Real.log ((1 - t) * mass q y + t * w y) ≤
        w y₀ * Real.log (t * w y₀) := by
      rw [← add_sum_erase _ _ (mem_univ y₀)]
      have hle : ∑ y ∈ univ.erase y₀, w y * Real.log ((1 - t) * mass q y + t * w y) ≤ 0 :=
        sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (mass_nonneg _ y)
          (Real.log_nonpos (add_nonneg (mul_nonneg (by linarith) (mass_nonneg q y))
            (mul_nonneg ht0.le (mass_nonneg _ y)))
            (by nlinarith [mass_le_one q y, mass_le_one (W x) y, mass_nonneg q y,
              mass_nonneg (W x) y]))
      rw [hqm, mul_zero, zero_add]
      linarith
    have hlog : Real.log (t * w y₀) < -K := by
      rw [Real.log_lt_iff_lt_exp (mul_pos ht0 hw0)]
      calc t * w y₀ ≤ Real.exp (-K - 1) / w y₀ * w y₀ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hw0.le
        _ = Real.exp (-K - 1) := div_mul_cancel₀ _ hw0.ne'
        _ < Real.exp (-K) := Real.exp_lt_exp.2 (by linarith)
    have hKw : K * w y₀ = C + ent (W x) := div_mul_cancel₀ _ hw0.ne'
    nlinarith
  refine ⟨hac, ?_⟩
  -- the limit `t → 0`
  have hcont : Filter.Tendsto
      (fun t => -ent (W x) - ∑ y, w y * Real.log ((1 - t) * mass q y + t * w y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-ent (W x) - ∑ y, w y * Real.log (mass q y))) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun y _ => ?_)
    by_cases hy : w y = 0
    · simp only [hy, zero_mul]
      exact tendsto_const_nhds
    · have hqy : mass q y ≠ 0 := (mass_eq_zero_iff q y).not.2
        (hac y ((mass_eq_zero_iff _ _).not.1 hy))
      have hlin : Filter.Tendsto (fun t : ℝ => (1 - t) * mass q y + t * w y) (nhds 0)
          (nhds (mass q y)) := by
        have hc : Continuous (fun t : ℝ => (1 - t) * mass q y + t * w y) := by fun_prop
        simpa using hc.tendsto 0
      exact (hlin.log hqy).const_mul (w y)
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      -ent (W x) - ∑ y, w y * Real.log ((1 - t) * mass q y + t * w y) ≤ C := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact key t ht.1 ht.2
  exact le_of_tendsto hcont hev

-- Gibbs' inequality for two laws, the first charging only points that the second charges.
private theorem gibbs (a b : PMF S) (hab : ∀ y, a y ≠ 0 → b y ≠ 0) :
    ∑ y, mass a y * Real.log (mass b y) ≤ ∑ y, mass a y * Real.log (mass a y) := by
  have h := sum_le_sum fun y (_ : y ∈ univ) => mul_log_sub_le (mass_nonneg a y) (mass_nonneg b y)
    fun h => (mass_eq_zero_iff b y).not.2 (hab y ((mass_eq_zero_iff a y).not.1 h))
  simp only [mul_sub, sum_sub_distrib, sum_toReal_eq_one, sub_self] at h
  linarith

-- The divergence from a law that charges every point charged by the first one, in real form:
-- `kl_eq` in the notation of this module.
private theorem toReal_klDiv_eq [MeasurableSpace S] [MeasurableSingletonClass S] (r q : PMF S)
    (hac : ∀ y, r y ≠ 0 → q y ≠ 0) :
    (klDiv r.toMeasure q.toMeasure).toReal = -ent r - ∑ y, mass r y * Real.log (mass q y) := by
  rw [kl_eq fun y hqy => by_contra fun h => hac y h hqy, ent_eq_neg_cross, neg_neg]
  rfl

omit [Fintype S] in
-- A divergence is finite exactly when the first law charges only points that the second charges.
private theorem klDiv_ne_top_iff [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (r q : PMF S) : klDiv r.toMeasure q.toMeasure ≠ ⊤ ↔ ∀ y, r y ≠ 0 → q y ≠ 0 := by
  have := Fintype.ofFinite S
  rw [Ne, klDiv_toMeasure_eq_top_iff]
  constructor
  · intro h y hr hq
    exact h ⟨y, hq, hr⟩
  · rintro h ⟨y, hq, hr⟩
    exact h y hr hq

omit [Fintype X] [Fintype S] in
-- The mixture charges every point charged by a law of positive weight.
private theorem bind_ne_zero (W : X → PMF S) (p : PMF X) {x : X} (hx : p x ≠ 0) (y : S)
    (hy : W x y ≠ 0) : (p.bind W) y ≠ 0 :=
  (p.mem_support_bind_iff W y).2 ⟨x, hx, hy⟩

/-- **For finitely many laws on a finite set, weights attain the largest information exactly when no
law is further from the mixture, in relative entropy, than their information, and then the laws of
positive weight are exactly that far.** Let $X$ and $S$ be finite sets, $W_x$ a probability law on
$S$ for every $x \in X$ and $p$ a probability law on $X$, with the information
$I(p) = \sum_{(x, y) : p(x) W_x(y) > 0} p(x) W_x(y) \log \frac{W_x(y)}{q(y)}$ in nats, the mutual
information of an index $x$ drawn from $p$ and a point $y$ drawn from $W_x$, with
$q = \sum_x p(x) W_x$ the mixture; every denominator is positive. Let $C = \sup_u I(u)$, the
supremum over the probability laws $u$ on $X$, and let $D(r \Vert q)$ be the relative entropy in
nats, $+\infty$ when $r$ charges a point that $q$ does not. Then

1. $I(p) = \sum_{x : p(x) > 0} p(x) D(W_x \Vert q)$, each divergence in the sum being finite;
2. $I(p) = C$ if and only if $D(W_x \Vert q) \le I(p)$ for every $x$;
3. if $I(p) = C$, then $D(W_x \Vert q) = C$ for every $x$ with $p(x) > 0$.

Source: Item 1 is the case of finitely many laws on a finite set of the identity
`expectedRowKL_min_at_output`, whose Source is: Y. Polyanskiy and Y. Wu, [*Information Theory: From
Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Theorem 4.1, (4.2), and Corollary 4.2, (4.5), pp. 67–68, for
minimization at the induced output (not read; unverified). Items 2 and 3 are the conditions for an
input law that attains the capacity of a channel with finitely many inputs and outputs, in R. G.
Gallager, *Information Theory and Reliable Communication*, Wiley, 1968 (not read; unverified). They
also follow from `capacity_eq_row_radius`, that the largest information is the least, over output
laws, of the largest divergence of the laws from it, with exactly one minimizing law, together with
the identity $\sum_x p(x) D(W_x \Vert r) = I(p) + D(q \Vert r)$ for every law $r$ on $S$ (not
formalized in this form): the Source of that result is: Y. Polyanskiy and Y. Wu, [*Information
Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §5.4, Theorem 5.9, equations (5.7) and (5.10) (not read;
unverified). -/
theorem optimal_weights [MeasurableSpace S] [MeasurableSingletonClass S] (W : X → PMF S)
    (p : PMF X) :
    information W p = ∑ x, (p x).toReal * (klDiv (W x).toMeasure (p.bind W).toMeasure).toReal ∧
    (information W p = capacity W ↔
      ∀ x, klDiv (W x).toMeasure (p.bind W).toMeasure ≤ ENNReal.ofReal (information W p)) ∧
    (information W p = capacity W →
      ∀ x, p x ≠ 0 → (klDiv (W x).toMeasure (p.bind W).toMeasure).toReal = capacity W) := by
  classical
  set q := p.bind W with hq
  -- the information is the mean divergence of the laws from the mixture
  have hmean : information W p = ∑ x, mass p x * (klDiv (W x).toMeasure q.toMeasure).toReal := by
    have hterm : ∀ x, mass p x * (klDiv (W x).toMeasure q.toMeasure).toReal =
        mass p x * (-ent (W x) - ∑ y, mass (W x) y * Real.log (mass q y)) := fun x => by
      by_cases hx : p x = 0
      · simp [mass, pmfReal, hx]
      · rw [toReal_klDiv_eq (W x) q (bind_ne_zero W p hx)]
    have hc := avg_bind p W fun y => Real.log (mass q y)
    simp only [avg, expectation] at hc
    rw [sum_congr rfl fun x _ => hterm x, information_eq_ent]
    simp only [mul_sub, sum_sub_distrib, mul_neg, sum_neg_distrib, hc]
    simp only [ent, Real.negMulLog, neg_mul, sum_neg_distrib]
    ring
  have hforward : information W p = capacity W →
      ∀ x, (∀ y, W x y ≠ 0 → q y ≠ 0) ∧
        -ent (W x) - ∑ y, mass (W x) y * Real.log (mass q y) ≤ information W p := fun hp =>
    row_bound W p fun u => hp ▸ information_le_capacity W u
  refine ⟨hmean, ⟨fun hp x => ?_, fun hall => ?_⟩, fun hp x hx => ?_⟩
  · obtain ⟨hac, hle⟩ := hforward hp x
    rw [← ENNReal.ofReal_toReal ((klDiv_ne_top_iff _ _).2 hac)]
    exact ENNReal.ofReal_le_ofReal ((toReal_klDiv_eq (W x) q hac).trans_le hle)
  · -- every law within the information of the mixture: the weights attain the capacity
    have hI : 0 ≤ information W p := mutualInfo_nonneg _
    have hac : ∀ x y, W x y ≠ 0 → q y ≠ 0 := fun x =>
      (klDiv_ne_top_iff _ _).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hall x))
    have hK : ∀ x, -ent (W x) - ∑ y, mass (W x) y * Real.log (mass q y) ≤ information W p :=
      fun x => by
        rw [← toReal_klDiv_eq (W x) q (hac x)]
        exact ENNReal.toReal_le_of_le_ofReal hI (hall x)
    apply le_antisymm (information_le_capacity W p)
    have : Nonempty (PMF X) := ⟨p⟩
    refine ciSup_le fun u => ?_
    have hacu : ∀ y, (u.bind W) y ≠ 0 → q y ≠ 0 := fun y hy => by
      obtain ⟨x, -, hxy⟩ := (u.mem_support_bind_iff W y).1 hy
      exact hac x y hxy
    calc information W u = -∑ y, mass (u.bind W) y * Real.log (mass (u.bind W) y) -
          ∑ x, mass u x * ent (W x) := by
          rw [information_eq_ent]
          simp only [ent, Real.negMulLog, neg_mul, sum_neg_distrib]
      _ ≤ -∑ y, mass (u.bind W) y * Real.log (mass q y) - ∑ x, mass u x * ent (W x) := by
          linarith [gibbs (u.bind W) q hacu]
      _ = ∑ x, mass u x * (-ent (W x) - ∑ y, mass (W x) y * Real.log (mass q y)) := by
          have hc := avg_bind u W fun y => Real.log (mass q y)
          simp only [avg, expectation] at hc
          simp only [mul_sub, sum_sub_distrib, mul_neg, sum_neg_distrib, hc]
          ring
      _ ≤ ∑ x, mass u x * information W p :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hK x) (mass_nonneg u x)
      _ = information W p := by rw [← sum_mul, sum_toReal_eq_one, one_mul]
  · -- equality where the weights are positive
    have hrow := hforward hp
    have hkl : ∀ z, (klDiv (W z).toMeasure q.toMeasure).toReal =
        -ent (W z) - ∑ y, mass (W z) y * Real.log (mass q y) := fun z =>
      toReal_klDiv_eq (W z) q (hrow z).1
    have hterm : ∀ z, 0 ≤ mass p z *
        (information W p - (klDiv (W z).toMeasure q.toMeasure).toReal) := fun z =>
      mul_nonneg (mass_nonneg p z) (by rw [hkl]; linarith [(hrow z).2])
    have hzero : ∑ z, mass p z * (information W p -
        (klDiv (W z).toMeasure q.toMeasure).toReal) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal_eq_one, one_mul, ← hmean, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun z _ => hterm z).1 hzero x (mem_univ x)
    have hpx : mass p x ≠ 0 := (mass_eq_zero_iff p x).not.2 hx
    rw [← hp]
    have := (mul_eq_zero.1 this).resolve_left hpx
    linarith

end Laws

section Policies

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- **Law of the states visited by a stationary policy from a start law.** Let $M$ be a Markov
decision process with a finite set $S$ of states, a finite set $A$ of actions and transition
probabilities $P(s' \mid s, a)$, let $0 \le \gamma < 1$, let $\mu$ be a probability law on $S$ and
let $\pi$ be a stationary policy, with $\pi(a \mid s) \ge 0$ and $\sum_a \pi(a \mid s) = 1$. The law
$d^\pi$ on $S$ with $d^\pi(t) = (1 - \gamma) \sum_{n \ge 0} \gamma^n \Pr(S_n = t)$, where $S_0$ has
the law $\mu$, $A_n$ is drawn from $\pi(\cdot \mid S_n)$ and $S_{n+1}$ from
$P(\cdot \mid S_n, A_n)$: the normalized discounted occupancy of the states, as a law.

Source: introduced here, as a probability law, from the normalized discounted state occupancy
`chainOccupancy`. -/
noncomputable def visitLaw (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ : PMF S) (π : S → A → ℝ) (hπ : IsRowStochastic π) : PMF S :=
  PMF.ofFintype (fun t => ENNReal.ofReal (chainOccupancy (stateKernel M π)
    (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1 (fun s => (μ s).toReal) t)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => chainOccupancy_nonneg _ hγ0 hγ1
        (fun s => ENNReal.toReal_nonneg) t, sum_chainOccupancy _ hγ0 hγ1 (sum_toReal_eq_one μ),
        ENNReal.ofReal_one])

/-- **Law of the states visited by a deterministic stationary policy from a start law.** For a
Markov decision process with finite sets of states and actions, $0 \le \gamma < 1$, a probability
law $\mu$ on the states and a map $\sigma$ from states to actions, the law of the states visited
from $\mu$, with the weights $(1 - \gamma) \gamma^n$ on the times $n \ge 0$, by the stationary
policy that plays $\sigma(s)$ in state $s$ with probability one.

Source: introduced here, as a probability law, from the normalized discounted state occupancy
`chainOccupancy`. -/
noncomputable def detVisitLaw (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ : PMF S) (σ : S → A) : PMF S :=
  visitLaw M γ hM hγ0 hγ1 μ (detPolicy σ) (isRowStochastic_detPolicy σ)

variable {M : MDP S A ℝ} {γ : ℝ}

omit [DecidableEq A] in
-- The masses of the law of the visited states.
private theorem mass_visitLaw (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : PMF S)
    (π : S → A → ℝ) (hπ : IsRowStochastic π) (t : S) :
    mass (visitLaw M γ hM hγ0 hγ1 μ π hπ) t = chainOccupancy (stateKernel M π)
      (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1 (fun s => (μ s).toReal) t := by
  simp [mass, pmfReal, visitLaw, ENNReal.toReal_ofReal
    (chainOccupancy_nonneg _ hγ0 hγ1 (fun s => ENNReal.toReal_nonneg) t)]

omit [DecidableEq S] [DecidableEq A] in
-- A convex combination of finitely many points, with its weights.
private theorem exists_weights_of_mem_hull {ι E : Type*} [Fintype ι] [AddCommGroup E]
    [Module ℝ E] {v : ι → E} {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • v i = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
  refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [hw0 i h, le_rfl]
  · rw [← hw1, ← sum_filter]
    simp
  · rw [s.affineCombination_eq_linear_combination v w hw1]
    simp only [ite_smul, zero_smul]
    rw [← sum_filter]
    simp

-- The process with the transitions of `M` and the state reward `r`.
private def withReward (M : MDP S A ℝ) (r : S → ℝ) : MDP S A ℝ := ⟨fun s _ => r s, M.prob⟩

omit [DecidableEq S] [DecidableEq A] in
-- For a state reward, the value of a stationary policy is the value of its chain of states.
private theorem stochPolicyValue_withReward (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r : S → ℝ) (π : S → A → ℝ) (hπ : IsRowStochastic π) :
    stochPolicyValue (withReward M r) γ hM hγ0 hγ1 π hπ =
      chainValue (stateKernel M π) (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1 r := by
  unfold stochPolicyValue
  congr 1
  funext s
  simp only [policyReward, withReward, ← sum_mul, hπ.2 s, one_mul]

omit [DecidableEq S] in
-- For a state reward, the value of every stationary policy is at most that of a greedy
-- deterministic stationary policy.
private theorem chainValue_le_greedy [Nonempty A] (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (r : S → ℝ) (π : S → A → ℝ) (hπ : IsRowStochastic π) :
    chainValue (stateKernel M π) (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1 r ≤
      chainValue (stateKernel M (detPolicy (greedy (withReward M r) γ
        (optimalValue (withReward M r) γ hM hγ0 hγ1))))
        (isRowStochastic_stateKernel hM (isRowStochastic_detPolicy _)) γ hγ0 hγ1 r := by
  set Mr := withReward M r with hMr
  have hMs : Mr.Stochastic := hM
  set V := optimalValue Mr γ hMs hγ0 hγ1 with hV
  set σ := greedy Mr γ V with hσ
  have hstar : chainValue (stateKernel M (detPolicy σ))
      (isRowStochastic_stateKernel hM (isRowStochastic_detPolicy σ)) γ hγ0 hγ1 r = V := by
    calc chainValue (stateKernel M (detPolicy σ))
          (isRowStochastic_stateKernel hM (isRowStochastic_detPolicy σ)) γ hγ0 hγ1 r
        = stochPolicyValue Mr γ hMs hγ0 hγ1 (detPolicy σ) (isRowStochastic_detPolicy σ) :=
          (stochPolicyValue_withReward hM hγ0 hγ1 r _ _).symm
      _ = policyValue Mr γ hMs hγ0 hγ1 σ := stochPolicyValue_detPolicy hMs hγ0 hγ1 σ
      _ = V := policyValue_greedy hMs hγ0 hγ1
  rw [hstar]
  set P := stateKernel M π with hP
  have hPs : IsRowStochastic P := isRowStochastic_stateKernel hM hπ
  set U := chainValue P hPs γ hγ0 hγ1 r with hU
  -- the optimal value lies above its image under the policy
  have hsuper : ∀ s, r s + γ * ∑ s', P s s' * V s' ≤ V s := fun s => by
    have hb : bellman Mr γ V s = V s := congrFun (bellman_optimalValue (M := Mr) hMs hγ0 hγ1) s
    have hq := sum_mul_qValue Mr γ π V s
    have hpr : policyReward Mr π s = r s := by
      simp only [policyReward, hMr, withReward, ← sum_mul, hπ.2 s, one_mul]
    have hle : ∑ a, π s a * qValue Mr γ V s a ≤ bellman Mr γ V s := by
      calc ∑ a, π s a * qValue Mr γ V s a ≤ ∑ a, π s a * bellman Mr γ V s :=
            sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ a)) (hπ.1 s a)
        _ = bellman Mr γ V s := by rw [← sum_mul, hπ.2 s, one_mul]
    rw [hq, hpr] at hle
    have hk : stateKernel Mr π = P := rfl
    rw [hk] at hle
    exact hle.trans_eq hb
  -- the gap is the value of a nonnegative reward
  set g : S → ℝ := fun s => V s - (r s + γ * ∑ s', P s s' * V s') with hg
  have hgap : (fun s => V s - U s) = chainValue P hPs γ hγ0 hγ1 g := by
    refine eq_chainValue hPs hγ0 hγ1 fun s => ?_
    have hUs := chainValue_eq hPs hγ0 hγ1 r s
    rw [← hU] at hUs
    simp only [hg, mul_sub, sum_sub_distrib]
    rw [hUs]
    ring
  intro s
  have h := chainValue_nonneg hPs hγ0 hγ1 (f := g)
    (fun s => by simp only [hg]; linarith [hsuper s]) s
  rw [← hgap] at h
  linarith

-- Every stationary occupancy is a convex combination of deterministic stationary occupancies.
private theorem occupancy_mem_hull [Nonempty A] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s) (π : S → A → ℝ) (hπ : IsRowStochastic π) :
    chainOccupancy (stateKernel M π) (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1 μ ∈
      convexHull ℝ (Set.range fun σ : S → A => chainOccupancy (stateKernel M (detPolicy σ))
        (isRowStochastic_stateKernel hM (isRowStochastic_detPolicy σ)) γ hγ0 hγ1 μ) := by
  by_contra hnot
  set d : (S → A) → S → ℝ := fun σ => chainOccupancy (stateKernel M (detPolicy σ))
    (isRowStochastic_stateKernel hM (isRowStochastic_detPolicy σ)) γ hγ0 hγ1 μ with hd
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.finite_range d).isClosed_convexHull (𝕜 := ℝ)) hnot
  set r : S → ℝ := fun t => f (fun j => if t = j then 1 else 0) with hr
  have hf_eq : ∀ d : S → ℝ, f d = ∑ t, d t * r t := fun d => by
    conv_lhs => rw [pi_eq_sum_univ d]
    simp [map_sum, map_smul, hr, smul_eq_mul]
  -- the pairing of a reward with an occupancy is a mean of values
  have hpair : ∀ (ρ : S → A → ℝ) (hρ : IsRowStochastic ρ),
      ∑ t, chainOccupancy (stateKernel M ρ) (isRowStochastic_stateKernel hM hρ) γ hγ0 hγ1 μ t *
        r t = (1 - γ) * ∑ s, μ s * chainValue (stateKernel M ρ)
          (isRowStochastic_stateKernel hM hρ) γ hγ0 hγ1 r s := fun ρ hρ => by
    rw [sum_mul_chainValue (isRowStochastic_stateKernel hM hρ) hγ0 hγ1 μ r, ← mul_assoc,
      mul_inv_cancel₀ (by linarith), one_mul]
  set σ := greedy (withReward M r) γ (optimalValue (withReward M r) γ hM hγ0 hγ1) with hσ
  have h1 := hf _ (subset_convexHull ℝ _ ⟨σ, rfl⟩)
  have h2 : f (chainOccupancy (stateKernel M π) (isRowStochastic_stateKernel hM hπ) γ hγ0 hγ1 μ)
      ≤ f (chainOccupancy (stateKernel M (detPolicy σ))
        (isRowStochastic_stateKernel hM (isRowStochastic_detPolicy σ)) γ hγ0 hγ1 μ) := by
    rw [hf_eq, hf_eq, hpair π hπ, hpair (detPolicy σ) (isRowStochastic_detPolicy σ)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (chainValue_le_greedy hM hγ0 hγ1 r π hπ s) (hμ s)) (by linarith)
  linarith

omit [DecidableEq S] [DecidableEq A] in
-- Laws that are mixtures of other laws: weights on the first family can be replaced by weights on
-- the second with the same mixture and at least the same information.
private theorem exists_information_le_of_comb {Z X : Type*} [Fintype Z] [Fintype X]
    (V : Z → PMF S) (U : X → PMF S) (lam : Z → X → ℝ) (h0 : ∀ z x, 0 ≤ lam z x)
    (h1 : ∀ z, ∑ x, lam z x = 1) (hc : ∀ z y, mass (V z) y = ∑ x, lam z x * mass (U x) y)
    (u : PMF Z) : ∃ u' : PMF X, u'.bind U = u.bind V ∧ information V u ≤ information U u' := by
  set w : X → ℝ := fun x => ∑ z, mass u z * lam z x with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => sum_nonneg fun z _ => mul_nonneg (mass_nonneg u z) (h0 z x)
  have hw1 : ∑ x, w x = 1 := by
    simp only [hw]
    rw [sum_comm]
    simp only [← mul_sum, h1, mul_one, sum_toReal_eq_one]
  set u' := ofWeights w hw0 hw1 with hu'
  have hm : ∀ x, mass u' x = w x := mass_ofWeights w hw0 hw1
  have hbind : u'.bind U = u.bind V := ext_mass fun y => by
    simp only [PMF.toReal_bind_apply_of_fintype]
    simp only [hm, hw, hc, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
  refine ⟨u', hbind, ?_⟩
  rw [information_eq_ent, information_eq_ent, hbind]
  -- the entropy is concave
  have hconc : ∀ z, ∑ x, lam z x * ent (U x) ≤ ent (V z) := fun z => by
    simp only [ent, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [hc z y]
    have := Real.concaveOn_negMulLog.le_map_sum (t := univ) (w := lam z)
      (p := fun x => mass (U x) y) (fun x _ => h0 z x) (h1 z)
      (fun x _ => Set.mem_Ici.2 (mass_nonneg _ _))
    simpa [smul_eq_mul] using this
  have : ∑ x, mass u' x * ent (U x) ≤ ∑ z, mass u z * ent (V z) := by
    simp only [hm, hw, sum_mul]
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    calc ∑ x, mass u z * lam z x * ent (U x) = mass u z * ∑ x, lam z x * ent (U x) := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ ≤ mass u z * ent (V z) := mul_le_mul_of_nonneg_left (hconc z) (mass_nonneg u z)
  linarith

/-- **In a finite discounted Markov decision process with $0 \le \gamma < 1$, the information of any
weights on finitely many stationary policies, about the states visited from a start law, is at most
that of weights on at most $|S|$ deterministic stationary policies with the same mixture.** Let $M$
be a Markov decision process with a finite set $S$ of states, a finite set $A$ of actions and
transition probabilities $P(s' \mid s, a)$, let $0 \le \gamma < 1$ and let $\mu$ be a probability
law on $S$, the start law. For a stationary policy $\pi$, with $\pi(a \mid s) \ge 0$ and
$\sum_a \pi(a \mid s) = 1$, let $d^\pi(t) = (1 - \gamma) \sum_{n \ge 0} \gamma^n \Pr(S_n = t)$ be
the law of the states that it visits, where $S_0$ has the law $\mu$, $A_n$ is drawn from
$\pi(\cdot \mid S_n)$ and $S_{n+1}$ from $P(\cdot \mid S_n, A_n)$; for a map $\sigma : S \to A$,
$d^\sigma$ is this law for the deterministic stationary policy that plays $\sigma(s)$ in state $s$.
Let $\pi_k$, $k \in K$, be finitely many stationary policies and $p$ a probability law on $K$; for
weights on a family of laws, let the information be the mutual information in nats of the index and
a state drawn from the law of the index. Then there is a probability law $p'$ on the maps
$\sigma : S \to A$ with

1. $p'(\sigma) > 0$ for at most $|S|$ maps $\sigma$;
2. the same mixture, $\sum_\sigma p'(\sigma) d^\sigma = \sum_k p(k) d^{\pi_k}$;
3. an information of $p'$ for the laws $d^\sigma$ at least that of $p$ for the laws $d^{\pi_k}$.

Source: derived here. The information geometry of unsupervised reinforcement learning, where skills
are learned with such a mutual information, is the subject of B. Eysenbach, R. Salakhutdinov and S.
Levine, *The Information Geometry of Unsupervised Reinforcement Learning*, International Conference
on Learning Representations (ICLR), 2022 (not read; unverified). -/
theorem deterministic_skills (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : PMF S)
    {ι : Type*} [Fintype ι] (π : ι → S → A → ℝ) (hπ : ∀ k, IsRowStochastic (π k)) (p : PMF ι) :
    ∃ p' : PMF (S → A), #{σ | p' σ ≠ 0} ≤ Fintype.card S ∧
      p'.bind (detVisitLaw M γ hM hγ0 hγ1 μ) =
        p.bind (fun k => visitLaw M γ hM hγ0 hγ1 μ (π k) (hπ k)) ∧
      information (fun k => visitLaw M γ hM hγ0 hγ1 μ (π k) (hπ k)) p ≤
        information (detVisitLaw M γ hM hγ0 hγ1 μ) p' := by
  classical
  obtain ⟨s₀, -⟩ := μ.support_nonempty
  obtain ⟨k₀, -⟩ := p.support_nonempty
  have hA : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := (hπ k₀).2 s₀
    simp at this
  have hhull : ∀ k, ∃ lam : (S → A) → ℝ, (∀ σ, 0 ≤ lam σ) ∧ ∑ σ, lam σ = 1 ∧
      ∑ σ, lam σ • chainOccupancy (stateKernel M (detPolicy σ))
        (isRowStochastic_stateKernel hM (isRowStochastic_detPolicy σ)) γ hγ0 hγ1
          (fun s => (μ s).toReal) =
        chainOccupancy (stateKernel M (π k)) (isRowStochastic_stateKernel hM (hπ k)) γ hγ0 hγ1
          (fun s => (μ s).toReal) := fun k =>
    exists_weights_of_mem_hull (occupancy_mem_hull hM hγ0 hγ1 _
      (fun s => ENNReal.toReal_nonneg) (π k) (hπ k))
  choose lam hlam0 hlam1 hlamc using hhull
  obtain ⟨u', hmix', hinfo'⟩ := exists_information_le_of_comb
    (fun k => visitLaw M γ hM hγ0 hγ1 μ (π k) (hπ k)) (detVisitLaw M γ hM hγ0 hγ1 μ) lam hlam0
    hlam1 (fun k y => by
      rw [mass_visitLaw, ← hlamc k]
      simp only [detVisitLaw, mass_visitLaw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]) p
  obtain ⟨p', -, hcard, hmix, hinfo⟩ := (exists_few_laws (detVisitLaw M γ hM hγ0 hγ1 μ)).1 u'
  exact ⟨p', hcard, hmix.trans hmix', hinfo'.trans hinfo⟩

-- Weights moved by `some` to the family with one more law.
private theorem map_some_apply {Z : Type*} (p : PMF Z) (z : Z) : (p.map some) (some z) = p z := by
  rw [PMF.map_apply, tsum_eq_single z fun b hb => by simp [Ne.symm hb]]
  simp

-- The added law gets no weight.
private theorem map_some_none {Z : Type*} (p : PMF Z) : (p.map some) none = 0 := by
  simp [PMF.map_apply]

/-- **In a discounted Markov decision process with a finite state set $S$, finitely many actions, $0
\le \gamma < 1$ and a start law, the capacity $C$ of the laws of states visited by deterministic
stationary policies bounds the information of weights on any finitely many stationary policies, is
attained by weights on at most $|S|$ deterministic stationary policies when there is at least one
action, and at all weights on deterministic stationary policies that attain it no stationary policy
visits states further from the mixture than $C$ in relative entropy, those of positive weight are
exactly at $C$, and $C \le \log |S|$.** Let $M$ be a Markov decision process with a finite set $S$
of states, a finite set $A$ of actions and transition probabilities $P(s' \mid s, a)$, let $0 \le
\gamma < 1$ and let $\mu$ be a probability law on $S$, the start law. For a stationary policy $\pi$,
with $\pi(a \mid s) \ge 0$ and $\sum_a \pi(a \mid s) = 1$, let $d^\pi(t) = (1 - \gamma) \sum_{n \ge
0} \gamma^n \Pr(S_n = t)$ be the law of the states that it visits, where $S_0$ has the law $\mu$,
$A_n$ is drawn from $\pi(\cdot \mid S_n)$ and $S_{n+1}$ from $P(\cdot \mid S_n, A_n)$; for a map
$\sigma : S \to A$, $d^\sigma$ is this law for the deterministic stationary policy that plays
$\sigma(s)$ in state $s$. For weights $u$ on the maps $\sigma : S \to A$ let $I(u)$ be the mutual
information in nats of $\sigma$ drawn from $u$ and a state drawn from $d^\sigma$, and let $C =
\sup_u I(u)$; let $D(r \Vert q)$ be the relative entropy in nats, $+\infty$ when $r$ charges a point
that $q$ does not. Then

1. for every $m \ge 0$, all stationary policies $\pi_1, \dots, \pi_m$ and all weights on them, the
   mutual information of the index $k$ and a state drawn from $d^{\pi_k}$ is at most $C$;
2. if there is at least one action, some weights $p$ with $p(\sigma) > 0$ for at most $|S|$ maps
   $\sigma$ have $I(p) = C$;
3. for all weights $p$ with $I(p) = C$ and their mixture $q = \sum_\sigma p(\sigma) d^\sigma$:
   $D(d^\pi \Vert q) \le C$ for every stationary policy $\pi$, deterministic or not, and
   $D(d^\sigma \Vert q) = C$ for every $\sigma$ with $p(\sigma) > 0$;
4. $C \le \log |S|$.

Source: derived here. Item 3 for deterministic stationary policies also follows from
`capacity_eq_row_radius`, that the largest information is the least, over output laws, of the
largest divergence of the laws from it, with exactly one minimizing law, together with the identity
$\sum_\sigma p(\sigma) D(d^\sigma \Vert r) = I(p) + D(q \Vert r)$ for every law $r$ on $S$ (not
formalized in this form): the Source of that result is: Y. Polyanskiy and Y. Wu, [*Information
Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §5.4, Theorem 5.9, equations (5.7) and (5.10) (not read;
unverified). Item 4 also follows from the bound of the entropy by the logarithm of the number of
points, proved in the module `InformationMeasures`, which cites Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, Cambridge University Press, 2025, Theorem 1.4
(entropy bounds and equality cases) (not read; unverified). The information geometry of unsupervised
reinforcement learning, where skills are learned with such a mutual information, is the subject of
B. Eysenbach, R. Salakhutdinov and S. Levine, *The Information Geometry of Unsupervised
Reinforcement Learning*, International Conference on Learning Representations (ICLR), 2022 (not
read; unverified). -/
theorem best_skills [MeasurableSpace S] [MeasurableSingletonClass S] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : PMF S) :
    (∀ (m : ℕ) (π : Fin m → S → A → ℝ) (hπ : ∀ k, IsRowStochastic (π k)) (u : PMF (Fin m)),
      information (fun k => visitLaw M γ hM hγ0 hγ1 μ (π k) (hπ k)) u ≤
        capacity (detVisitLaw M γ hM hγ0 hγ1 μ)) ∧
    (Nonempty A → ∃ p : PMF (S → A), #{σ | p σ ≠ 0} ≤ Fintype.card S ∧
      information (detVisitLaw M γ hM hγ0 hγ1 μ) p = capacity (detVisitLaw M γ hM hγ0 hγ1 μ)) ∧
    (∀ p : PMF (S → A), information (detVisitLaw M γ hM hγ0 hγ1 μ) p =
        capacity (detVisitLaw M γ hM hγ0 hγ1 μ) →
      (∀ (π : S → A → ℝ) (hπ : IsRowStochastic π),
        klDiv (visitLaw M γ hM hγ0 hγ1 μ π hπ).toMeasure
            (p.bind (detVisitLaw M γ hM hγ0 hγ1 μ)).toMeasure ≤
          ENNReal.ofReal (capacity (detVisitLaw M γ hM hγ0 hγ1 μ))) ∧
      ∀ σ, p σ ≠ 0 → (klDiv (detVisitLaw M γ hM hγ0 hγ1 μ σ).toMeasure
          (p.bind (detVisitLaw M γ hM hγ0 hγ1 μ)).toMeasure).toReal =
            capacity (detVisitLaw M γ hM hγ0 hγ1 μ)) ∧
    capacity (detVisitLaw M γ hM hγ0 hγ1 μ) ≤ Real.log (Fintype.card S) := by
  classical
  set Wd := detVisitLaw M γ hM hγ0 hγ1 μ with hWd
  obtain ⟨s₀, -⟩ := μ.support_nonempty
  refine ⟨fun m π hπ u => ?_, fun hA => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨p', -, -, h⟩ := deterministic_skills hM hγ0 hγ1 μ π hπ u
    exact h.trans (information_le_capacity Wd p')
  · have : Nonempty (S → A) := ⟨fun _ => Classical.choice hA⟩
    exact (exists_few_laws Wd).2 this
  · obtain ⟨σ₀, -⟩ := p.support_nonempty
    have hA : Nonempty A := ⟨σ₀ s₀⟩
    have hopt : ∀ u, information Wd u ≤ information Wd p := fun u =>
      hp ▸ information_le_capacity Wd u
    refine ⟨fun π hπ => ?_, (optimal_weights Wd p).2.2 hp⟩
    -- the family with the law of `π` added
    set W' : Option (S → A) → PMF S := fun z => z.elim (visitLaw M γ hM hγ0 hγ1 μ π hπ) Wd
      with hW'
    have hbind : (p.map some).bind W' = p.bind Wd := by
      rw [PMF.bind_map]
      rfl
    have hinfo : information W' (p.map some) = information Wd p := by
      rw [information_eq_ent, information_eq_ent, hbind, Fintype.sum_option]
      simp only [mass, pmfReal, map_some_none, map_some_apply, ENNReal.toReal_zero, zero_mul,
        zero_add]
      rfl
    -- every law of the larger family is a mixture of deterministic stationary occupancies
    obtain ⟨lam, hlam0, hlam1, hlamc⟩ := exists_weights_of_mem_hull (occupancy_mem_hull hM hγ0
      hγ1 _ (fun s => ENNReal.toReal_nonneg) π hπ)
    set L : Option (S → A) → (S → A) → ℝ := fun z σ =>
      z.elim (lam σ) fun τ => if σ = τ then 1 else 0 with hL
    have hL0 : ∀ z σ, 0 ≤ L z σ := fun z σ => by
      cases z with
      | none => exact hlam0 σ
      | some τ => simp only [hL, Option.elim]; split_ifs <;> norm_num
    have hL1 : ∀ z, ∑ σ, L z σ = 1 := fun z => by
      cases z with
      | none => exact hlam1
      | some τ => simp [hL]
    have hLc : ∀ z y, mass (W' z) y = ∑ σ, L z σ * mass (Wd σ) y := fun z y => by
      cases z with
      | none =>
        simp only [hW', hL, Option.elim, hWd, detVisitLaw, mass_visitLaw]
        rw [← hlamc]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      | some τ => simp [hW', hL]
    have hcap : information W' (p.map some) = capacity W' := by
      apply le_antisymm (information_le_capacity W' _)
      have : Nonempty (PMF (Option (S → A))) := ⟨p.map some⟩
      refine ciSup_le fun u => ?_
      obtain ⟨u', -, hu'⟩ := exists_information_le_of_comb W' Wd L hL0 hL1 hLc u
      rw [hinfo]
      exact hu'.trans (hopt u')
    have h := (optimal_weights W' (p.map some)).2.1.1 hcap none
    rw [hbind, hinfo, hp] at h
    exact h
  · rcases isEmpty_or_nonempty (PMF (S → A)) with h | h
    · rw [capacity, Real.iSup_of_isEmpty]
      exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos_iff.2 ⟨s₀⟩)
    · exact ciSup_le fun u => info_bound Wd u

end Policies

section Star

/-- **Star process.** For $n \ge 1$ states and as many actions, both numbered $0, \dots, n - 1$, and
a state $z$, the centre: in $z$ the action $a$ leads to the state $a$ with probability one, so that
the action $z$ stays in $z$; every other state keeps itself with probability one, whatever the
action; every reward is $0$.

Source: introduced here. -/
def starProcess (n : ℕ) (z : Fin n) : MDP (Fin n) (Fin n) ℝ where
  reward _ _ := 0
  prob s a s' := if s = z then (if s' = a then 1 else 0) else (if s' = s then 1 else 0)

/-- **The star process has transition probabilities.** For $n$ states and as many actions, both
numbered $0, \dots, n - 1$, and a state $z$, the centre, the transitions of the star process, in
which from $z$ the action $a$ leads to the state $a$ with probability one and every other state
keeps itself with probability one, are nonnegative and sum to $1$ over the next state, for every
state and every action.

Source: derived here. -/
theorem starProcess_stochastic (n : ℕ) (z : Fin n) : (starProcess n z).Stochastic := by
  refine ⟨fun s a s' => by simp only [starProcess]; split_ifs <;> norm_num, fun s a => ?_⟩
  simp only [starProcess]
  split_ifs <;> simp

-- The law of the states visited by a deterministic stationary policy in the star process.
private theorem star_visit {n : ℕ} (z : Fin n) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : Fin n → Fin n) (t : Fin n) :
    mass (detVisitLaw (starProcess n z) γ (starProcess_stochastic n z) hγ0 hγ1 (PMF.pure z) σ) t =
      if σ z = z then (if z = t then 1 else 0)
      else (1 - γ) * (if z = t then 1 else 0) + γ * (if σ z = t then 1 else 0) := by
  classical
  have h1 : (1 - γ) ≠ 0 := by linarith
  have hP := isRowStochastic_stateKernel (starProcess_stochastic n z) (isRowStochastic_detPolicy σ)
  have hker : ∀ s s', stateKernel (starProcess n z) (detPolicy σ) s s' =
      (starProcess n z).prob s (σ s) s' := fun s s' => by
    simp [stateKernel, detPolicy]
  set V : Fin n → ℝ := fun s => if s = z then (if σ z = z then (if z = t then 1 else 0) / (1 - γ)
      else (if z = t then 1 else 0) + γ * ((if σ z = t then 1 else 0) / (1 - γ)))
    else (if s = t then 1 else 0) / (1 - γ) with hV
  have hVz : V (σ z) = if σ z = z then V z else (if σ z = t then 1 else 0) / (1 - γ) := by
    by_cases h : σ z = z
    · rw [h]; simp
    · simp only [hV, h, ↓reduceIte]
  have hVeq := eq_chainValue hP hγ0 hγ1 (f := indicatorReward t) (V := V) (fun s => by
    simp only [hker]
    simp only [starProcess]
    by_cases hs : s = z
    · subst hs
      simp only [↓reduceIte, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ]
      rw [hVz]
      simp only [hV, ↓reduceIte, indicatorReward]
      split_ifs <;> field_simp <;> ring
    · simp only [hs, ↓reduceIte, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ]
      simp only [hV, hs, ↓reduceIte, indicatorReward]
      field_simp
      ring)
  rw [detVisitLaw, mass_visitLaw, chainOccupancy]
  have hsum : ∑ s₀, ((PMF.pure z : PMF (Fin n)) s₀).toReal *
      chainValue (stateKernel (starProcess n z) (detPolicy σ)) hP γ hγ0 hγ1 (indicatorReward t) s₀
        = V z := by
    rw [← hVeq, sum_eq_single z (fun b _ hb => by simp [PMF.pure_apply, hb]) (by simp)]
    simp
  rw [hsum]
  simp only [hV, ↓reduceIte]
  split_ifs <;> field_simp

/-- **For every $n \ge 2$ and $1 - 1/n < \gamma < 1$, in the star process with $n$ states and $n$
actions started at its centre, all weights on the deterministic stationary policies that attain the
largest information about the visited states are positive on at least $n$ of them, and some are
positive on exactly $n$.** Let $n \ge 2$ and $1 - 1/n < \gamma < 1$. Take the states and actions
$0, \dots, n - 1$, where in state $0$ the action $a$ leads to state $a$ and every other state keeps
itself, and the start law the point mass at $0$. For a map $\sigma$ from states to actions let
$d^\sigma$ be the law of the states visited from $0$, with the weights $(1 - \gamma) \gamma^t$ on
the times $t \ge 0$, by the stationary policy that plays $\sigma(s)$ in state $s$: it is the point
mass at $0$ if $\sigma(0) = 0$ and $(1 - \gamma)$ at $0$ plus $\gamma$ at $\sigma(0)$ otherwise. For
weights $u$ on the maps let $I(u)$ be the mutual information in nats of $\sigma$ drawn from $u$ and
a state drawn from $d^\sigma$, and let $C = \sup_u I(u)$. Then $\gamma \ge 0$, and

1. every probability law $p$ on the maps with $I(p) = C$ has $p(\sigma) > 0$ for at least $n$ maps
   $\sigma$;
2. some probability law $p$ on the maps with $I(p) = C$ has $p(\sigma) > 0$ for exactly $n$ maps
   $\sigma$.

Source: derived here. -/
theorem exists_needing_card_skills {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : 1 - 1 / (n : ℝ) < γ)
    (hγ1 : γ < 1) :
    ∃ hγ0 : 0 ≤ γ,
      (∀ p : PMF (Fin n → Fin n),
        information (detVisitLaw (starProcess n ⟨0, by omega⟩) γ (starProcess_stochastic n _)
          hγ0 hγ1 (PMF.pure ⟨0, by omega⟩)) p = capacity (detVisitLaw (starProcess n ⟨0, by omega⟩)
            γ (starProcess_stochastic n _) hγ0 hγ1 (PMF.pure ⟨0, by omega⟩)) →
          n ≤ #{σ | p σ ≠ 0}) ∧
      ∃ p : PMF (Fin n → Fin n), #{σ | p σ ≠ 0} = n ∧
        information (detVisitLaw (starProcess n ⟨0, by omega⟩) γ (starProcess_stochastic n _)
          hγ0 hγ1 (PMF.pure ⟨0, by omega⟩)) p = capacity (detVisitLaw (starProcess n ⟨0, by omega⟩)
            γ (starProcess_stochastic n _) hγ0 hγ1 (PMF.pure ⟨0, by omega⟩)) := by
  classical
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hγpos : 0 < γ := by
    have : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
    linarith
  refine ⟨hγpos.le, ?_⟩
  set z : Fin n := ⟨0, by omega⟩ with hz
  set Wd := detVisitLaw (starProcess n z) γ (starProcess_stochastic n z) hγpos.le hγ1
    (PMF.pure z) with hWd
  have hmass : ∀ σ t, mass (Wd σ) t = if σ z = z then (if z = t then 1 else 0)
      else (1 - γ) * (if z = t then 1 else 0) + γ * (if σ z = t then 1 else 0) :=
    star_visit z hγpos.le hγ1
  have hlog : capacity Wd ≤ Real.log n := by
    have : Nonempty (PMF (Fin n → Fin n)) := ⟨PMF.pure fun _ => z⟩
    have h : capacity Wd ≤ Real.log (Fintype.card (Fin n)) :=
      ciSup_le fun u => info_bound Wd u
    simpa using h
  have hneed : ∀ p : PMF (Fin n → Fin n), information Wd p = capacity Wd →
      n ≤ #{σ | p σ ≠ 0} := by
    intro p hp
    have hrow := (optimal_weights Wd p).2.1.1 hp
    have hI0 : 0 ≤ information Wd p := mutualInfo_nonneg _
    set q := p.bind Wd with hqdef
    have hq : ∀ t, mass q t = ∑ σ, mass p σ * mass (Wd σ) t := PMF.toReal_bind_apply_of_fintype p Wd
    have hbranch : ∀ a : Fin n, ∃ σ, p σ ≠ 0 ∧ σ z = a := by
      intro a
      by_contra hno
      push Not at hno
      by_cases ha : a = z
      · -- no policy of positive weight stays: the mixture gives the start state `1 - γ`
        have hqz : mass q z = 1 - γ := by
          rw [hq]
          have hterm : ∀ σ, mass p σ * mass (Wd σ) z = mass p σ * (1 - γ) := fun σ => by
            by_cases hpσ : p σ = 0
            · simp [mass, pmfReal, hpσ]
            · have hσ : σ z ≠ z := ha ▸ hno σ hpσ
              rw [hmass σ z]
              simp [hσ]
          rw [sum_congr rfl fun σ _ => hterm σ, ← sum_mul, sum_toReal_eq_one, one_mul]
        have hd : ∀ t, mass (Wd fun _ => z) t = if z = t then 1 else 0 := fun t => by
          rw [hmass]
          simp
        have h1γ : 0 < 1 - γ := by linarith
        have hqne : ∀ y, (Wd fun _ => z) y ≠ 0 → q y ≠ 0 := fun y hy => by
          have hyz : y = z := by
            by_contra hyz
            apply hy
            rw [← mass_eq_zero_iff, hd]
            simp [Ne.symm hyz]
          subst hyz
          intro h0
          rw [← mass_eq_zero_iff, hqz] at h0
          exact h1γ.ne' h0
        have hval := toReal_klDiv_eq (Wd fun _ => z) q hqne
        have hent : ent (Wd fun _ => z) = 0 := by
          simp only [ent, hd]
          refine sum_eq_zero fun y _ => ?_
          split_ifs <;> simp
        have hsum : ∑ y, mass (Wd fun _ => z) y * Real.log (mass q y) = Real.log (1 - γ) := by
          simp only [hd, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
          rw [hqz]
        have hle : (klDiv (Wd fun _ => z).toMeasure q.toMeasure).toReal ≤ capacity Wd := by
          rw [← hp]
          exact ENNReal.toReal_le_of_le_ofReal hI0 (hrow fun _ => z)
        rw [hval, hent, hsum] at hle
        have hlog2 : Real.log (1 / (1 - γ)) ≤ Real.log n := by
          rw [Real.log_div one_ne_zero h1γ.ne', Real.log_one]
          linarith
        have h3 : 1 / (1 - γ) ≤ n := (Real.log_le_log_iff (by positivity) hnpos).1 hlog2
        have h4 : 1 ≤ (n : ℝ) * (1 - γ) := by
          rwa [div_le_iff₀ h1γ] at h3
        have h5 : (n : ℝ) * (1 / n) = 1 := by field_simp
        nlinarith [mul_lt_mul_of_pos_left hγ hnpos]
      · -- no policy of positive weight goes to `a`: the mixture gives `a` no weight
        have hqa : mass q a = 0 := by
          rw [hq]
          refine sum_eq_zero fun σ _ => ?_
          by_cases hpσ : p σ = 0
          · simp [mass, pmfReal, hpσ]
          · rw [hmass σ a]
            have h1 := hno σ hpσ
            simp [h1, Ne.symm ha]
        have hd : mass (Wd fun _ => a) a = γ := by
          rw [hmass]
          simp [ha, Ne.symm ha]
        have htop : klDiv (Wd fun _ => a).toMeasure q.toMeasure = ⊤ := by
          rw [klDiv_toMeasure_eq_top_iff]
          exact ⟨a, (mass_eq_zero_iff q a).1 hqa,
            (mass_eq_zero_iff _ a).not.1 (by rw [hd]; exact hγpos.ne')⟩
        have hkl := hrow fun _ => a
        rw [htop] at hkl
        exact ENNReal.ofReal_ne_top (top_le_iff.1 hkl)
    choose f hf1 hf2 using hbranch
    have hinj : Function.Injective f := fun a b h => by rw [← hf2 a, ← hf2 b, h]
    calc n = #(univ : Finset (Fin n)) := by simp
      _ ≤ #{σ | p σ ≠ 0} := card_le_card_of_injOn f (fun a _ => by simp [hf1 a]) hinj.injOn
  refine ⟨hneed, ?_⟩
  obtain ⟨p, hcard, hp⟩ := (exists_few_laws Wd).2 ⟨fun _ => z⟩
  exact ⟨p, le_antisymm (by simpa using hcard) (hneed p hp), hp⟩

end Star

end Cslib.Algorithms.Lean.MarkovDecision.DistinguishableSkills
