/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.DuplicationCounts
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Likelihood of compatible DMC histories

We condition on the specified anchor, not on a uniform random anchor choice. Each neighbor of
that anchor makes an independent mutation choice; an independent complementarity coin connects the
siblings. The algebraic identities hold for all real weights. The probability interpretation
requires both parameters in `[0,1]`.

Li, Choi, Wu and Zhang, arXiv:1203.2430v1, §2 and Appendix. For absolute mass the absent
complementarity edge contributes `1 - pc`. The ratio requires `p < 1` and a positive common
factor; the maximum-likelihood characterization also requires `0 ≤ p`.
-/

@[expose] public section
noncomputable section
namespace Domains.Biology.ComputationalBiology.DMC
variable {V : Type*}

open Classical in
/-- The factor for one outsider: not an anchor neighbor, kept on both sides, or one specified
side surviving the unbiased deletion choice. -/
def mutationWeight (p : ℝ) (left right : Prop) : ℝ :=
  if left ∧ right then p else if left ∨ right then (1 - p) / 2 else 1

open Classical in
/-- Conditional transition weight at the specified anchor. It is a product over the actual
observed edge outcomes, not a definition in terms of the three count statistics. -/
def Cherry.mass (G : SimpleGraph V) (p pc : ℝ) (c : Cherry V) : ℝ :=
  (if Cross G c.left c.right then pc else 1 - pc) *
    (c.others.map (fun t => mutationWeight p (Cross G c.left t) (Cross G c.right t))).prod

/-- The individual mutation trials and complementarity coin give the full one-step mass,
including the factor for an absent sibling edge. -/
theorem Cherry.mass_eq (G : SimpleGraph V) (p pc : ℝ) (c : Cherry V) :
    c.mass G p pc = pc ^ c.delta G * (1 - pc) ^ (1 - c.delta G) * p ^ c.alpha G *
      ((1 - p) / 2) ^ c.beta G := by
  classical
  obtain ⟨a, b, r⟩ := c
  have factors : (r.map (fun t => mutationWeight p (Cross G a t) (Cross G b t))).prod =
      p ^ (Cherry.mk a b r).alpha G * ((1 - p) / 2) ^ (Cherry.mk a b r).beta G := by
    induction r with
    | nil => simp [alpha, beta]
    | cons t r ih =>
      simp only [List.map_cons, List.prod_cons, ih, alpha, beta]
      by_cases h : Cross G a t <;> by_cases k : Cross G b t <;>
        simp [mutationWeight, h, k, pow_succ] <;> ring
  by_cases h : Cross G a b <;> simp [mass, delta, h, factors] <;> ring

namespace History
variable {obs : Observation V} {forest : List (FreeMagma V)}

/-- Sum of single-neighbor losses in this history. -/
def loss (G : SimpleGraph V) (h : History obs forest) : ℕ :=
  (h.run.steps.map (Cherry.beta G)).sum

/-- Product of the transition weights conditioned on the specified anchors. For `p, pc ∈ [0,1]`
this is the history likelihood; it excludes the probabilities of selecting the anchors. -/
def likelihood (G : SimpleGraph V) (p pc : ℝ) (h : History obs forest) : ℝ :=
  (h.run.steps.map (Cherry.mass G p pc)).prod

/-- The factors common to all histories of the observed forest, without dividing by any weight. -/
def common (G : SimpleGraph V) (p pc : ℝ) (h : History obs forest) : ℝ :=
  let d := (h.run.steps.map (Cherry.delta G)).sum
  pc ^ d * (1 - pc) ^ (h.run.steps.length - d) * p ^ (h.run.steps.map (Cherry.alpha G)).sum

/-- The common factor is genuinely independent of the chosen complete history. -/
theorem common_eq (G : SimpleGraph V) (p pc : ℝ) (h k : History obs forest) :
    h.common G p pc = k.common G p pc := by
  obtain ⟨d, a, n⟩ := h.invariants G k
  simp only [common, d, a, n]

/-- Full factorization, valid at zero weights with the empty-power convention. -/
theorem likelihood_eq (G : SimpleGraph V) (p pc : ℝ) (h : History obs forest) :
    h.likelihood G p pc = h.common G p pc * ((1 - p) / 2) ^ h.loss G := by
  unfold likelihood common loss
  generalize h.run.steps = cs
  have bound (l : List (Cherry V)) : (l.map (Cherry.delta G)).sum ≤ l.length := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      by_cases t : Cross G c.left c.right <;> simp [Cherry.delta, t] <;> omega
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    have dc : c.delta G ≤ 1 := by by_cases t : Cross G c.left c.right <;> simp [Cherry.delta, t]
    have sub : cs.length + 1 - (c.delta G + (cs.map (Cherry.delta G)).sum) =
        (1 - c.delta G) + (cs.length - (cs.map (Cherry.delta G)).sum) := by
      have := bound cs
      omega
    rw [c.mass_eq, ih, sub]
    simp only [pow_add]
    ring

/-- The division-free likelihood comparison includes every endpoint of the parameter square. -/
theorem cross_likelihood (G : SimpleGraph V) (p pc : ℝ) (h k : History obs forest) :
    h.likelihood G p pc * ((1 - p) / 2) ^ k.loss G =
      k.likelihood G p pc * ((1 - p) / 2) ^ h.loss G := by
  rw [h.likelihood_eq, k.likelihood_eq, h.common_eq G p pc k]
  ring

/-- For `p < 1` and positive common factor, the ratio of anchor-conditioned weights uses an
*integer* difference of losses. No nonnegativity hypothesis on `p` is needed for this identity. -/
theorem likelihood_ratio (G : SimpleGraph V) (p pc : ℝ) (h k : History obs forest)
    (hp : p < 1) (hc : 0 < h.common G p pc) :
    h.likelihood G p pc / k.likelihood G p pc =
      ((1 - p) / 2) ^ ((h.loss G : ℤ) - k.loss G) := by
  have hq : 0 < (1 - p) / 2 := by linarith
  rw [zpow_sub₀ hq.ne', zpow_natCast, zpow_natCast, h.likelihood_eq, k.likelihood_eq,
    ← h.common_eq G p pc k, mul_div_mul_left _ _ hc.ne']

/-- For `0 ≤ p < 1` and a positive common factor, likelihood order is reverse loss order. -/
theorem likelihood_le_iff (G : SimpleGraph V) (p pc : ℝ) (h k : History obs forest)
    (hp : 0 ≤ p) (hp' : p < 1) (hc : 0 < h.common G p pc) :
    h.likelihood G p pc ≤ k.likelihood G p pc ↔ k.loss G ≤ h.loss G := by
  rw [h.likelihood_eq, k.likelihood_eq, ← h.common_eq G p pc k, mul_le_mul_iff_right₀ hc]
  exact pow_le_pow_iff_right_of_lt_one₀ (by linarith) (by linarith)

/-- For `0 ≤ p < 1` and a positive common factor, the anchor-conditioned likelihood maximizers
are exactly the minimum-loss compatible histories. No uniqueness of the optimizer is implied. -/
theorem maximizes_iff_minimizes (G : SimpleGraph V) (p pc : ℝ) (h : History obs forest)
    (hp : 0 ≤ p) (hp' : p < 1) (hc : 0 < h.common G p pc) :
    (∀ k : History obs forest, k.likelihood G p pc ≤ h.likelihood G p pc) ↔
      ∀ k : History obs forest, h.loss G ≤ k.loss G := by
  apply forall_congr'
  intro k
  exact k.likelihood_le_iff G p pc h hp hp' (by rwa [k.common_eq G p pc h])

/-- When the common factor is zero, all compatible histories tie at zero. -/
theorem all_zero (G : SimpleGraph V) (p pc : ℝ) (h k : History obs forest)
    (hc : h.common G p pc = 0) : k.likelihood G p pc = 0 := by
  rw [k.likelihood_eq, k.common_eq G p pc h, hc, zero_mul]

/-- At `p = 1`, losses of zero retain the common factor; every positive loss gives mass zero. -/
theorem likelihood_one (G : SimpleGraph V) (pc : ℝ) (h : History obs forest) :
    h.likelihood G 1 pc = if h.loss G = 0 then h.common G 1 pc else 0 := by
  rw [h.likelihood_eq]
  by_cases h0 : h.loss G = 0 <;> simp [h0]

/-- A history with no contractions has mass one even at the corners of the parameter square. -/
theorem likelihood_empty (G : SimpleGraph V) (p pc : ℝ) (h : History obs forest)
    (h0 : h.run.steps = []) : h.likelihood G p pc = 1 := by simp [likelihood, h0]

end History

/-- For `p ≥ 0` and `0 ≤ pc ≤ 1`, the common factor is positive exactly when its three factors
permit the recorded sibling-edge presences, absences and shared neighbors. At `p = 1`, a positive
loss can still make the likelihood zero even when the common factor is positive. -/
theorem History.common_pos_iff (G : SimpleGraph V) {p pc : ℝ} (hp : 0 ≤ p)
    (hc : 0 ≤ pc) (hc' : pc ≤ 1) {obs : Observation V} {forest : List (FreeMagma V)}
    (h : History obs forest) :
    0 < h.common G p pc ↔
      (pc = 0 → (h.run.steps.map (Cherry.delta G)).sum = 0) ∧
      (pc = 1 → h.run.steps.length - (h.run.steps.map (Cherry.delta G)).sum = 0) ∧
      (p = 0 → (h.run.steps.map (Cherry.alpha G)).sum = 0) := by
  have nonneg : 0 ≤ h.common G p pc := by unfold common; positivity
  rw [show (0 < h.common G p pc) ↔ h.common G p pc ≠ 0 from ⟨ne_of_gt, nonneg.lt_of_ne'⟩]
  simp only [History.common, ne_eq, mul_eq_zero, pow_eq_zero_iff', sub_eq_zero]
  grind

/-- For two complete histories of the same observed graph and forest, the seed isomorphism,
count invariants and cross-product identity hold for all real weights `p, pc`. If `0 ≤ p < 1`
and the common factor is positive, the ratio has a signed loss exponent, and maximizing
anchor-conditioned likelihood is equivalent to minimizing loss. -/
theorem compatible_histories (G : SimpleGraph V) {obs : Observation V} {forest : List (FreeMagma V)}
    (h k : History obs forest) {p pc : ℝ} :
    Nonempty (h.seed G ≃g k.seed G) ∧
    (h.run.steps.map (Cherry.delta G)).sum = (k.run.steps.map (Cherry.delta G)).sum ∧
    (h.run.steps.map (Cherry.alpha G)).sum = (k.run.steps.map (Cherry.alpha G)).sum ∧
    h.likelihood G p pc * ((1 - p) / 2) ^ k.loss G =
      k.likelihood G p pc * ((1 - p) / 2) ^ h.loss G ∧
    (0 ≤ p → p < 1 → 0 < h.common G p pc →
      h.likelihood G p pc / k.likelihood G p pc = ((1 - p) / 2) ^ ((h.loss G : ℤ) - k.loss G) ∧
      ((∀ j : History obs forest, j.likelihood G p pc ≤ h.likelihood G p pc) ↔
        ∀ j : History obs forest, h.loss G ≤ j.loss G)) := by
  obtain ⟨d, a, _⟩ := h.invariants G k
  exact ⟨⟨h.seedIso G k⟩, d, a, h.cross_likelihood G p pc k,
    fun hp hp' hc =>
      ⟨h.likelihood_ratio G p pc k hp' hc, h.maximizes_iff_minimizes G p pc hp hp' hc⟩⟩

end Domains.Biology.ComputationalBiology.DMC
