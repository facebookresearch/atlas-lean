/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Stationary laws of mixtures at one control state

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random-walk transitions, pp. 35–37. Vadhan describes matrix evolution of finite
walks. The change of mixture weights between the control row and its stationary law is proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonRowPolicyStationaryMixtures
open Finset
variable {I S : Type*} [Fintype I] [Fintype S]

/-- **One-control-state policy.** Select a weighted sum of the available rows at state $a$; all
other states retain the common background row. For stochastic rows and probability weights this row
gives the transition probabilities from an independent redraw on each visit to the control state.
Negative entries admit no such sampling.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random-walk transitions, pp. 35–37. Vadhan describes transitions in finite graph
walks. The one-row policy family is specified here. -/
noncomputable def policy [DecidableEq I] (a : I) (w : S → ℝ) (P : S → I → I → ℝ)
    (base : I → I → ℝ) (i j : I) := if i=a then ∑ s,w s*P s i j else base i j

/-- **Stationary and local mixing weights are reciprocal reweightings.** Suppose finite tables agree
away from one state and each has a supplied normalized nonnegative stationary law with positive mass
there. Starting with local mixture weights, divide by the control-state masses and renormalize to
obtain stationary mixture weights. The mass of the resulting invariant law at the control state is
the harmonic mean of the individual control-state masses, weighted by the local mixture weights.
Starting instead with any convex combination of the invariant laws, weight the local choices by
their control-state masses to recover exactly that combination. No uniqueness of invariant laws is
asserted; stochastic rows are needed only for a probability interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite random-walk transitions, pp. 35–37. Vadhan studies finite walk transition
matrices. The change between the two sets of policy weights and the stationary-law identity are
proved here. -/
theorem mixture [DecidableEq I] (a : I) (P : S → I → I → ℝ) (B : I → I → ℝ) (p : S → I → ℝ)
    (agree : ∀ s i, i ≠ a → P s i = B i) (nn : ∀ s i, 0 ≤ p s i)
    (norm : ∀ s, (∑ i, p s i) = 1) (pos : ∀ s, 0 < p s a)
    (station : ∀ s j, (∑ i, p s i * P s i j) = p s j) :
    let mix := fun (x : S → ℝ) i ↦ ∑ s,x s*p s i
    let law := fun (x : S → ℝ) ↦ (∀ s,0≤x s) ∧ (∑ s,x s)=1
    let localize := fun (x : S → ℝ) s ↦ x s*p s a/mix x a
    let D := fun (y : S → ℝ) ↦ ∑ s,y s/p s a
    let globalize := fun (y : S → ℝ) s ↦ (y s/p s a)/D y
    (∀ x,law x → law (localize x) ∧ globalize (localize x)=x ∧
      (∀ j,(∑ i,mix x i*policy a (localize x) P B i j)=mix x j)) ∧
      ∀ y,law y → law (globalize y) ∧ localize (globalize y)=y ∧
        mix (globalize y) a=1/D y ∧ (∀ i,0≤mix (globalize y) i) ∧
        (∑ i,mix (globalize y) i)=1 ∧
        ∀ j,(∑ i,mix (globalize y) i*policy a y P B i j)=mix (globalize y) j := by
  classical
  intro mix law localize D globalize
  have positive (x : S → ℝ) (h : law x) : ∃ s,0<x s := by
    by_contra! no; have z := sum_nonpos (s := univ) (fun s _ ↦ no s); linarith [h.2]
  have forward (x : S → ℝ) (h : law x) : law (localize x) ∧ globalize (localize x)=x ∧
      ∀ j,(∑ i,mix x i*policy a (localize x) P B i j)=mix x j := by
    obtain ⟨s,hs⟩ := positive x h
    have m : 0<mix x a := sum_pos' (fun i _ ↦ mul_nonneg (h.1 i) (pos i).le)
      ⟨s,mem_univ _,mul_pos hs (pos _)⟩
    have div i : localize x i/p i a=x i/mix x a := by dsimp [localize]; field_simp [(pos i).ne']
    have dz : D (localize x)=1/mix x a := by dsimp only [D]; simp_rw [div,← sum_div,h.2]
    refine ⟨⟨fun i ↦ div_nonneg (mul_nonneg (h.1 i) (pos i).le) m.le,?_⟩,?_,?_⟩
    · dsimp only [localize]; rw [← sum_div]; exact div_self m.ne'
    · funext i; dsimp only [globalize]; rw [div,dz]; field_simp
    · intro j; have row i : mix x i*policy a (localize x) P B i j=∑ s,x s*(p s i*P s i j) := by
        by_cases e : i=a
        · subst i; simp only [policy,ite_true,mul_sum]; apply sum_congr rfl; intro k _
          dsimp only [localize]; field_simp [m.ne']
        · simp only [policy,ite_eq_right e,mix,sum_mul]; apply sum_congr rfl; intro k _
          rw [agree k i e]; ring
      simp_rw [row]; rw [sum_comm]; simp_rw [← mul_sum,station]; rfl
  refine ⟨forward,?_⟩; intro y hy; obtain ⟨s,hs⟩ := positive y hy
  have dz : 0<D y := sum_pos' (fun i _ ↦ div_nonneg (hy.1 i) (pos i).le)
    ⟨s,mem_univ _,div_pos hs (pos _)⟩
  have hg : law (globalize y) := by
    refine ⟨fun i ↦ div_nonneg (div_nonneg (hy.1 i) (pos i).le) dz.le,?_⟩
    dsimp only [globalize]; rw [← sum_div]; exact div_self dz.ne'
  have term i : globalize y i*p i a=y i/D y := by dsimp only [globalize]; field_simp [(pos i).ne']
  have hm : mix (globalize y) a=1/D y := by dsimp only [mix]; simp_rw [term,← sum_div,hy.2]
  have inv : localize (globalize y)=y := by
    funext i; dsimp only [localize]; rw [term,hm]; field_simp
  refine ⟨hg,inv,hm,fun i ↦ sum_nonneg (fun s _ ↦ mul_nonneg (hg.1 s) (nn s i)),?_,?_⟩
  · dsimp only [mix]; rw [sum_comm]; simp_rw [← mul_sum,norm,mul_one]; exact hg.2
  · simpa only [inv] using (forward _ hg).2.2

end MathlibExt.Probability.CommonRowPolicyStationaryMixtures
