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
# Stationary laws of alternating walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, the paragraph defining the random-walk transition matrix, p. 36.
Vadhan describes finite walks by their
transition matrices. The two-phase return-law correspondence and its explicit normalization are
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.AlternatingPhaseStationaryLaws
open Finset
variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Transport one row law.** For a finite transition table from one alphabet to another,
the mass arriving at an individual output is its column summed against the input law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, the paragraph defining the random-walk transition matrix, p. 36.
Vadhan writes one step as row
multiplication. This notation permits a change of alphabet between phases. -/
noncomputable def send (P : A → B → ℝ) (u : A → ℝ) (j : B) := ∑ i,u i*P i j

/-- **Return kernel on the first alphabet.** Starting in the first phase, take one step
into the second and then another back. Between returns there is exactly one intermediate
visit. This kernel records only the first-phase state after the two steps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, the paragraph defining the random-walk transition matrix, p. 36.
Vadhan composes finite transition
matrices for successive steps. Here the two matrices may be rectangular. -/
noncomputable def back (P : A → B → ℝ) (Q : B → A → ℝ) (i j : A) := ∑ b,P i b*Q b j

private lemma compose (P : A → B → ℝ) (Q : B → A → ℝ) (u : A → ℝ) :
    send Q (send P u) = send (back P Q) u := by
  funext j; unfold send back; simp_rw [sum_mul,mul_sum]; rw [sum_comm]; simp_rw [mul_assoc]

omit [Fintype B] in
private lemma scale (P : A → B → ℝ) (d : ℝ) (u : A → ℝ) :
    send P (fun i ↦ d*u i) = fun j ↦ d*send P u j := by
  funext j; simp only [send,mul_sum,mul_assoc]

private lemma mass (P : A → B → ℝ) (row : ∀ i, ∑ j, P i j = 1) (u : A → ℝ) :
    (∑ j,send P u j) = ∑ i,u i := by unfold send; rw [sum_comm]; simp_rw [← mul_sum,row,mul_one]

/-- **Bijection by conditioning on a phase.** For nonnegative unit-row finite kernels in
both directions, stationary probability masses on the alternating chain are exactly the
following pairs: take a stationary probability law on the first-phase return kernel, put
half of it on the first phase and half of its forward image on the second. For a given
pair, the return law `μ` is unique (it is `2 • u`). Only the forward kernel needs nonnegative
unit rows for this algebraic equivalence; a probabilistic walk assumes both kernels have them.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, the paragraph defining the random-walk transition matrix, p. 36.
The book analyzes finite graph walks.
The normalized correspondence for a pair of alternating rectangular kernels is derived here. -/
theorem classify (P : A → B → ℝ) (Q : B → A → ℝ) (pp : ∀ i j, 0 ≤ P i j)
    (rp : ∀ i, ∑ j, P i j = 1) (u : A → ℝ) (v : B → ℝ) :
    ((∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ (∑ i,u i)+(∑ j,v j)=1 ∧
      send P u=v ∧ send Q v=u) ↔
      ∃! μ : A → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i)=1 ∧ send (back P Q) μ=μ ∧
        u=(fun i ↦ μ i/2) ∧ v=(fun j ↦ send P μ j/2) := by
  constructor
  · rintro ⟨hu,_,sum,f,g⟩
    have b := mass P rp u; rw [f] at b
    have one : (∑ i,u i)=1/2 := by linarith
    have stat : send (back P Q) u=u := by rw [← compose,f,g]
    refine ⟨fun i ↦ 2*u i,⟨fun i ↦ mul_nonneg (by norm_num) (hu i),?_,?_,?_,?_⟩,?_⟩
    · rw [← mul_sum,one]; norm_num
    · rw [scale,stat]
    · funext i; ring
    · rw [scale,f]; funext j; ring
    · intro m hm; funext i; have e := congrFun hm.2.2.2.1 i; linarith
  · rintro ⟨m,⟨hm,unit,stat,rfl,rfl⟩,_⟩
    have hP j : 0 ≤ send P m j := sum_nonneg fun i _ ↦ mul_nonneg (hm i) (pp i j)
    have f : send P (fun i ↦ m i/2) = fun j ↦ send P m j/2 := by
      simpa only [div_eq_inv_mul] using scale P (2:ℝ)⁻¹ m
    have g : send Q (fun j ↦ send P m j/2) = fun i ↦ m i/2 := by
      simpa only [div_eq_inv_mul,compose,stat] using scale Q (2:ℝ)⁻¹ (send P m)
    refine ⟨fun i ↦ div_nonneg (hm i) (by norm_num),
      fun j ↦ div_nonneg (hP j) (by norm_num),?_,f,g⟩
    rw [← sum_div,← sum_div,mass P rp,unit]; norm_num

end MathlibExt.Probability.AlternatingPhaseStationaryLaws
