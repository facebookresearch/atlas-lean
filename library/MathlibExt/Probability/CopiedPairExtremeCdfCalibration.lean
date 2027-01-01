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
# Extreme distributions identify the source and, at an interior cut, the copy rate

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite independent oracle samples, p. 24; §3.5.4, sample dependence, pp. 68–69. Vadhan
discusses independent oracle draws and randomness reuse in sampling. The copy-or-redraw protocol
and its inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CopiedPairExtremeCdfCalibration
open Finset

/-- **Cumulative probability of the larger observation.** Given a cut of source
mass $u$, copy the first observation with probability $c$, independently of its value;
otherwise draw the second observation afresh. The maximum is below the cut exactly
when both observations fall below it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite independent oracle samples, p. 24; §3.5.4, sample dependence, pp. 68–69. Vadhan
uses independent finite oracle samples. This paired panel sometimes reuses the first observation
unchanged. -/
noncomputable def upper (c u : ℝ) := c*u+(1-c)*u^2

/-- **Calibrating a copy-or-redraw panel from separate extreme reports.** On the
ordered levels zero to $n$, two proposed cumulative tables for the minimum and maximum
force the source CDF to be their midpoint. At every nontrivial cut the excess of the
minimum CDF over that midpoint determines the redraw rate. One interior cut therefore
fixes the unique candidate copy rate; all other cuts test it. If there is no such cut
and the midpoint is a valid CDF, so that it takes only the values zero and one, then a fit exists
exactly when the two extreme tables are identical, and every copy rate in $[0,1]$ then fits.
The source must have a nondecreasing unit-interval CDF ending at one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite independent oracle samples, p. 24; §3.5.4, sample dependence, pp. 68–69. Vadhan
samples oracle scores and analyzes dependence in repeated trials. The copy mechanism and the
inversion and feasibility tests for the two extrema are proved here. -/
theorem calibrate (n : ℕ) (L H : Fin (n + 1) → ℝ) :
    let F := fun i ↦ (L i+H i)/2
    let ok := fun G : Fin (n+1) → ℝ ↦ Monotone G ∧ (∀ i,G i ∈ Set.Icc (0:ℝ) 1) ∧ G (Fin.last n)=1
    let fit := fun c (G : Fin (n+1) → ℝ) ↦ c ∈ Set.Icc (0:ℝ) 1 ∧ ok G ∧
      ∀ i,H i=upper c (G i) ∧ L i=1-upper c (1-G i)
    let coeff := fun i ↦ 1-(L i-F i)/(F i*(1-F i))
    (∀ c G,fit c G ↔ G=F ∧ ok F ∧ c ∈ Set.Icc (0:ℝ) 1 ∧
        ∀ i,L i-F i=(1-c)*(F i*(1-F i))) ∧
      (∀ i,0<F i → F i<1 → ((∃ c G,fit c G) ↔ fit (coeff i) F) ∧
        ∀ c G,fit c G → c=coeff i ∧ G=F) ∧
      ((∀ i,F i=0 ∨ F i=1) → ∀ c G,fit c G ↔
        c ∈ Set.Icc (0:ℝ) 1 ∧ G=F ∧ ok F ∧ L=H) := by
  intro F ok fit coeff
  have char c G : fit c G ↔ G=F ∧ ok F ∧ c ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ i,L i-F i=(1-c)*(F i*(1-F i)) := by
    constructor
    · rintro ⟨cc,legal,eq⟩; have src : G=F := by
        funext i; dsimp only [F]; rw [(eq i).1,(eq i).2]; dsimp [upper]; ring
      refine ⟨src,src ▸ legal,cc,?_⟩; intro i; rw [← src,(eq i).2]; dsimp [upper]; ring
    · rintro ⟨rfl,valid,cc,gap⟩; refine ⟨cc,valid,?_⟩; intro i
      have sum : L i+H i=2*F i := by dsimp only [F]; ring
      dsimp [upper]; constructor <;> nlinarith only [sum,gap i]
  refine ⟨char,?_,?_⟩
  · intro i pi hi; have ne := (mul_pos pi (sub_pos.mpr hi)).ne'
    have determined c G (h : fit c G) : c=coeff i ∧ G=F := by
      obtain ⟨eq,_,_,delta⟩ := (char c G).mp h; refine ⟨?_,eq⟩
      dsimp [coeff]; rw [delta i,mul_div_cancel_right₀ _ ne]; ring
    exact ⟨⟨fun ⟨c,G,h⟩ ↦ by obtain ⟨ec,eg⟩ := determined c G h; rwa [← ec,← eg],
      fun h ↦ ⟨_,_,h⟩⟩,determined⟩
  · intro pure c G; rw [char]; constructor
    · rintro ⟨eq,valid,cc,h⟩; refine ⟨cc,eq,valid,?_⟩; funext i; have gap := h i
      have z : F i*(1-F i)=0 := by rcases pure i with e|e <;> simp [e]
      rw [z,mul_zero] at gap; dsimp only [F] at gap; linarith
    · rintro ⟨cc,eq,valid,lh⟩; refine ⟨eq,valid,cc,?_⟩; intro i
      have l : L i=F i := by dsimp only [F]; rw [lh]; ring
      rcases pure i with e|e <;> rw [l,e] <;> ring

end MathlibExt.Probability.CopiedPairExtremeCdfCalibration
