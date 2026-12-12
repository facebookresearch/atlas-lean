/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.InformationTheory.IndependentBitParityExtractor
import Mathlib.Tactic

/-!
# Calibrating a common-threshold donor selector

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret answers, p. 163. Vadhan permits answers from either secret. The
common-threshold selector and identification from marginal means and covariance signs are proved
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ThresholdDonorOrientationCalibration

open MathlibExt.InformationTheory.IndependentBitParityExtractor (coin)

/-- **Marginal positive answer at a threshold-oriented site.** With a common uniform
selector, the site reports the event that the selector is below its threshold if the
orientation is true, and its complement otherwise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret answers, p. 163. Vadhan allows either secret to answer a question.
This shared-threshold selector is defined here. -/
noncomputable abbrev mean (s : Bool) (p : ℝ) :=
  MathlibExt.InformationTheory.IndependentBitParityExtractor.coin p s

/-- **Covariance of two oriented threshold answers.** For uncomplemented sites the
joint positive probability is the smaller threshold. Complementing exactly one site
negates the covariance, while complementing both preserves it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret answers, p. 163. Vadhan poses questions with two possible donors.
The shared-selector covariance is derived here. -/
def cov (s t : Bool) (p q : ℝ) := (if s=t then 1 else -1)*(min p q-p*q)

/-- **One star of covariance signs calibrates the orientations.** Assume both sets of
thresholds are strictly interior on every named site. The individual means and only
the positivity of each covariance with a single fixed site determine all orientations
and thresholds up to simultaneously complementing all orientations and reflecting
all thresholds about one half. If two specified thresholds are strictly increasing
in both models, no global ambiguity remains. No full covariance magnitude is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret answers, p. 163. Vadhan permits answers chosen from two secrets.
The orientation inference for complementary donors and a common threshold selector is proved
here. -/
theorem identify {I : Type*} (s t : I → Bool) (p q : I → ℝ) (o : I)
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (hq : ∀ i, q i ∈ Set.Ioo 0 1) :
    let obs := (∀ i,mean (s i) (p i)=mean (t i) (q i)) ∧
      ∀ i,0<cov (s o) (s i) (p o) (p i) ↔ 0<cov (t o) (t i) (q o) (q i)
    (obs ↔ (s=t ∧ p=q) ∨ ((∀ i,t i = !s i) ∧ ∀ i,q i=1-p i)) ∧
      (obs → ∀ i j,p i<p j → q i<q j → s=t ∧ p=q) := by
  intro obs
  have sign (s t : Bool) (x y : ℝ) (hx : x∈Set.Ioo 0 1) (hy : y∈Set.Ioo 0 1) :
      0<cov s t x y ↔ s=t := by
    have base : 0<min x y-x*y := by
      rcases le_total x y with h|h
      · rw [min_eq_left h]; nlinarith only [mul_pos hx.1 (sub_pos.mpr hy.2)]
      · rw [min_eq_right h]; nlinarith only [mul_pos hy.1 (sub_pos.mpr hx.2)]
    by_cases e : s=t
    · rw [cov,ite_eq_left e,one_mul]; exact iff_of_true base e
    · rw [cov,ite_eq_right e,neg_one_mul]; exact iff_of_false (by linarith) e
  have eqv : obs ↔ (s=t ∧ p=q) ∨ ((∀ i,t i = !s i) ∧ ∀ i,q i=1-p i) := by
    constructor
    · rintro ⟨m,c⟩; have parity i := (sign _ _ _ _ (hp o) (hp i)).symm.trans
        ((c i).trans (sign _ _ _ _ (hq o) (hq i)))
      have bools : ∀ a b c d : Bool,(a=c ↔ b=d) →
          (a=b → c=d) ∧ (a≠b → d = !c) := by decide
      by_cases same : s o=t o
      · left; have st : s=t := funext (fun i ↦ ((bools _ _ _ _ (parity i)).1 same))
        subst t; refine ⟨rfl,?_⟩; funext i; have h := m i
        cases e : s i <;> simp only [mean,coin,e,Bool.false_eq_true,↓reduceIte] at h <;> linarith
      · right; have opp i := (bools _ _ _ _ (parity i)).2 same
        refine ⟨opp,?_⟩; intro i; have h := m i; rw [opp] at h
        cases e : s i <;> simp [e,mean,coin] at h <;> linarith
    · rintro (⟨rfl,rfl⟩|⟨opp,ref⟩)
      · exact ⟨fun _ ↦ rfl,fun _ ↦ Iff.rfl⟩
      · constructor
        · intro i; rw [opp,ref]; cases s i <;> simp [mean,coin]
        · intro i; rw [sign _ _ _ _ (hp o) (hp i),sign _ _ _ _ (hq o) (hq i),opp,opp]; simp
  refine ⟨eqv,?_⟩; intro h i j ij ab; rcases eqv.mp h with e|⟨_,ref⟩
  · exact e
  · rw [ref,ref] at ab; linarith

end MathlibExt.InformationTheory.ThresholdDonorOrientationCalibration
