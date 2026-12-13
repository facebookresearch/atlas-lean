/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Equal readouts from reciprocal singleton panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan repeats independent decisions and treats
majority outcomes. The statistic here keeps exactly one positive response, not a majority.
-/

@[expose] public section
namespace MathlibExt.Probability.ReciprocalSingletonPanelBifurcation

/-- **Exactly one positive in a three-draw panel.** The three draws are mutually independent:
two from the first donor with Bernoulli parameter $p$ and one from the second with parameter
$q$. The retained
outcome can be the lone first-donor success or a second-donor success with
two first-donor failures. Neither the dissenter's identity nor the cases
with two positives are reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan studies independent repetitions of a
randomized decision. We retain a singleton-positive panel, not its majority vote. -/
noncomputable def single (p q : ℝ) := 2*p*(1-p)*(1-q)+(1-p)^2*q

/-- **Four ninths separates equal-donor fits from a hidden asymmetric exchange.**
Both donor probabilities are strictly interior. At a common singleton reading
in the two reciprocal panels, equal donors never exceed four ninths. Unequal
donors necessarily give a value strictly between four ninths and one half;
their sum and product are fixed by that value. Conversely throughout this
open band the two explicit square-root branches give all interior fits,
interchanged by relabeling the donors. At the lower boundary $4/9$ the only fit is
the pair of one-third probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan uses repetition to amplify decisions.
Singleton selection instead produces a bifurcation even on the diagonal of the two reported
frequencies. -/
theorem diagonal (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let y := single p q
    (y=single q p → ((p=q ∧ y≤4/9) ∨ (4/9<y ∧ y<1/2 ∧ p+q=2-3*y ∧ p*q=1-2*y))) ∧
      ((y=4/9 ∧ single q p=4/9) ↔ p=1/3 ∧ q=1/3) ∧
      ∀ t∈Set.Ioo (4/9:ℝ) (1/2),let s := 2-3*t; let d := Real.sqrt (t*(9*t-4))
        let l := (s-d)/2; let h := (s+d)/2
        (0<l ∧ l<h ∧ h<1 ∧ single l h=t ∧ single h l=t) ∧
          ((y=t ∧ single q p=t) ↔ (p=l ∧ q=h) ∨ (p=h ∧ q=l)) := by
  intro y
  have eqn (x z : ℝ) : single x z-single z x=(x-z)*(1-2*(x+z)+3*x*z) := by unfold single; ring
  have plug (x z : ℝ) : 3*single x z+x+z-2=(3*x-2)*(1-2*(x+z)+3*x*z) := by unfold single; ring
  have gap (a : ℝ) : 4-9*single a a=(1-3*a)^2*(4-3*a) := by unfold single; ring
  have split (eq : y=single q p) : (p=q ∧ y≤4/9) ∨ (4/9<y ∧ y<1/2 ∧ p+q=2-3*y ∧ p*q=1-2*y) := by
    by_cases same : p=q
    · subst q; left; refine ⟨rfl,?_⟩; dsimp only [y]
      linarith only [gap p,mul_nonneg (sq_nonneg (1-3*p)) (by linarith only [hp.2] : 0≤4-3*p)]
    · have h := eqn p q; change single p q=single q p at eq; rw [eq,sub_self] at h
      have z := (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr same)
      have sum : p+q=2-3*y := by
        dsimp [y]
        have e := plug p q
        rw [z,mul_zero] at e
        linarith only [e]
      have pr : p*q=1-2*y := by linarith only [sum,z]
      have pos : 0<y := by
        dsimp [y,single]
        have l := sub_pos.mpr hp.2
        have r := sub_pos.mpr hq.2
        have t := hp.1
        have u := hq.1
        positivity
      have disc : (p-q)^2=y*(9*y-4) := by linear_combination (p+q+(2-3*y))*sum-4*pr
      have gt := pos_of_mul_pos_right (disc ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr same)) pos.le
      exact Or.inr ⟨by linarith only [gt],by linarith only [pr,mul_pos hp.1 hq.1],sum,pr⟩
  refine ⟨split,⟨?_,?_⟩,?_⟩
  · rintro ⟨e,f⟩; rcases split (e.trans f.symm) with ⟨rfl,_⟩|⟨bad,_⟩
    · have z := gap p; change single p p=4/9 at e; rw [e] at z
      have h : (1-3*p)^2*(4-3*p)=0 := by linarith only [z]
      have l := (mul_eq_zero.mp h).resolve_right (by linarith only [hp.2])
      have same : p=1/3 := by
        nlinarith only [l,sq_nonneg (1-3*p)]
      exact ⟨same,same⟩
    · linarith only [e,bad]
  · rintro ⟨rfl,rfl⟩; norm_num [y,single]
  · intro t ht s d l h; have pt : 0<t := by linarith only [ht.1]
    have v : 0<t*(9*t-4) := mul_pos pt (by linarith only [ht.1])
    have pd : 0<d := Real.sqrt_pos.mpr v; have dd : d^2=t*(9*t-4) := Real.sq_sqrt v.le
    have sum : l+h=2-3*t := by dsimp [l,h,s]; ring
    have pr : l*h=1-2*t := by dsimp [l,h,s]; linear_combination -dd/4
    have sep : l<h := by dsimp [l,h]; linarith only [pd]
    have pl : 0<l := by
      by_contra! neg
      have ph : 0<h := by linarith only [sum,ht.2,neg]
      nlinarith only [pr,ht.2,mul_nonpos_of_nonpos_of_nonneg neg ph.le]
    have fit (P Q : ℝ) (a : P+Q=2-3*t) (b : P*Q=1-2*t) : single P Q=t := by
      have z : 1-2*(P+Q)+3*P*Q=0 := by linarith only [a,b]
      have e := plug P Q; rw [z,mul_zero] at e; linarith only [a,e]
    have L := fit l h sum pr; have H := fit h l ((add_comm h l).trans sum) ((mul_comm h l).trans pr)
    refine ⟨⟨pl,sep,by linarith only [sum,ht.1,pl],L,H⟩,⟨?_,?_⟩⟩
    · rintro ⟨e,f⟩; rcases split (e.trans f.symm) with ⟨_,no⟩|⟨_,_,S,P⟩
      · linarith only [ht.1,e,no]
      · rw [e] at S P; have root : (p-l)*(p-h)=0 := by linear_combination p*(S-sum)-P+pr
        rcases mul_eq_zero.mp root with a|a
        · exact Or.inl ⟨sub_eq_zero.mp a,by linarith only [S,sum,a]⟩
        · exact Or.inr ⟨sub_eq_zero.mp a,by linarith only [S,sum,a]⟩
    · rintro (⟨a,b⟩|⟨a,b⟩) <;> dsimp only [y] <;> rw [a,b] <;> first | exact ⟨L,H⟩ | exact ⟨H,L⟩

end MathlibExt.Probability.ReciprocalSingletonPanelBifurcation
