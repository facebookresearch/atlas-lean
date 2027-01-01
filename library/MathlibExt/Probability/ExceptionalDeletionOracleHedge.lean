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
# Oracle effort under an unknown single deletion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. Here the target
reconditions on the surviving strata, whereas one sampling design must serve all deletions.
-/

@[expose] public section
namespace MathlibExt.Probability.ExceptionalDeletionOracleHedge

/-- **Worst second-moment bill of a symmetric proposal after a one-stratum deletion.**
Take $0<z<1$. The exceptional stratum gets proposal share $z$ and each of the $n$ ordinary
strata gets $(1-z)/n$. The bill is the second moment of the target-to-proposal weight:
the sum of squared conditional target shares divided by the corresponding proposal shares.
Removing the exceptional stratum gives a uniform target on
the ordinary ones. Removing any ordinary stratum gives conditional exceptional
mass $a$ and ordinary inverse-effort coefficient $b^2$. For $n>1$ ordinary
strata of equal target mass, $b=(1-a)\sqrt{n/(n-1)}$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an average by oracle probes. Here
sampling effort is fixed before learning which stratum has been deleted from the target average.
-/
noncomputable def risk (a b z : ℝ) := max (1/(1-z)) (a^2/z+b^2/(1-z))

private theorem square (a b z : ℝ) (p : z ≠ 0) (q : 1 - z ≠ 0) : (a ^ 2 / z + b ^ 2 / (1 - z) -
    (a + b) ^ 2) * z * (1 - z) = (a - (a + b) * z) ^ 2 := by
  field_simp [p,q]; ring

/-- **One deletion is slack precisely above the tangency threshold in load coordinates.**
Take more than one ordinary stratum, with identical positive reference mass,
and one positive exceptional stratum. Specify its conditional share $a$ after
removing an ordinary one, strictly between zero and one. Among proposals with $0<z<1$ and
ordinary shares $(1-z)/n$, there is a unique optimum.
If $b(a+b)\ge1$, its exceptional effort is $a/(a+b)$; otherwise it is
$a^2/(1-b^2+a^2)$. The exceptional-deletion bill is strictly below the
ordinary-deletion bill there exactly when the threshold inequality is strict.
At or below the threshold both deletions bind. No claim about asymmetric
proposals is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for a bounded oracle mean. Here the
minimax effort depends on which renormalized deletion target is most expensive. -/
theorem phase (n : ℕ) (size : 1 < n) (a : ℝ) (share : a ∈ Set.Ioo (0 : ℝ) 1) :
    let b := (1-a)*Real.sqrt ((n:ℝ)/(n-1)); let T := a/(a+b)
    let x := if 1≤b*(a+b) then T else a^2/(1-b^2+a^2)
    x∈Set.Ioo (0:ℝ) 1 ∧ (∀ z∈Set.Ioo (0:ℝ) 1,z≠x → risk a b x<risk a b z) ∧
      (1/(1-x)<a^2/x+b^2/(1-x) ↔ 1<b*(a+b)) ∧
      (b*(a+b)≤1 → 1/(1-x)=a^2/x+b^2/(1-x)) := by
  intro b T x; have pa := share.1; have num : (1:ℝ)<n := by exact_mod_cast size
  have pb : 0<b := mul_pos (sub_pos.mpr share.2) (Real.sqrt_pos.mpr (div_pos (by linarith) (by
      linarith)))
  have ps := add_pos pa pb; have pt : 0<T := div_pos pa ps
  have t1 : T<1 := (div_lt_one ps).mpr (by linarith only [pb])
  have ta : T*(a+b)=a := div_mul_cancel₀ _ ps.ne'
  have leftBill : 1/(1-T)=(a+b)/b := by dsimp [T]; field_simp [ps.ne',pb.ne']; ring
  have rightBill : a^2/T+b^2/(1-T)=(a+b)^2 := by
    have eq := square a b T pt.ne' (sub_ne_zero.mpr t1.ne'); rw [mul_comm T] at ta
    rw [ta,sub_self,zero_pow (by decide)] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_pos.mpr
        t1).ne')).resolve_right pt.ne')
  by_cases heavy : 1≤b*(a+b)
  · have ex : x=T := ite_eq_left heavy; rw [ex,leftBill,rightBill]
    have cmp : (a+b)/b≤(a+b)^2 := by
      apply (div_le_iff₀ pb).mpr
      nlinarith only [mul_nonneg ps.le (sub_nonneg.mpr heavy)]
    refine ⟨⟨pt,t1⟩,?_,?_,?_⟩
    · intro z hz ne; have eq := square a b z hz.1.ne' (sub_pos.mpr hz.2).ne'
      have nz : a-(a+b)*z≠0 := by
        intro v
        apply ne
        apply mul_right_cancel₀ ps.ne'
        linarith only [v,ta,mul_comm z (a+b)]
      have h : 0<(a^2/z+b^2/(1-z)-(a+b)^2)*z*(1-z) := eq ▸ sq_pos_of_ne_zero nz
      have better := pos_of_mul_pos_left (pos_of_mul_pos_left h (sub_pos.mpr hz.2).le) hz.1.le
      rw [risk,leftBill,rightBill,max_eq_right cmp]
      exact (sub_pos.mp better).trans_le (le_max_right _ _)
    · rw [div_lt_iff₀ pb]; constructor
      · intro h
        by_contra! no
        nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos ps.le (sub_nonpos.mpr no)]
      · intro h; nlinarith only [mul_pos ps (sub_pos.mpr h)]
    · intro small
      apply (div_eq_iff pb.ne').mpr
      have eq := le_antisymm heavy small
      linear_combination (a+b)*eq
  · let d := 1-b^2+a^2; have pos : 0<1-b^2 := by nlinarith only [lt_of_not_ge heavy,mul_pos pa pb]
    have pd : 0<d := by dsimp [d]; linarith only [pos,sq_nonneg a]
    have ex : x=a^2/d := ite_eq_right heavy
    have px : 0<x := ex ▸ div_pos (sq_pos_of_pos pa) pd
    have xu : x<1 := by rw [ex]; apply (div_lt_one pd).mpr; dsimp [d]; linarith only [pos]
    have eq : x*d=a^2 := ex ▸ div_mul_cancel₀ _ pd.ne'
    have cross : 1/(1-x)=a^2/x+b^2/(1-x) := by
      field_simp [px.ne',(sub_pos.mpr xu).ne']
      dsimp [d] at eq
      linear_combination eq
    have tx : x<T := by
      rw [ex]
      apply (div_lt_div_iff₀ pd ps).mpr
      dsimp [d]
      nlinarith only [mul_pos pa (sub_pos.mpr (lt_of_not_ge heavy))]
    refine ⟨⟨px,xu⟩,?_,by rw [cross]; simp [not_lt.mpr (le_of_not_ge heavy)],fun _ ↦ cross⟩
    intro z hz ne; rcases lt_or_gt_of_ne ne with l|l
    · have slope : b*x<a*(1-x) := by nlinarith only [mul_lt_mul_of_pos_right tx ps,ta]
      have next : b*z<a*(1-z) := by nlinarith only [slope,mul_pos ps (sub_pos.mpr l)]
      have prod := mul_lt_mul_of_pos_right slope (mul_pos pa (sub_pos.mpr hz.2))
      have prod' := mul_lt_mul_of_pos_left next (mul_pos pb px)
      have h : a^2*(1-z)*(1-x)-b^2*z*x>0 := by nlinarith only [prod,prod']
      have improve : a^2/x+b^2/(1-x)<a^2/z+b^2/(1-z) := by
        have ident : ((a^2/z+b^2/(1-z))-(a^2/x+b^2/(1-x)))*(z*x*(1-z)*(1-x))=
            (x-z)*(a^2*(1-z)*(1-x)-b^2*z*x) := by
          field_simp [px.ne',hz.1.ne',(sub_pos.mpr hz.2).ne',(sub_pos.mpr xu).ne']; ring
        have good := mul_pos (sub_pos.mpr l) h; rw [←ident] at good
        apply sub_pos.mp
        exact pos_of_mul_pos_left good (mul_pos (mul_pos (mul_pos hz.1 px) (sub_pos.mpr hz.2))
            (sub_pos.mpr xu)).le
      rw [risk,cross,max_self]; exact improve.trans_le (le_max_right _ _)
    · have h : 1/(1-x)<1/(1-z) := by
        apply (div_lt_div_iff₀ (sub_pos.mpr xu) (sub_pos.mpr hz.2)).mpr
        linarith
      rw [risk,←cross,max_self]; exact h.trans_le (le_max_left _ _)

end MathlibExt.Probability.ExceptionalDeletionOracleHedge
