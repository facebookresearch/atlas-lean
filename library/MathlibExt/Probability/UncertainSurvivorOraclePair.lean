/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A two-probe design under an uncertain survivor law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for uniform mean estimation by oracle
queries. The interval of survivor laws and its exact minimax spatial design are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UncertainSurvivorOraclePair

/-- **Expected nearest-probe distance with a potentially biased lone survivor.**
For $-1\le c-d\le c+d\le 1$, draw a uniform query on $[-1,1]$ independently of the
survivor set. Both probes survive with probability $1-r$; otherwise exactly one
survives, the left with conditional probability $p$. The first bracket is the two
outer triangle areas and the interior tent area, normalized by interval length. The
other brackets are single-probe distances. Outside this domain `risk` denotes the
polynomial extension.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates a uniform oracle-average task. This
loss for uncertain single-probe survival in a Lipschitz extension model is defined here. -/
noncomputable def risk (r p c d : ℝ) :=
  (1-r)*(((1+c-d)^2+(1-c-d)^2)/4+d^2/2)+
    r*(p*(1+(c-d)^2)/2+(1-p)*(1+(c+d)^2)/2)

/-- **Clamp the fair prior to the survivor interval to obtain the unique minimax pair.**
Assume erasures occur with probability strictly between zero and one. For ordered
probes $-1\le c-d\le c+d\le 1$, minimize the worst expected distance over a closed
interval of conditional left-survivor rates.
The maximizing rate at the optimum can be chosen nearest $1/2$. The optimal center
is zero exactly when fairness is allowed; otherwise it is displaced in proportion
to the optimal half-spacing. The worst-risk equality characterizes both coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies uniform mean estimation. The
partial-survival ambiguity interval, displaced spatial optimum and exact equality
characterization are derived here. -/
theorem design (r l h : ℝ) (rate : r ∈ Set.Ioo (0 : ℝ) 1)
    (prior : 0 ≤ l ∧ l ≤ h ∧ h ≤ 1) :
    let p := max l (min h (1/2)); let k := r*(1-2*p); let B := 2-r-k^2
    let D := (1-r)/B; let C := -k*D; let R := fun c d ↦ max (risk r l c d) (risk r h c d)
    0<D ∧ -1≤C-D ∧ C+D≤1 ∧ (C=0 ↔ l≤1/2 ∧ 1/2≤h) ∧
      R C D=risk r p C D ∧ (∀ z∈Set.Icc l h,risk r z C D≤R C D) ∧
      ∀ c d,R C D≤R c d ∧ (R C D=R c d ↔ c=C ∧ d=D) := by
  intro p k B D C R; obtain ⟨pr,up⟩ := rate; obtain ⟨pl,lh,hh⟩ := prior
  have lp : l≤p := le_max_left ..; have ph : p≤h := max_le lh (min_le_left ..)
  have kl : -r≤k := by
    dsimp only [k]
    nlinarith only [mul_nonneg pr.le (sub_nonneg.mpr (ph.trans hh))]
  have ku : k≤r := by dsimp only [k]; nlinarith only [mul_nonneg pr.le (pl.trans lp)]
  have sqr : k^2≤r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ku) (by linarith : 0≤r+k)]
  have pos : 0<B := by
    dsimp only [B]
    nlinarith only [sqr,mul_pos (sub_pos.mpr up) (by linarith : 0<r+2)]
  have dpos : 0<D := div_pos (sub_pos.mpr up) pos
  have eq : D*B=1-r := div_mul_cancel₀ _ pos.ne'
  have box (z : ℝ) (zz : z≤r) : (1+z)*D≤1 := by
    apply le_of_mul_le_mul_right (a:=B) _ pos
    rw [mul_assoc,eq,one_mul]; dsimp only [B]
    nlinarith only [sqr,up.le,mul_nonneg (sub_nonneg.mpr zz) (sub_nonneg.mpr up.le)]
  have cut : p=1/2 ↔ l≤1/2 ∧ 1/2≤h := by
    constructor
    · intro e; rw [e] at lp ph; exact ⟨lp,ph⟩
    · rintro ⟨a,b⟩; dsimp only [p]; rw [min_eq_right b,max_eq_right a]
  have center : C=0 ↔ p=1/2 := by
    dsimp only [C]; rw [mul_eq_zero]; constructor
    · rintro (z|z)
      · have zero : k=0 := neg_eq_zero.mp z
        have t := (mul_eq_zero.mp (show r*(1-2*p)=0 from zero)).resolve_left pr.ne'; linarith
      · exact (dpos.ne' z).elim
    · intro z; left; dsimp only [k]; rw [z]; ring
  have dom c d : risk r p c d≤R c d := by
    dsimp only [R,risk]; by_cases sign : 0≤c*d
    · apply le_trans _ (le_max_left ..)
      nlinarith only [mul_nonneg (mul_nonneg pr.le (sub_nonneg.mpr lp)) sign]
    · apply le_trans _ (le_max_right ..)
      nlinarith only [mul_nonneg (mul_nonneg pr.le (sub_nonneg.mpr ph))
        (neg_nonneg.mpr (le_of_not_ge sign))]
  have worst z (lo : l≤z) (hi : z≤h) : risk r z C D≤risk r p C D := by
    have vari : (z-p)*k≤0 := by
      by_cases a : 1/2<l
      · have e : p=l := max_eq_left ((min_le_right ..).trans a.le); rw [e]; dsimp only [k]; rw [e]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo)
          (mul_nonpos_of_nonneg_of_nonpos pr.le (by linarith))
      · by_cases b : h<1/2
        · have e : p=h := by dsimp only [p]; rw [min_eq_left b.le,max_eq_right lh]
          rw [e]; dsimp only [k]; rw [e]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi)
            (mul_nonneg pr.le (by linarith))
        · have e := cut.mpr ⟨le_of_not_gt a,le_of_not_gt b⟩; dsimp only [k]; rw [e]; ring_nf; rfl
    have v := mul_nonpos_of_nonpos_of_nonneg vari (mul_nonneg pr.le (sq_nonneg D))
    dsimp only [risk,C]; nlinarith only [v]
  have same : R C D=risk r p C D :=
    le_antisymm (max_le (worst l le_rfl lh) (worst h lh le_rfl)) (dom C D)
  have diff c d : 2*(risk r p c d-risk r p C D)=(c+k*d)^2+B*(d-D)^2 := by
    dsimp only [risk,C]; have k0 : r*(1-2*p)=k := rfl; dsimp only [B] at eq ⊢
    linear_combination 2*(d-D)*eq-2*(c*d+k*D^2)*k0
  refine ⟨dpos,?_,?_,center.trans cut,same,fun z hz ↦ same ▸ worst z hz.1 hz.2,?_⟩
  · dsimp only [C]; linarith only [box k ku]
  · dsimp only [C]; linarith only [box (-k) (by linarith only [kl])]
  · intro c d
    have e := diff c d
    have s := sq_nonneg (c+k*d)
    have t := mul_nonneg pos.le (sq_nonneg (d-D))
    refine ⟨same.trans_le ((by linarith only [e,s,t] : risk r p C D≤risk r p c d).trans
      (dom c d)),?_,?_⟩
    · intro hit; rw [same] at hit; have g := dom c d
      have a : c+k*d=0 := by by_contra ne; nlinarith only [e,t,hit,g,sq_pos_of_ne_zero ne]
      have b : d=D := by
        by_contra ne
        nlinarith only [e,s,hit,g,mul_pos pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      exact ⟨by dsimp only [C]; rw [b] at a; linarith only [a],b⟩
    · rintro ⟨rfl,rfl⟩; rfl

end MathlibExt.Probability.UncertainSurvivorOraclePair
