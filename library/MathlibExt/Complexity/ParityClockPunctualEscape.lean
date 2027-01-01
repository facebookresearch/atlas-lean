/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset
open scoped BigOperators

/-- **A pair of parity readings forces punctual clocks but permits an escaping late fraction.**
Fix a known real per-tick retention $0<r<1$: conditional on the clock age $k$, the two parity
multipliers are $r^k$ and $r^{2k}$. This holds, for example, for sign noise that is independent
across ticks and bits and independent of the clock; a marginal retention of $r$ alone does not
imply the square. Fix also a positive integer target age $j+1$. Normalize
the degree-one parity multiplier by its value at that target, and the degree-two multiplier by
the square of the same value. A random nonnegative integer clock has normalized readings one
and $1+e$, with $0<e<(1/r-1)(1-r)$. For every finite clock law, at least
$1-e/[(1/r-1)(1-r)]$ of the mass must fall at exactly the target. Yet for every positive
integer delay $L$ a clock on the preceding tick, target tick, and $L$ ticks late gives the same
readings with late mass greater than $er$. The bound on punctual mass is attained at $L=1$;
the mean clock duration is unbounded over the fits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, expresses noise stability through the degree
weights. The simultaneous punctuality and long-delay certificate is proved here. -/
theorem parity_clock_punctual_escape (r e : ℝ) (pr : r ∈ Ioo (0 : ℝ) 1) (j : ℕ)
    (pe : 0 < e) (small : e < (1 / r - 1) * (1 - r)) :
    let s := 1/r-1; let b := 1-r; let y := fun k : ℕ => r^k/r^(j+1)
    let fits := fun {m : ℕ} (k : Fin m → ℕ) (w : Fin m → ℝ) =>
      (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ (∑ i,w i*y (k i))=1 ∧ (∑ i,w i*(y (k i))^2)=1+e
    (∀ {m} (k : Fin m → ℕ) w,fits k w → 1-e/(s*b)≤∑ i,w i*(if k i=j+1 then 1 else 0)) ∧
      ∀ L : ℕ,0<L → ∃ w : Fin 3 → ℝ,(∀ i,0<w i) ∧ fits ![j,j+1,j+1+L] w ∧
        w 1=1-e/(s*(1-r^L)) ∧ e*r<w 2 := by
  intro s b y fits; have pb : 0<b := sub_pos.mpr pr.2
  have ps : 0<s := sub_pos.mpr ((one_lt_div pr.1).mpr pr.2)
  have pj := pow_pos pr.1 j; have pA := pow_pos pr.1 (j+1)
  have exactY : y (j+1)=1 := div_self pA.ne'
  have leftY : y j=1+s := by dsimp only [y,s]; rw [pow_succ]; field_simp [pj.ne',pr.1.ne']; ring
  have rightY L : y (j+1+L)=r^L := by dsimp only [y]; rw [pow_add,mul_div_cancel_left₀ _ pA.ne']
  constructor
  · intro m k w ok; obtain ⟨nw,unit,one,two⟩ := ok
    let a := fun i => if k i=j+1 then (1:ℝ) else 0
    have cost i : 0≤(y (k i)-1+b)*(y (k i)-1-s)+s*b*(a i) := by
      dsimp only [a]; split_ifs with hit
      · rw [hit,exactY]; nlinarith only
      · rw [mul_zero,add_zero]; rcases lt_or_gt_of_ne hit with early|late
        · have e := pow_le_pow_of_le_one pr.1.le pr.2.le (show k i≤j by omega)
          have ge : 1+s≤y (k i) := by rw [←leftY]; exact div_le_div_of_nonneg_right e pA.le
          exact mul_nonneg (by linarith only [ge,ps,pb]) (by linarith only [ge])
        · have e := pow_le_pow_of_le_one pr.1.le pr.2.le (show j+1+1≤k i by omega)
          have le : y (k i)≤r := by
            have t : y (k i)≤y (j+1+1) := div_le_div_of_nonneg_right e pA.le
            simpa only [rightY,pow_one] using t
          apply mul_nonneg_of_nonpos_of_nonpos
          · dsimp only [b]; linarith only [le]
          · linarith only [le,pr.2,ps]
    have h := sum_nonneg (s := (univ : Finset (Fin m))) fun i _ => mul_nonneg (nw i) (cost i)
    have id i : w i*((y (k i)-1+b)*(y (k i)-1-s)+s*b*a i)=
        w i*(y (k i))^2+(b-s-2)*(w i*y (k i))+w i*((b-1)*(-1-s))+s*b*(w i*a i) := by ring
    simp_rw [id] at h; simp only [sum_add_distrib,←mul_sum,←sum_mul,two,one,unit] at h
    change 1-e/(s*b)≤∑ i,w i*a i; apply (mul_le_mul_iff_left₀ (mul_pos ps pb)).mp
    rw [sub_mul,div_mul_cancel₀ _ (mul_pos ps pb).ne']; nlinarith only [h]
  · intro L pL; let v := 1-r^L
    have vr := pow_pos pr.1 L; have v1 : v<1 := sub_lt_self _ vr
    have bv : b≤v := by
      dsimp only [b,v]; apply sub_le_sub_left
      simpa only [pow_one] using pow_le_pow_of_le_one pr.1.le pr.2.le (show 1≤L by omega)
    have pv := pb.trans_le bv; have sV := add_pos ps pv; have d := mul_pos ps pv
    let u := e/(s*(s+v)); let w := e/(v*(s+v)); let c := 1-e/(s*v)
    have pU : 0<u := div_pos pe (mul_pos ps sV); have pW : 0<w := div_pos pe (mul_pos pv sV)
    have pC : 0<c := sub_pos.mpr ((div_lt_one d).mpr (small.trans_le
      (mul_le_mul_of_nonneg_left bv ps.le)))
    have total : u+c+w=1 := by dsimp only [u,c,w]; field_simp [ps.ne',pv.ne',sV.ne']; ring
    have matchMean : u*s=w*v := by dsimp only [u,w]; field_simp [ps.ne',pv.ne',sV.ne']
    have matchVar : u*s^2+w*v^2=e := by dsimp only [u,w]; field_simp [ps.ne',pv.ne',sV.ne']
    have late : e*r<w := by
      have scale : (s+1)*r=1 := by dsimp only [s]; field_simp [pr.1.ne']; ring
      have cheap : v*(s+v)<s+1 := (mul_lt_mul_of_pos_right v1 sV).trans (by linarith only [v1])
      apply (lt_div_iff₀ (mul_pos pv sV)).mpr
      nlinarith only [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right cheap pr.1) pe,
        congrArg (e*·) scale]
    refine ⟨![u,c,w],?_,?_,rfl,late⟩
    · intro i; fin_cases i <;> assumption
    · refine ⟨?_,?_,?_,?_⟩
      · intro i; fin_cases i <;> first | exact pU.le | exact pC.le | exact pW.le
      · simpa [Fin.sum_univ_succ,add_assoc] using total
      · simp [Fin.sum_univ_succ,leftY,exactY,rightY]; dsimp only [v] at matchMean
        linear_combination total+matchMean
      · simp [Fin.sum_univ_succ,leftY,exactY,rightY]; dsimp only [v] at matchMean matchVar
        linear_combination total+2*matchMean+matchVar

end MathlibExt.Probability
