/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Finset Set

/-- **The information of a Poisson hit bit at an unrecorded random exposure has a sharp range.**
At nominal rate one write $u=e^{-t}$ for the no-hit chance at exposure $t$. The exposure is
chosen independently and not reported. Its no-hit chance lies in $[l,h]\subset(0,1)$ with
known mean $l<r<h$. Write $F(u)=-u\log u$ and let $A$ be the linear interpolation of
$F(l),F(h)$ at $r$. Fisher information in the log rate ranges from $A^2/[r(1-r)]$ to
$F(r)^2/[r(1-r)]$. Every intermediate value is attained using only no-hit chances $l,r,h$.
Thus an observed hit rate alone does not determine sensitivity to a rate change.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177, gives conditional Poisson count probabilities.
Proved here: the exact hidden-exposure information interval at a fixed marginal hit rate.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unrecorded_exposure_information_interval (l r h : ℝ) (lp : 0 < l) (lr : l < r)
    (rh : r < h) (hu : h < 1) :
    let F := negMulLog; let T := fun x : ℝ => (x-l)/(h-l)
    let A := (1-T r)*F l+T r*F h; let B := F r; let d := r*(1-r)
    let I := Icc (A^2/d) (B^2/d)
    (∀ {ι : Type} [Fintype ι] (w u : ι → ℝ),(∀ i,0≤w i) → (∑ i,w i)=1 →
      (∀ i,u i∈Icc l h) → (∑ i,w i*u i)=r →
      let q := fun x : ℝ => ∑ i,w i*exp (exp x*log (u i))
      q 0=r ∧ (deriv q 0)^2/d=(∑ i,w i*F (u i))^2/d ∧ (deriv q 0)^2/d∈I) ∧
      ∀ z,z∈I ↔ ∃ a b c : ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ a+b+c=1 ∧ a*l+b*r+c*h=r ∧
        (a*F l+b*F r+c*F h)^2/d=z := by
  intro F T A B d I; have rp := lp.trans lr; have ru := rh.trans hu
  have lh := lr.trans rh; have dl := sub_pos.mpr lh; have dp : 0<d := mul_pos rp (sub_pos.mpr ru)
  have wt x (hx : x∈Icc l h) : T x∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) dl.le,
      (div_le_one dl).mpr (by linarith only [hx.2])⟩
  have mix x : (1-T x)*l+T x*h=x := by dsimp only [T]; field_simp; ring
  have chord x (hx : x∈Icc l h) : (1-T x)*F l+T x*F h≤F x := by
    have z := concaveOn_negMulLog.2 (show l∈Set.Ici (0:ℝ) from lp.le)
      (show h∈Set.Ici (0:ℝ) from (lp.trans lh).le)
      (sub_nonneg.mpr (wt _ hx).2) (wt _ hx).1 (by ring : 1-T x+T x=1)
    simpa only [smul_eq_mul,mix] using z
  have rn := wt r ⟨lr.le,rh.le⟩
  have pos x (xp : 0<x) (xu : x<1) : 0<F x := by
    dsimp only [F,negMulLog]; nlinarith only [mul_neg_of_pos_of_neg xp (log_neg xp xu)]
  have ap : 0≤A :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr rn.2) (pos _ lp (lh.trans hu)).le)
      (mul_nonneg rn.1 (pos _ (lp.trans lh) hu).le)
  have ab : A≤B := chord r ⟨lr.le,rh.le⟩
  have limits {ι : Type} [Fintype ι] (w u : ι → ℝ)
      (wn : ∀ i,0≤w i) (unit : ∑ i,w i=1) (mem : ∀ i,u i∈Icc l h)
      (mean : ∑ i,w i*u i=r) : (∑ i,w i*F (u i))∈Icc A B := by
    have affine : ∀ x,(1-T x)*F l+T x*F h=F l+(x-l)*((F h-F l)/(h-l)) := by
      intro x; dsimp only [T]; ring
    have low := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (chord _ (mem i)) (wn i))
    simp_rw [affine,mul_add,←mul_assoc,mul_sub] at low
    rw [sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib,←sum_mul,unit,mean] at low
    have top := concaveOn_negMulLog.le_map_sum (fun i _ => wn i) unit
      (fun i _ => (lp.le.trans (mem i).1 : u i∈Set.Ici (0:ℝ)))
    exact ⟨by dsimp only [A]; rw [affine]; linarith only [low],
      by simpa only [smul_eq_mul,mean] using top⟩
  refine ⟨?_,?_⟩
  · intro ι _ w u wn unit mem mean q; have up i := lp.trans_le (mem i).1
    have der i : HasDerivAt (fun x : ℝ => w i*exp (exp x*log (u i))) (-w i*F (u i)) 0 := by
      convert ((((hasDerivAt_exp (0:ℝ)).mul_const (log (u i))).exp).const_mul (w i)) using 1
      simp [F,negMulLog,exp_log (up i)]
    have val : q 0=r := by dsimp only [q]; simpa only [exp_zero,one_mul,exp_log (up _)] using mean
    have dq : deriv q 0= -(∑ i,w i*F (u i)) := by
      rw [show deriv q 0=∑ i,-w i*F (u i) from (HasDerivAt.fun_sum (fun i _ => der i)).deriv]
      simp_rw [neg_mul,sum_neg_distrib]
    have L := limits w u wn unit mem mean
    rw [dq,neg_sq]
    exact ⟨val,rfl,div_le_div_of_nonneg_right ((sq_le_sq₀ ap (ap.trans L.1)).mpr L.1) dp.le,
      div_le_div_of_nonneg_right ((sq_le_sq₀ (ap.trans L.1) (ap.trans ab)).mpr L.2) dp.le⟩
  · intro z; constructor
    · rintro ⟨lo,hi⟩; have aa := (div_le_iff₀ dp).mp lo; have bb := (le_div_iff₀ dp).mp hi
      let y := sqrt (z*d); have sq : y^2=z*d := sq_sqrt ((sq_nonneg A).trans aa)
      have yn : 0≤y := sqrt_nonneg _
      have ly := (sq_le_sq₀ ap yn).mp (sq ▸ aa)
      have uy := (sq_le_sq₀ yn (ap.trans ab)).mp (sq ▸ bb)
      let f := if B=A then (0:ℝ) else (y-A)/(B-A)
      have p : f∈Icc (0:ℝ) 1 ∧ (1-f)*A+f*B=y := by
        by_cases e : B=A
        · simp only [f,e,ite_true,sub_zero,one_mul,zero_mul,add_zero]
          exact ⟨by constructor <;> norm_num,by linarith only [e,ly,uy]⟩
        · have a := sub_pos.mpr (lt_of_le_of_ne ab (Ne.symm e)); simp only [f,e,ite_false]
          refine ⟨⟨div_nonneg (sub_nonneg.mpr ly) a.le,
             (div_le_one a).mpr (by linarith only [uy])⟩,?_⟩
          field_simp; ring
      refine ⟨(1-f)*(1-T r),f,(1-f)*T r,
        mul_nonneg (sub_nonneg.mpr p.1.2) (sub_nonneg.mpr rn.2),p.1.1,
        mul_nonneg (sub_nonneg.mpr p.1.2) rn.1,by ring,?_,?_⟩
      · linarith only [congrArg (fun v : ℝ => (1-f)*v) (mix r)]
      · have e : (1-f)*(1-T r)*F l+f*F r+(1-f)*T r*F h=y := by
          dsimp only [A,B] at p; linarith only [p.2]
        rw [e,sq]; field_simp
    · rintro ⟨a,b,c,an,bn,cn,mass,avg,rfl⟩
      have e := limits ![a,b,c] ![l,r,h] (by intro i; fin_cases i <;> simp [an,bn,cn])
        (by simpa [Fin.sum_univ_succ,add_assoc] using mass)
        (by intro i; fin_cases i <;> simp [lh.le,lr.le,rh.le])
        (by simpa [Fin.sum_univ_succ,add_assoc] using avg)
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_succ, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero,
        Matrix.cons_val_fin_one, sum_const, Finset.card_singleton, one_smul, ← add_assoc,
        Set.mem_Icc] at e
      exact ⟨div_le_div_of_nonneg_right ((sq_le_sq₀ ap (ap.trans e.1)).mpr e.1) dp.le,
        div_le_div_of_nonneg_right ((sq_le_sq₀ (ap.trans e.1) (ap.trans ab)).mpr e.2) dp.le⟩

end InformationTheory
