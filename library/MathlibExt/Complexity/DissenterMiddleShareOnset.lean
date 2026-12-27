/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **A middle name can reach one third in any specified round of dissenter reporting.**
Draw three independent names from the current law. If just one differs, report that one;
if all coincide report their name, and if all differ report the first. The reported law
supplies the probabilities for the next round. Starting with three names in decreasing
order, one can keep the smallest initial mass fixed at one sixth and choose the middle
mass strictly between one sixth and one third so that it first reaches one third at
any prescribed positive round. It is strictly below one third at every earlier round
and strictly above at every later round. Throughout, the initial ordering stays strict,
and the largest-minus-smallest share is at most its initial value times $(2/3)^n$ after
$n$ rounds. Thus the crossing time is not explained by changing the limiting shares.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite draws. The timing of
the crossing and the geometric approach to equal shares are proved here. -/
theorem dissenter_middle_share_onset :
    let step := fun s : ℝ × ℝ × ℝ =>
      let a := s.1; let b := s.2.1; let c := s.2.2; let H := a^2+b^2+c^2
      let T := fun z => z*(1+2*H-2*z)
      (T a,T b,T c)
    let P := fun (x : ℝ) (n : ℕ) => step^[n] (5/6-x,x,1/6)
    ∀ k : ℕ,0<k → ∃ x∈Ioo (1/6:ℝ) (1/3),∀ n : ℕ,
      let s := P x n
      s.2.2<s.2.1 ∧ s.2.1<s.1 ∧ s.1-s.2.2≤(2/3:ℝ)^n*(2/3-x) ∧
        (s.2.1<1/3 ↔ n<k) ∧ (s.2.1=1/3 ↔ n=k) ∧ (1/3<s.2.1 ↔ k<n) := by
  intro step P
  let ok := fun s : ℝ × ℝ × ℝ => s.1+s.2.1+s.2.2=1 ∧ 1/6≤s.2.2 ∧ s.2.2≤s.2.1 ∧ s.2.1<s.1
  have calcStep (s : ℝ × ℝ × ℝ) (h : ok s) : ok (step s) ∧
      ((step s).2.2<(step s).2.1 ↔ s.2.2<s.2.1) ∧
      (1/3≤s.2.1 → 1/3<(step s).2.1) ∧ (step s).1-(step s).2.2≤(2/3)*(s.1-s.2.2) := by
    rcases s with ⟨a,b,c⟩; change a+b+c=1 ∧ 1/6≤c ∧ c≤b ∧ b<a at h
    obtain ⟨mass,lower,cb,ba⟩ := h; have ac := cb.trans_lt ba
    let H := a^2+b^2+c^2; let T := fun z => z*(1+2*H-2*z)
    have cp : 0<c := by linarith
    have bp := cp.trans_le cb; have ap := bp.trans ba
    have mn : c≤H := by
      dsimp only [H]; nlinarith only [show c*(a+b+c)=c by rw [mass,mul_one],
        mul_nonneg ap.le (sub_nonneg.mpr ac.le),mul_nonneg bp.le (sub_nonneg.mpr cb)]
    have mx : H≤a := by
      dsimp only [H]; nlinarith only [show a*(a+b+c)=a by rw [mass,mul_one],
        mul_nonneg cp.le (sub_nonneg.mpr ac.le),mul_nonneg bp.le (sub_nonneg.mpr ba.le)]
    have norm : T a+T b+T c=1 := by
      dsimp only [T]; have z : H*(a+b+c)=H := by rw [mass,mul_one]
      dsimp only [H] at z ⊢; linarith only [z,mass]
    let U := (a-b)^2+3*c^2; let V := (b-c)^2+3*a^2
    have gu : T a-T b=(a-b)*U := by
      dsimp only [T,H,U]; linear_combination ((a-b)*(a+b-1-c))*mass
    have gv : T b-T c=(b-c)*V := by
      dsimp only [T,H,V]; linear_combination ((b-c)*(b+c-1-a))*mass
    have pu : 0<U := by dsimp only [U]; nlinarith only [sq_nonneg (a-b),sq_pos_of_pos cp]
    have pv : 0<V := by dsimp only [V]; nlinarith only [sq_nonneg (b-c),sq_pos_of_pos ap]
    have bias : U<V := by
      have id : V-U=2*(a-c) := by dsimp only [V,U]; linear_combination (2*(a-c))*mass
      linarith only [ac,id]
    have l : c≤T c := by dsimp only [T]; nlinarith only [mul_nonneg cp.le (sub_nonneg.mpr mn)]
    change (T a+T b+T c=1 ∧ 1/6≤T c ∧ T c≤T b ∧ T b<T a) ∧ _
    refine ⟨⟨norm,lower.trans l,by linarith only [gv,mul_nonneg (sub_nonneg.mpr cb) pv.le],
      by linarith only [gu,mul_pos (sub_pos.mpr ba) pu]⟩,?_,?_,?_⟩
    · change T c<T b ↔ c<b; rw [←sub_pos,gv,mul_pos_iff_of_pos_right pv,sub_pos]
    · intro mid; change (1/3:ℝ)≤b at mid; change 1/3<T b
      have skew : a-b≤b-c := by linarith only [mid,mass]
      have d : (a-b)*U<(b-c)*V :=
        (mul_lt_mul_of_pos_left bias (sub_pos.mpr ba)).trans_le
          (mul_le_mul_of_nonneg_right skew pv.le)
      linarith only [d,gu,gv,norm]
    · change T a-T c≤(2/3)*(a-c); dsimp only [T]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ac.le) (sub_nonneg.mpr mx),
        mul_nonneg (sub_nonneg.mpr ac.le) (sub_nonneg.mpr lower)]
  have recu x n : P x (n+1)=step (P x n) := Function.iterate_succ_apply' _ _ _
  have valid x (hx : x∈Icc (1/6:ℝ) (1/3)) n : ok (P x n) := by
    induction n with
    | zero => change 5/6-x+x+1/6=1 ∧ (1/6:ℝ)≤1/6 ∧ 1/6≤x ∧ x<5/6-x
              exact ⟨by ring,le_rfl,hx.1,by linarith only [hx.2]⟩
    | succ n ih => rw [recu]; exact (calcStep _ ih).1
  have bottom x (hx : x∈Icc (1/6:ℝ) (1/3)) n : (P x n).2.2<(P x n).2.1 ↔ 1/6<x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [recu,(calcStep _ (valid x hx n)).2.1,ih]
  have later x (hx : x∈Icc (1/6:ℝ) (1/3)) {i j : ℕ} (ij : i<j) (m : 1/3≤(P x i).2.1) :
      1/3<(P x j).2.1 := by
    induction j,ij using Nat.le_induction with
    | base => rw [recu]; exact (calcStep _ (valid x hx i)).2.2.1 m
    | succ j _ ih => rw [recu]; exact (calcStep _ (valid x hx j)).2.2.1 ih.le
  have cont n : Continuous (fun x => P x n) := by
    induction n with
    | zero => change Continuous (fun x : ℝ => (5/6-x,x,(1/6:ℝ))); fun_prop
    | succ n ih => simp_rw [recu]; dsimp only [step]; fun_prop
  intro k pk
  have small : (P (1/6) k).2.1<1/3 := by
    have b := valid (1/6) (by norm_num : (1/6:ℝ)∈Icc (1/6:ℝ) (1/3)) k
    have n := bottom (1/6) (by norm_num) k; obtain ⟨mass,_,cb,ba⟩ := b
    have eq : (P (1/6) k).2.2=(P (1/6) k).2.1 :=
      le_antisymm cb (le_of_not_gt fun l => (lt_irrefl _ (n.mp l)))
    linarith only [eq,mass,ba]
  have large : 1/3<(P (1/3) k).2.1 := later (1/3) (by norm_num) pk (by change (1/3:ℝ)≤1/3; rfl)
  obtain ⟨x,hx,hit⟩ := intermediate_value_Icc (by norm_num : (1/6:ℝ)≤1/3)
    (cont k).snd.fst.continuousOn
    (show (1/3:ℝ)∈Icc (P (1/6) k).2.1 (P (1/3) k).2.1 from ⟨small.le,large.le⟩)
  have left : 1/6<x := lt_of_le_of_ne hx.1 (by rintro rfl; exact small.ne hit)
  have right : x<1/3 := lt_of_le_of_ne hx.2 (by rintro rfl; exact large.ne' hit)
  refine ⟨x,⟨left,right⟩,?_⟩; intro n s
  have width j : (P x j).1-(P x j).2.2≤(2/3:ℝ)^j*(2/3-x) := by
    induction j with
    | zero => change (5/6-x)-1/6≤(2/3:ℝ)^0*(2/3-x); apply le_of_eq; ring
    | succ j ih => rw [recu,pow_succ]; have b := (calcStep _ (valid x hx j)).2.2.2
                   linarith only [b,ih]
  refine ⟨(bottom x hx n).mpr left,(valid x hx n).2.2.2,width n,?_⟩
  rcases lt_trichotomy n k with lt|eq|gt
  · have b : s.2.1<1/3 := lt_of_not_ge (fun h => (later x hx lt h).ne' hit)
    exact ⟨iff_of_true b lt,iff_of_false b.ne lt.ne,iff_of_false b.not_gt lt.not_gt⟩
  · subst n; change (P x k).2.1=1/3 at hit; simp [s,hit]
  · have b : 1/3<s.2.1 := later x hx gt hit.ge
    exact ⟨iff_of_false b.not_gt gt.not_gt,iff_of_false b.ne' gt.ne',iff_of_true b gt⟩

end MathlibExt.Probability
