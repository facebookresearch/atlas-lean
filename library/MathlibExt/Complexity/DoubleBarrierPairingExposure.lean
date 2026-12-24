/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **A two-boundary walk can lose every intermediate pairing as the coin bias increases.**
Start at zero and stop at a balance of two or minus two. Use $2m$ independent coins of
bias $1/2<p<1$ and as many of bias $1-p$, with $m\ge2$. Choose $0\le k\le m$ high pairs,
then $2m-2k$ mixed pairs, then $k$ pairs of two low coins. A split pair restores zero;
two equal outcomes cause exit. Pay one for the upper exit, minus one for the lower, and
an arbitrary real amount if neither is reached. Write $s=2p(1-p)$ and $h=1-s$.
When $h^2<s$, every pairing count is the unique best choice at some terminal payment.
When $h^2>s$, each interior count loses strictly to a neighbor at every payment. At the
intervening equality, and only then, one terminal payment ties every count.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, provides the independent finite trials. The
boundary-exit reward and its pairing transition are proved here. -/
theorem double_barrier_pairing_exposure (m : ℕ) (hm : 2 ≤ m) (p : ℝ) (lp : 1 / 2 < p)
    (up : p < 1) :
    let s := 2*p*(1-p); let h := 1-s; let a := (2*p-1)/h
    let raw := fun (k : ℕ) (r : ℝ) => let mid := h^(2*m-2*k)
      a*(1-s^k)*(1-s^k*mid)+r*s^(2*k)*mid
    (h^2<s → ∀ j≤m,∃ r : ℝ,∀ k≤m,k≠j → raw k r<raw j r) ∧
      (s<h^2 → ∀ r : ℝ,∀ j,0<j → j<m → raw j r<raw (j-1) r ∨ raw j r<raw (j+1) r) ∧
      ((∃ r : ℝ,∀ j≤m,raw j r=raw 0 r) ↔ h^2=s) := by
  intro s h a raw
  have pp : 0<p := by linarith only [lp]
  have sp : 0<s := by dsimp only [s]; positivity [sub_pos.mpr up]
  have sh : s<h := by dsimp only [h,s]; nlinarith only [sq_pos_of_pos (sub_pos.mpr lp)]
  have hp := sp.trans sh; have hu : h<1 := by dsimp only [h]; linarith only [sp]
  have su := sh.trans hu
  have ap : 0<a := div_pos (by linarith only [lp]) hp
  let B := h^2/s; let C := (s/h)^2; let H := h^(2*m)
  have bp : 0<B := div_pos (sq_pos_of_pos hp) sp
  have cp : 0<C := sq_pos_of_pos (div_pos sp hp)
  have cu : C<1 := pow_lt_one₀ (div_nonneg sp.le hp.le) ((div_lt_one hp).mpr sh) (by decide)
  have Hp : 0<H := pow_pos hp _
  let U := fun (k : ℕ) (r : ℝ) => a*(1-s^k-H*(1/B)^k)+(r+a)*H*C^k
  have eq k (le : k≤m) r : raw k r=U k r := by
    let M := h^(2*m-2*k)
    have M0 : M*(h^k)^2=H := by dsimp only [M,H]; rw [←pow_mul,←pow_add]; congr 1; omega
    have nr : 1/B=s/h^2 := by dsimp only [B]; rw [one_div_div]
    have tt : (1/B)^k=s^k/(h^k)^2 := by rw [nr,div_pow,←pow_mul,Nat.mul_comm 2 k,pow_mul]
    have hn : (h^k)^2≠0 := pow_ne_zero _ (pow_ne_zero _ hp.ne')
    have t : s^k*M=H*(1/B)^k := by rw [tt,←mul_div_assoc,eq_div_iff hn,←M0]; ring
    have cc : C^k=(s^k)^2/(h^k)^2 := by
      dsimp only [C]; rw [←pow_mul,Nat.mul_comm 2 k,pow_mul,div_pow,div_pow]
    have z : (s^k)^2*M=H*C^k := by rw [cc,←mul_div_assoc,eq_div_iff hn,←M0]; ring
    change a*(1-s^k)*(1-s^k*M)+r*s^(2*k)*M=U k r
    dsimp only [U]; rw [show (r+a)*H*C^k=(r+a)*(H*C^k) by ring,←t,←z,Nat.mul_comm 2 k,pow_mul]
    ring
  let T := fun k : ℕ => a*((1-s)*B^k/H+(1-1/B)*(1/s)^k)/(1-C)-a
  have price k r : U (k+1) r-U k r= (T k-r)*(H*C^k*(1-C)) := by
    have prod : B*C=s := by dsimp only [B,C]; field_simp
    have inv : (1/s)*C=1/B := by dsimp only [B,C]; field_simp
    have pow1 := congrArg (fun x : ℝ => x^k) prod; rw [mul_pow] at pow1
    have pow2 := congrArg (fun x : ℝ => x^k) inv; rw [mul_pow] at pow2
    let L := (1-s)*B^k/H+(1-1/B)*(1/s)^k
    have tl : (T k+a)*(1-C)=a*L := by
      change (a*L/(1-C)-a+a)*(1-C)=a*L
      rw [sub_add_cancel,div_mul_cancel₀ _ (sub_pos.mpr cu).ne']
    have lh : L*H=(1-s)*B^k+H*((1-1/B)*(1/s)^k) := by
      dsimp only [L]; rw [add_mul,div_mul_cancel₀ _ Hp.ne']; ring
    calc U (k+1) r-U k r = a*((1-s)*s^k+H*((1-1/B)*(1/B)^k))-
          (r+a)*(H*C^k*(1-C)) := by dsimp only [U]; simp only [pow_succ]; ring
         _ = a*(L*H)*C^k-(r+a)*(H*C^k*(1-C)) := by rw [lh,←pow1,←pow2]; ring
         _ = _ := by linear_combination -(H*C^k)*tl
  have positive k : 0<H*C^k*(1-C) := mul_pos (mul_pos Hp (pow_pos cp _)) (sub_pos.mpr cu)
  have mono (sub : B<1) : StrictAnti T := by
    apply strictAnti_nat_of_succ_lt; intro k; dsimp only [T]
    apply sub_lt_sub_right; apply div_lt_div_of_pos_right _ (sub_pos.mpr cu)
    apply mul_lt_mul_of_pos_left _ ap; apply add_lt_add
    · apply div_lt_div_of_pos_right _ Hp; apply mul_lt_mul_of_pos_left _ (sub_pos.mpr su)
      exact pow_lt_pow_right_of_lt_one₀ bp sub (by omega)
    · apply mul_lt_mul_of_neg_left _ (sub_neg.mpr ((one_lt_div bp).mpr sub))
      exact pow_lt_pow_right₀ ((one_lt_div sp).mpr su) (by omega)
  have anti (sup : 1<B) : StrictMono T := by
    apply strictMono_nat_of_lt_succ; intro k; dsimp only [T]
    apply sub_lt_sub_right; apply div_lt_div_of_pos_right _ (sub_pos.mpr cu)
    apply mul_lt_mul_of_pos_left _ ap; apply add_lt_add
    · apply div_lt_div_of_pos_right _ Hp; apply mul_lt_mul_of_pos_left _ (sub_pos.mpr su)
      exact pow_lt_pow_right₀ sup (by omega)
    · apply mul_lt_mul_of_pos_left _ (sub_pos.mpr ((div_lt_one bp).mpr sup))
      exact pow_lt_pow_right₀ ((one_lt_div sp).mpr su) (by omega)
  have peak (sub : B<1) j (room : j≤m) : ∃ r : ℝ,∀ k≤m,k≠j → raw k r<raw j r := by
    have down := mono sub
    let r := if j=0 then T 0+1 else (T (j-1)+T j)/2
    have high : T j<r := by
      by_cases z : j=0
      · subst j; dsimp [r]; linarith
      · dsimp only [r]; rw [ite_eq_right z]; linarith only [down (show j-1<j by omega)]
    have before k (lt : k<j) : U k r<U (k+1) r := by
      have bound := down.antitone (show k≤j-1 by omega)
      have less : r<T k := by dsimp only [r]; rw [ite_eq_right (by omega)]
                              linarith only [bound,down (show j-1<j by omega)]
      apply sub_pos.mp; rw [price]; exact mul_pos (sub_pos.mpr less) (positive _)
    have after k (le : j≤k) : U (k+1) r<U k r := by
      apply sub_neg.mp; rw [price]; exact mul_neg_of_neg_of_pos
        (sub_neg.mpr ((down.antitone le).trans_lt high)) (positive _)
    refine ⟨r,?_⟩; intro k km ne; rw [eq k km,eq j room]
    rcases lt_or_gt_of_ne ne with lt|lt
    · have climb {v : ℕ} (h : k<v) (small : v≤j) : U k r<U v r := by
        induction v,h using Nat.le_induction with
        | base => exact before k (by omega)
        | succ n _ ih => exact (ih (by omega)).trans (before n (by omega))
      exact climb lt le_rfl
    · have fall {v : ℕ} (h : j<v) : U v r<U j r := by
        induction v,h using Nat.le_induction with
        | base => exact after j le_rfl
        | succ n hn ih => exact (after n (by omega)).trans ih
      exact fall lt
  have valley (sup : 1<B) r j (jp : 0<j) (jm : j<m) :
      raw j r<raw (j-1) r ∨ raw j r<raw (j+1) r := by
    rw [eq j jm.le,eq (j-1) (by omega),eq (j+1) (by omega)]
    by_cases lt : r<T j
    · right; apply sub_pos.mp; rw [price]; exact mul_pos (sub_pos.mpr lt) (positive _)
    · left; have l := (anti sup (show j-1<j by omega)).trans_le (not_lt.mp lt)
      have e := price (j-1) r; rw [show j-1+1=j by omega] at e
      exact sub_neg.mp (e.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr l) (positive _)))
  refine ⟨fun sm => peak ((div_lt_one sp).mpr sm),fun lg => valley ((one_lt_div sp).mpr lg),?_⟩
  constructor
  · rintro ⟨r,tie⟩; have same k (k1 : k+1≤m) : T k=r := by
      have z := price k r; rw [←eq _ k1,←eq _ (by omega)] at z
      rw [tie _ k1,tie k (by omega),sub_self] at z
      exact sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right (positive _).ne')
    have h0 := same 0 (by omega); have h1 := same 1 (by omega)
    rcases lt_trichotomy B 1 with lt|e|gt
    · have u := mono lt (show 0<1 by decide); linarith only [u,h0,h1]
    · exact (div_eq_one_iff_eq sp.ne').mp e
    · have u := anti gt (show 0<1 by decide); linarith only [u,h0,h1]
  · intro e; have u : B=1 := (div_eq_one_iff_eq sp.ne').mpr e
    refine ⟨T 0,?_⟩; intro k km; rw [eq _ km,eq _ (by omega)]
    induction k with
    | zero => rfl
    | succ k ih => have z := price k (T 0); have t : T k=T 0 := by simp [T,u]
                   rw [t,sub_self,zero_mul] at z; linarith only [z,ih (by omega)]

end MathlibExt.Probability
