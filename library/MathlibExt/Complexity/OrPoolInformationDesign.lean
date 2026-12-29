/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import MathlibExt.Probability.Statistics.FisherInformation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **The optimal size of a Bernoulli OR pool is determined by a universal cutoff.**
For independent bits with common success probability $p$ strictly between zero and one,
observe only whether at least one succeeds. For a positive integer pool size $k$ the Fisher
information (`fisherInformation`, with counting measure on the two outcomes) of this observed bit
at $p$ is $k^2/((1-p)^2(\exp(uk)-1))$, where $u=-\log(1-p)$. As a function of
positive real size this formula increases strictly up to $c/u$ and decreases thereafter,
where $c$ is the unique root in $(1,2)$ of $(2-c)\exp(c)=2$. The integer optimum is among
the adjacent sizes bracketing $c/u$, with sizes below one replaced by one. Information per
input bit decreases strictly with size.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 4.10, p. 96, computes the activation probability for a disjunction
of disjoint conjunctions on fair bits. The information-optimal OR pool size is proved here. -/
theorem or_pool_information_design (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    let q := 1-p; let u := -log q
    let F := fun k : ℝ => k^2/(q^2*(exp (u*k)-1))
    let zero := fun k : ℕ => fun z : ℝ => (1-z)^k
    ∃ c∈Ioo (1:ℝ) 2,(2-c)*exp c=2 ∧ (∀ y∈Ioo (1:ℝ) 2,(2-y)*exp y=2 → y=c) ∧
      (∀ k : ℕ,0<k → (deriv (zero k) p)^2/(zero k p*(1-zero k p))=F k) ∧
      StrictMonoOn F (Ioc 0 (c/u)) ∧ StrictAntiOn F (Ici (c/u)) ∧
      StrictAntiOn (fun x => F x/x) (Ioi 0) ∧
      (∀ k : ℕ,0<k → F k≤max (F (max 1 ⌊c/u⌋₊ : ℕ)) (F (⌊c/u⌋₊+1 : ℕ))) ∧
      ∀ k : ℕ,0<k → Statistics.FisherInformation.fisherInformation
        (MeasureTheory.Measure.count : MeasureTheory.Measure Bool)
        (fun θ b => if b then 1-(1-θ)^k else (1-θ)^k) p=F k := by
  intro q u F zero
  have pq : 0<q := sub_pos.mpr h1
  have small : q<1 := sub_lt_self _ hp
  have pu : 0<u := neg_pos.mpr (log_neg pq small)
  let H := fun x : ℝ => (2-x)*exp x-2
  have der x : HasDerivAt H ((1-x)*exp x) x := by
    convert ((((hasDerivAt_id x).const_sub 2).mul (hasDerivAt_exp x)).sub_const 2) using 1 <;>
      first | rfl | (dsimp; ring)
  have cont : Continuous H := by dsimp only [H]; fun_prop
  have inc : StrictMonoOn H (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cont.continuousOn; intro x hx
    rw [interior_Icc] at hx; rw [(der x).deriv]; exact mul_pos (sub_pos.mpr hx.2) (exp_pos _)
  have dec : StrictAntiOn H (Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) cont.continuousOn; intro x hx
    rw [interior_Ici] at hx; rw [(der x).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (exp_pos _)
  have h0 : H 0=0 := by norm_num [H]
  have h2 : H 2<0 := by norm_num [H]
  have hleft : 0<H 1 := by simpa only [h0] using inc (by norm_num) (by norm_num) zero_lt_one
  obtain ⟨c,hc,hroot⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)≤2) cont.continuousOn
    (show (0:ℝ)∈Icc (H 2) (H 1) from ⟨h2.le,hleft.le⟩)
  have pc : 1<c := hc.1.lt_of_ne (fun e => hleft.ne' (e ▸ hroot))
  have c2 : c<2 := hc.2.lt_of_ne (fun e => h2.ne (e ▸ hroot))
  have cp : 0<c := zero_lt_one.trans pc
  have left x (px : 0<x) (xc : x<c) : 0<H x := by
    rcases le_or_gt x 1 with le|lt
    · simpa only [h0] using inc (by norm_num) ⟨px.le,le⟩ px
    · simpa only [hroot] using dec lt.le pc.le xc
  have right x (cx : c<x) : H x<0 := by simpa only [hroot] using dec pc.le (pc.trans cx).le cx
  let G := fun x : ℝ => x^2/(exp x-1)
  have nz x (px : 0<x) : 0<exp x-1 := sub_pos.mpr (one_lt_exp_iff.mpr px)
  have gd x (px : 0<x) : HasDerivAt G (x*H x/(exp x-1)^2) x := by
    convert ((hasDerivAt_id x).pow 2).div ((hasDerivAt_exp x).sub_const 1) (nz x px).ne'
      using 1 <;> first | rfl | (dsimp [H]; ring)
  have gin : StrictMonoOn G (Ioc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..)
      (fun x hx => (gd x hx.1).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ioc] at hx; rw [(gd _ hx.1).deriv]
    exact div_pos (mul_pos hx.1 (left _ hx.1 hx.2)) (sq_pos_of_pos (nz _ hx.1))
  have gout : StrictAntiOn G (Ici c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x hx => (gd x (cp.trans_le hx)).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ici] at hx; rw [(gd _ (cp.trans hx)).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (cp.trans hx) (right _ hx))
      (sq_pos_of_pos (nz _ (cp.trans hx)))
  have rep x : F x=G (u*x)/(u^2*q^2) := by dsimp only [F,G]; field_simp [pu.ne',pq.ne']
  have positive := sq_pos_of_pos pu; have scale := mul_pos positive (sq_pos_of_pos pq)
  have fi : StrictMonoOn F (Ioc 0 (c/u)) := by
    intro x hx y hy lt; rw [rep,rep]; apply div_lt_div_of_pos_right _ scale; apply gin
    · exact ⟨mul_pos pu hx.1,by linarith only [(le_div_iff₀ pu).mp hx.2]⟩
    · exact ⟨mul_pos pu hy.1,by linarith only [(le_div_iff₀ pu).mp hy.2]⟩
    · exact mul_lt_mul_of_pos_left lt pu
  have fo : StrictAntiOn F (Ici (c/u)) := by
    intro x hx y hy lt; rw [rep,rep]; apply div_lt_div_of_pos_right _ scale; apply gout
    · change c≤u*x; linarith only [(div_le_iff₀ pu).mp (show c/u≤x from hx)]
    · change c≤u*y; linarith only [(div_le_iff₀ pu).mp (show c/u≤y from hy)]
    · exact mul_lt_mul_of_pos_left lt pu
  have fish : ∀ k : ℕ,0<k → (deriv (zero k) p)^2/(zero k p*(1-zero k p))=F k := by
    intro k pk; obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pk.ne'
    have hd := (((hasDerivAt_id p).const_sub 1).pow (j+1)).deriv
    change deriv (fun z : ℝ => (1-z)^(j+1)) p=_ at hd; dsimp only [zero]; rw [hd]
    have ex : exp (u*(j+1))=(q^(j+1))⁻¹ := by
      dsimp only [u]; rw [neg_mul,exp_neg,mul_comm,←Nat.cast_add_one,exp_nat_mul,exp_log pq]
    dsimp only [F]; push_cast; rw [ex]; change (((j:ℝ)+1)*q^j*(-1))^2 / (q^(j+1)*(1-q^(j+1)))=_
    have n1 : 0<1-q^(j+1) := sub_pos.mpr (pow_lt_one₀ pq.le small (by omega))
    field_simp [pq.ne',n1.ne']; dsimp only [q] at *; simp only [pow_succ]; ring
  refine ⟨c,⟨pc,c2⟩,sub_eq_zero.mp hroot,
    fun y hy e => dec.injOn hy.1.le pc.le ((sub_eq_zero.mpr e).trans hroot.symm),
    fish,fi,fo,?_,?_,?_⟩
  · let J := fun x : ℝ => x/(exp x-1)
    let h := fun x : ℝ => (1-x)*exp x-1
    have hd x : HasDerivAt h (-x*exp x) x := by
      convert ((((hasDerivAt_id x).const_sub 1).mul (hasDerivAt_exp x)).sub_const 1) using 1 <;>
        first | rfl | (dsimp; ring)
    have ha : StrictAntiOn h (Ici 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
      intro x hx; rw [interior_Ici] at hx; rw [(hd x).deriv]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hx) (exp_pos _)
    have ja : StrictAntiOn J (Ioi 0) := by
      have jd x (px : 0<x) : HasDerivAt J (h x/(exp x-1)^2) x := by
        convert (hasDerivAt_id x).div ((hasDerivAt_exp x).sub_const 1) (nz x px).ne'
          using 1 <;> first | rfl | (dsimp [h]; ring)
      apply strictAntiOn_of_deriv_neg (convex_Ioi _)
        (fun x hx => (jd _ hx).continuousAt.continuousWithinAt)
      intro x hx; rw [interior_Ioi] at hx
      rw [(jd _ hx).deriv]; apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (nz _ hx))
      simpa [h] using ha (show (0:ℝ)∈Ici 0 from le_rfl) hx.le hx
    have je x (px : 0<x) : F x/x=J (u*x)/(u*q^2) := by
      dsimp only [J,F]; field_simp [px.ne',pu.ne',pq.ne']
    intro x hx y hy lt; change F y/y<F x/x; rw [je _ hx,je _ hy]
    exact div_lt_div_of_pos_right
      (ja (mul_pos pu hx) (mul_pos pu hy) (mul_lt_mul_of_pos_left lt pu))
      (mul_pos pu (sq_pos_of_pos pq))
  · intro k hk; let v := c/u; have pv := div_pos cp pu; by_cases le : k≤⌊v⌋₊
    · have l : 1≤⌊v⌋₊ := by omega
      rw [max_eq_right l]
      exact (fi.monotoneOn
        ⟨by exact_mod_cast hk,(Nat.cast_le.mpr le).trans (Nat.floor_le pv.le)⟩
        ⟨by exact_mod_cast l.trans_lt' Nat.zero_lt_one,Nat.floor_le pv.le⟩
        (Nat.cast_le.mpr le)).trans (le_max_left ..)
    · have h := Nat.lt_floor_add_one v; have e : ⌊v⌋₊+1≤k := by omega
      exact (fo.antitoneOn (show v≤(⌊v⌋₊+1:ℕ) by exact_mod_cast h.le)
        (show v≤(k:ℝ) from h.le.trans (by exact_mod_cast e))
        (Nat.cast_le.mpr e)).trans (le_max_right ..)
  · intro k pk; rw [← fish k pk]
    have z0 : 0<zero k p := pow_pos pq k
    have z1 : zero k p<1 := pow_lt_one₀ pq.le small pk.ne'
    rw [Statistics.FisherInformation.fisherInformation,
      MeasureTheory.integral_fintype _]
    · simp only [Fintype.sum_bool, MeasureTheory.count_real_singleton, one_smul, ite_true,
        Bool.false_eq_true, ite_false, deriv_const_sub]
      change (-deriv (zero k) p)^2/(1-zero k p)+deriv (zero k) p^2/zero k p=_
      field_simp [z0.ne',(sub_pos.mpr z1).ne']; ring
    · exact MeasureTheory.Integrable.of_finite

end MathlibExt.Probability
