/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter Topology Set

private noncomputable def prodOK (q : ℝ) (n : ℕ) : ℝ := (1-(1/2:ℝ)^n)*(1-q^n)
private noncomputable def slope (q : ℝ) (n : ℕ) := prodOK q (n+1)-prodOK q n
private noncomputable def signBill (q : ℝ) (n : ℕ) := (n:ℝ)*slope q n-prodOK q n

private theorem tail (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) (n : ℕ) (hn : 2 ≤ n) :
    signBill q (n+1)<signBill q n := by
  have sq : q^n*(1-q/2)^2≤(1/2:ℝ)^2 := by
    have cap : q*(1-q/2)≤1/2 := by nlinarith only [sq_nonneg (1-q)]
    have lo : 0≤q*(1-q/2) := mul_nonneg hq.1.le (by linarith [hq.2])
    have two := pow_le_pow_left₀ lo cap 2
    have pn := pow_le_pow_of_le_one hq.1.le hq.2.le hn
    exact (mul_le_mul_of_nonneg_right pn (sq_nonneg _)).trans (by simpa [mul_pow] using two)
  have step : slope q (n+1)<slope q n := by
    dsimp only [slope,prodOK]; simp only [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right sq (pow_nonneg (by norm_num : (0:ℝ)≤1/2) n),
      mul_pos (pow_pos hq.1 n) (sq_pos_of_pos (sub_pos.mpr hq.2))]
  have change : signBill q (n+1)-signBill q n=((n:ℝ)+1)*(slope q (n+1)-slope q n) := by
    dsimp only [signBill,slope]; push_cast; ring
  exact sub_neg.mp (change ▸ mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr step))

private noncomputable def A (q : ℝ) (n : ℕ) := ∑ i∈range (n+1),q^i
private noncomputable def W (q : ℝ) (n : ℕ) := ∑ i∈range n,((i:ℝ)+1)*q^i

private theorem pairScore (q : ℝ) (n : ℕ) :
    signBill q n=(1-q)*((n:ℝ)/2*(1/2:ℝ)^n*A q n-(1-(1/2:ℝ)^n)*(1-q)*W q n) := by
  have G : (1-q)*A q n=1-q^(n+1) := by
    dsimp only [A]; have e := geom_sum_mul q (n+1); linarith only [e]
  have H : (1-q)^2*W q n=1-q^n-(n:ℝ)*(1-q)*q^n := by
    clear G
    induction n with
    | zero => simp [W]
    | succ n ih =>
      dsimp only [W] at ih ⊢; rw [sum_range_succ,pow_succ]; push_cast; linear_combination ih
  dsimp only [signBill,slope,prodOK]; rw [pow_succ (1/2:ℝ)]
  linear_combination -(n:ℝ)/2*(1/2:ℝ)^n*G+(1-(1/2:ℝ)^n)*H

private theorem rising (p : ℝ) (pp : p ∈ Ioo (0 : ℝ) 1) (n : ℕ) (hn : 0 < n)
    (price : p ≤ (1 / 2 : ℝ) ^ n) : 0<signBill (1-p) n := by
  let q := 1-p; have pq : 0<q := sub_pos.mpr pp.2; have uq : q<1 := by dsimp [q]; linarith [pp.1]
  have eq : (∑ i∈range (n+1),(i:ℝ)*q^i)=q*W q n := by
    rw [sum_range_succ' _ n]; simp only [Nat.cast_zero,zero_mul,add_zero,W,mul_sum]
    apply sum_congr rfl; intro i _; push_cast; rw [pow_succ]; ring
  have m : (∑ i∈range (n+1),(i:ℝ)*q^i)<∑ i∈range (n+1),(i:ℝ)*q^(n-i) := by
    have ref : (∑ i∈range (n+1),(i:ℝ)*q^i)=∑ i∈range (n+1),((n-i:ℕ):ℝ)*q^(n-i) := by
      simpa using (sum_range_reflect (fun i : ℕ => (i:ℝ)*q^i) (n+1)).symm
    have ref2 : (∑ i∈range (n+1),(i:ℝ)*q^(n-i))=∑ i∈range (n+1),((n-i:ℕ):ℝ)*q^i := by
      rw [←sum_range_reflect (fun i : ℕ => (i:ℝ)*q^(n-i))]; apply sum_congr rfl
      intro i hi; simp only [Nat.add_sub_cancel]
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
    have comp := sum_lt_sum (s:=range (n+1))
      (f:=fun i : ℕ => (i:ℝ)*q^i+((n-i:ℕ):ℝ)*q^(n-i))
      (g:=fun i : ℕ => (i:ℝ)*q^(n-i)+((n-i:ℕ):ℝ)*q^i) (fun i hi => by
        rcases le_total i (n-i) with le|ge
        · have a : (i:ℝ)≤((n-i:ℕ):ℝ) := by exact_mod_cast le
          nlinarith only [mul_nonneg (sub_nonneg.mpr a)
            (sub_nonneg.mpr (pow_le_pow_of_le_one pq.le uq.le le))]
        · have a : ((n-i:ℕ):ℝ)≤(i:ℝ) := by exact_mod_cast ge
          nlinarith only [mul_nonneg (sub_nonneg.mpr a)
            (sub_nonneg.mpr (pow_le_pow_of_le_one pq.le uq.le ge))])
      ⟨0,by simp,by
        simp only [CharP.cast_eq_zero,pow_zero,mul_one,tsub_zero,zero_add,zero_mul]
        exact mul_lt_of_lt_one_right (by exact_mod_cast hn) (pow_lt_one₀ pq.le uq hn.ne')⟩
    rw [sum_add_distrib,sum_add_distrib,←ref,←ref2] at comp; linarith only [comp]
  have ident : (∑ i∈range (n+1),(i:ℝ)*q^(n-i))=(n:ℝ)*A q n-q*W q n := by
    rw [←eq,←sum_range_reflect (fun i : ℕ => (i:ℝ)*q^(n-i)),A,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro i hi; have le := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [Nat.add_sub_cancel,Nat.sub_sub_self le,Nat.cast_sub le]; ring
  rw [eq,ident] at m
  rw [pairScore]; change 0<(1-q)*_; apply mul_pos (sub_pos.mpr uq)
  have w : 0≤W q n := sum_nonneg fun i _ => by positivity
  have h : (1-(1/2:ℝ)^n)*(1-q)≤(1/2:ℝ)^n*q := by dsimp only [q]; linarith only [price]
  nlinarith only [mul_pos (pow_pos (by norm_num : (0:ℝ)<1/2) n)
    (show 0<(n:ℝ)*A q n-2*(q*W q n) by linarith only [m]),mul_le_mul_of_nonneg_right h w]

/-- **An exponentially rare second certificate selects one exact batch width.**
Let $1<s\le 2$. For a natural number $N$ put $p=s/2^N$ and, for each positive integer $j$,
$V(j)=(1-2^{-j})(1-(1-p)^j)/j$. For every sufficiently large $N$ we have $0<p<1$, $N>0$,
and $V(j)<V(N)$ for every positive integer $j\ne N$. In particular, for $s=2$: for every
sufficiently large $m$, at $p=2^{-m}$ the unique best width is $m+1$, not $m$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, defines product probability spaces. In the
model behind $V$, each of $j$ agents takes two checks, one with success probability $1/2$
and the other with success probability $p$. All $2j$ outcomes are mutually independent across
checks and agents. A batch is doubly certified if each check is passed by at least one agent,
not necessarily the same one for both. The model motivates $V(j)$ as the expected number of doubly
certified batches per agent; the width result for $V$ is proved here. -/
theorem rare_certificate_batch_width (s : ℝ) (phase : s ∈ Ioc (1 : ℝ) 2) :
    ∀ᶠ N : ℕ in atTop,let p := s*(1/2:ℝ)^N
      let V := fun j : ℕ => (1-(1/2:ℝ)^j)*(1-(1-p)^j)/(j:ℝ)
      p∈Ioo (0:ℝ) 1 ∧ 0<N ∧ ∀ j : ℕ,0<j → j≠N → V j<V N := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have cp : Tendsto (fun N : ℕ => s*(1/2:ℝ)^N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=s)).mul h0
  have np : Tendsto (fun N : ℕ => (N:ℝ)*(s*(1/2:ℝ)^N)) atTop (𝓝 0) := by
    simpa [mul_left_comm] using (tendsto_const_nhds (x:=s)).mul h1
  have good := ((tendsto_const_nhds (x:=s)).mul (((tendsto_const_nhds (x:=(1:ℝ))).sub h0).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub np))).eventually_const_lt
      (show 1<s*((1-0)*(1-0)) by linarith [phase.1])
  filter_upwards [eventually_ge_atTop 2,
    cp.eventually_lt_const (by norm_num : (0:ℝ)<1),good] with N two small big
  intro p V; have npos : 0<N := by omega
  have pp : 0<p := mul_pos (by linarith [phase.1]) (by positivity)
  let q := 1-p; have pq : 0<q := sub_pos.mpr small; have uq : q<1 := by dsimp only [q]; linarith
  let r := (1/2:ℝ)^N; have rp : 0<r := by dsimp [r]; positivity
  have ur : r<1 := pow_lt_one₀ (by norm_num) (by norm_num) npos.ne'
  change 1<s*((1-r)*(1-(N:ℝ)*p)) at big
  have bern : 1-(N:ℝ)*p≤q^N := by
    have h := one_add_mul_le_pow (show -2≤ -p by
      linarith only [small,show p=s*(1/2:ℝ)^N from rfl]) N
    simpa [q,sub_eq_add_neg] using h
  have a : A q N≤(N:ℝ)+1 := by
    dsimp only [A]; exact (sum_le_sum fun i _ => pow_le_one₀ pq.le uq.le).trans (by simp)
  have w : (N:ℝ)*((N:ℝ)+1)/2*q^N≤W q N := by
    have sum (m : ℕ) : (∑ i∈range m,((i:ℝ)+1))=(m:ℝ)*((m:ℝ)+1)/2 := by
      induction m with
      | zero => simp
      | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
    rw [←sum N,sum_mul]; apply sum_le_sum; intro i hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pq.le uq.le (mem_range.mp hi).le)
      (by positivity)
  have neg : signBill q N<0 := by
    rw [pairScore]; apply mul_neg_of_pos_of_neg (sub_pos.mpr uq); apply sub_neg.mpr
    have hi := mul_le_mul_of_nonneg_left a (show 0≤(N:ℝ)/2*r by positivity)
    have lo := mul_le_mul_of_nonneg_left w
      (show 0≤(1-r)*p from mul_nonneg (sub_nonneg.mpr ur.le) pp.le)
    have gap := mul_lt_mul_of_pos_left (big.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left bern (sub_nonneg.mpr ur.le)) (by linarith [phase.1])))
      (show 0<(N:ℝ)*((N:ℝ)+1)/2*r by positivity)
    change (N:ℝ)/2*r*A q N<(1-r)*(1-q)*W q N
    rw [show 1-q=p by dsimp only [q]; ring]
    have id : p=s*r := rfl
    rw [id] at lo ⊢; nlinarith only [hi,lo,gap]
  have compare (j : ℕ) (pj : 0<j) : V j<V (j+1) ↔ 0<signBill q j := by
    change prodOK q j/(j:ℝ)<prodOK q (j+1)/(j+1:ℕ) ↔ _
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    dsimp only [signBill,slope]; push_cast; constructor <;> intro h <;> linarith only [h]
  have fall (j : ℕ) (pj : 0<j) : V (j+1)<V j ↔ signBill q j<0 := by
    change prodOK q (j+1)/(j+1:ℕ)<prodOK q j/(j:ℝ) ↔ _
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    dsimp only [signBill,slope]; push_cast; constructor <;> intro h <;> linarith only [h]
  have up (j : ℕ) (pos : 0<j) (lt : j<N) : V j<V (j+1) := by
    apply (compare j pos).mpr; apply rising _ ⟨pp,small⟩ _ pos
    have order := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) (by omega : j+1≤N)
    have cost := mul_le_mul_of_nonneg_right phase.2 rp.le; rw [pow_succ] at order
    dsimp only [p,r] at cost ⊢; linarith only [cost,order]
  have down j (hj : N≤j) : signBill q j<0 := by
    induction j, hj using Nat.le_induction with
    | base => exact neg
    | succ j h ih => exact (tail q ⟨pq,uq⟩ j (two.trans h)).trans ih
  refine ⟨⟨pp,small⟩,npos,?_⟩
  intro j pos ne; rcases lt_or_gt_of_ne ne with lt|gt
  · exact (strictMonoOn_of_lt_succ (s:=Icc 1 N) (f:=V) inferInstance
      (fun i _ hi hj => up i hi.1 hj.2))
      ⟨pos,lt.le⟩ ⟨npos,le_rfl⟩ lt
  · exact (strictAntiOn_of_succ_lt (s:=Ici N) (f:=V) inferInstance
      (fun i _ hi _ => (fall i (npos.trans_le hi)).mpr (down i hi)))
      (show N∈Ici N from Nat.le_refl N) (show j∈Ici N from gt.le) gt

end MathlibExt.Probability
