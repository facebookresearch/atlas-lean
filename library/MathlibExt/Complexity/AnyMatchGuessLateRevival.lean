/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Filter Topology Set

/-- **One match bit can lose value after three probes and regain it arbitrarily late.**
A hidden name and every probe are independent draws from the same three-name law.
The only report says whether any probe equals the hidden name; the number of probes is
known but the probes themselves are not. Use a correct guess as unit payoff. For any
proposed late horizon one can keep the middle mass at two fifths and choose the other
two strictly positive masses so that the information gain has a strict local maximum
at three probes. Past the proposed horizon there is another strict increase, followed
by a strict decrease at some later step. Here gain means optimal success with the bit
minus optimal success without it. The most common name is optimal after a match; after
no match the three unnormalized posterior masses are $p(1-p)^n$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite draws for the hidden
name and its probes. The separated rises of the guessing value are proved here. -/
theorem any_match_guess_late_revival :
    let miss := fun (p : ℝ) (n : ℕ) => p*(1-p)^n
    let V := fun a b c n => max (miss a n) (max (miss b n) (miss c n))-miss a n
    ∀ H : ℕ,∃ a b c : ℝ,0<c ∧ c<b ∧ b=2/5 ∧ b<a ∧ a+b+c=1 ∧
      V a b c 2<V a b c 3 ∧ V a b c 4<V a b c 3 ∧
      ∃ n>max H 4,V a b c n<V a b c (n+1) ∧ ∃ j>n,V a b c (j+1)<V a b c j := by
  intro miss V H
  obtain ⟨K,small⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤5/8) (by norm_num : (5/8:ℝ)<1)).eventually_lt_const
    (by norm_num : (0:ℝ)<1/1000))
  obtain ⟨L,low⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤125/128) (by norm_num : (125/128:ℝ)<1)).eventually_lt_const
    (by norm_num : (0:ℝ)<1/4))
  let n := max K (max L (max H 4+1)); let c : ℝ := (5/8)^n; let b : ℝ := 2/5; let a := 3/5-c
  have pc : 0<c := pow_pos (by norm_num) n
  have csmall : c<1/1000 := small n (le_max_left ..)
  have bc : c<b := by dsimp only [b]; linarith
  have ba : b<a := by dsimp only [a,b]; linarith
  have half : 1/2<a := by dsimp only [a]; linarith
  have ua : a<3/5 := by dsimp only [a]; linarith
  have aa : a<1 := by linarith
  have pb : 0<b := pc.trans bc; have pa := pb.trans ba
  have norm : a+b+c=1 := by dsimp only [a,b]; ring
  have tick n x : miss x (n+1)-miss x n= -(x^2*(1-x)^n) := by
    dsimp only [miss]; rw [pow_succ]; ring
  have early (i : ℕ) (hi : 2 ≤ i) (le : i ≤ 4) : V a b c i=miss b i-miss a i := by
    have ac : miss a i≤(3/5:ℝ)*(401/1000)^i := mul_le_mul ua.le
      (pow_le_pow_left₀ (sub_nonneg.mpr aa.le) (by dsimp only [a]; linarith) _)
      (pow_nonneg (sub_nonneg.mpr aa.le) _) (by norm_num)
    have cc : miss c i≤c := mul_le_of_le_one_right pc.le (pow_le_one₀ (by linarith) (by linarith))
    have bb : (3/5:ℝ)*(401/1000)^i≤miss b i ∧ (1/1000:ℝ)≤miss b i := by
      interval_cases i <;> norm_num [b,miss]
    dsimp only [V]; rw [max_eq_left (cc.trans (csmall.le.trans bb.2)),max_eq_right (ac.trans bb.1)]
  have first : V a b c 2<V a b c 3 := by
    rw [early 2 (by decide) (by decide),early 3 (by decide) (by decide)]
    have id : a*(1-a)-b*(1-b)=(a-b)*c := by linear_combination (b-a)*norm
    have plus : 0<a*(1-a)+b*(1-b) := add_pos (mul_pos pa (sub_pos.mpr aa))
      (mul_pos pb (by dsimp only [b]; norm_num))
    have fact := mul_pos (mul_pos (sub_pos.mpr ba) pc) plus
    rw [←id] at fact; nlinarith only [fact,tick 2 a,tick 2 b]
  have second : V a b c 4<V a b c 3 := by
    rw [early 3 (by decide) (by decide),early 4 (by decide) (by decide)]
    have upper : a^2*(1-a)^3≤(3/5:ℝ)^2*(401/1000)^3 := mul_le_mul
      (pow_le_pow_left₀ pa.le ua.le _) (pow_le_pow_left₀ (sub_nonneg.mpr aa.le)
        (by dsimp only [a]; linarith) _)
      (pow_nonneg (sub_nonneg.mpr aa.le) _) (by norm_num)
    have strict : (3/5:ℝ)^2*(401/1000)^3<b^2*(1-b)^3 := by norm_num [b]
    have da := tick 3 a; have db := tick 3 b
    norm_num only [Nat.reduceAdd] at da db
    linarith only [upper.trans_lt strict,da,db]
  have nn : max H 4<n := by dsimp only [n]; omega
  have cc : c^2<(1/4:ℝ)*b^n := by
    have l := low n (show L≤n by dsimp only [n]; omega)
    have id : c^2=(125/128:ℝ)^n*b^n := by
      dsimp only [c,b]; rw [←mul_pow,←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    rw [id]; exact mul_lt_mul_of_pos_right l (pow_pos pb _)
  have lg : (3/5:ℝ)^n≤miss c n := by
    dsimp only [miss,c]; rw [←mul_pow]; apply pow_le_pow_left₀ (by norm_num)
    change 3/5≤(5/8)*(1-c); linarith only [csmall]
  have base (j : ℕ) (z : ℝ) (z0 : 0≤z) (z1 : z≤1) (p : 1-z≤3/5) : miss z j≤(3/5:ℝ)^j := by
    dsimp only [miss]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr z1) p _) z0).trans
      (mul_le_of_le_one_left (by positivity) z1)
  have maxC : V a b c n=miss c n-miss a n := by
    have la := base n a pa.le aa.le (by linarith)
    have lb := base n b pb.le (by norm_num [b]) (by norm_num [b])
    dsimp only [V]; rw [max_eq_right (lb.trans lg),max_eq_right (la.trans lg)]
  have next : V a b c n<V a b c (n+1) := by
    rw [maxC]; dsimp only [V]; apply lt_of_lt_of_le _ (sub_le_sub_right
      ((le_max_right _ _).trans (le_max_right _ _)) _)
    have h1 := mul_le_of_le_one_right (sq_nonneg c)
      (pow_le_one₀ (by linarith : 0≤1-c) (by linarith : 1-c≤1) (n:=n))
    have h2 : b^n≤(1-a)^n := pow_le_pow_left₀ pb.le (by linarith) _
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) half.le 2
    nlinarith only [tick n c,tick n a,h1,cc,mul_nonneg (sub_nonneg.mpr h3)
      (pow_nonneg (by linarith : 0≤1-a) n),h2]
  refine ⟨a,b,c,pc,bc,rfl,ba,norm,first,second,n,nn,next,?_⟩
  by_contra! no
  have inc (j : ℕ) (hj : n + 1 ≤ j) : V a b c (n+1)≤V a b c j := by
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (no j (by omega))
  have non : 0≤V a b c n := sub_nonneg.mpr (le_max_left _ _)
  have positive := non.trans_lt next
  have conv (z : ℝ) (hz : 0<z) (uz : z<1) : Tendsto (fun j => miss z j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr uz.le) (show 1-z<1 by linarith)).const_mul z
  have tend : Tendsto (fun j => V a b c j) atTop (𝓝 0) := by
    have bconv := (conv b pb (by norm_num [b])).max (conv c pc (by linarith))
    have e := ((conv a pa aa).max bconv).sub (conv a pa aa)
    simpa [V,Pi.sub_def] using e
  obtain ⟨N,cold⟩ := eventually_atTop.mp (tend.eventually_lt_const positive)
  exact (cold (max N (n+1)) (le_max_left ..)).not_ge (inc _ (le_max_right ..))

end MathlibExt.Probability
