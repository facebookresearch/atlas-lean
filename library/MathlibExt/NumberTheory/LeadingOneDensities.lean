/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.LinearCombination

/-!
# Densities of integers beginning with one

The blocks of consecutive integers starting with one have a simple exact count. For the
Dirichlet series, integrating the decreasing summand on each block gives a geometric series;
the total error stays bounded even as the real exponent decreases to one.

## References

* K. Kedlaya, UC San Diego Math 204B, winter 2021, problem set 10, problem 4, p. 1,
  <https://kskedlaya.org/math204b-win21/ps10.pdf>.
-/

namespace MathlibExt.NumberTheory

open Filter Finset Real
open scoped Topology BigOperators

/-- **Integers whose first decimal digit is one.**
A natural number $n$ begins with one if it lies in a block $10^k\le n<2\cdot10^k$ for
some nonnegative integer $k$. This convention excludes zero.

Source: posed as an exercise in K. Kedlaya, Math 204B, winter 2021, problem set 10, problem 4, p. 1,
<https://kskedlaya.org/math204b-win21/ps10.pdf>. -/
public def beginsWithOne (n : ℕ) : Prop := ∃ k : ℕ, 10^k ≤ n ∧ n < 2*10^k

private lemma gap {i j : ℕ} (h : i < j) : 2*10^i ≤ 10^j := by
  calc 2*10^i ≤ 10^(i+1) := by rw [pow_succ]; omega
       _ ≤ _ := Nat.pow_le_pow_right (by decide) h
private noncomputable def cnt (n : ℕ) := by classical exact ((range n).filter beginsWithOne).card
private lemma counts (k : ℕ) : 9*cnt (10^k)+1 = 10^k ∧ cnt (2*10^k) = cnt (10^k)+10^k := by
  classical
  have a (j : ℕ) : (range (2*10^j)).filter beginsWithOne =
      ((range (10^j)).filter beginsWithOne) ∪ Ico (10^j) (2*10^j) := by
    ext n; simp only [mem_filter,mem_range,mem_union,mem_Ico]; constructor
    · rintro ⟨hn,h⟩; by_cases H : n < 10^j <;> simp_all
    · rintro (⟨hn,h⟩ | ⟨hl,hr⟩)
      · exact ⟨by omega,h⟩
      · exact ⟨hr,j,hl,hr⟩
  have b (j : ℕ) : (range (10^(j+1))).filter beginsWithOne =
      (range (2*10^j)).filter beginsWithOne := by
    ext n; simp only [mem_filter,mem_range]; constructor
    · rintro ⟨hn,k,hk,hk'⟩; have hkj : k ≤ j := by
        by_contra! H; have := Nat.pow_le_pow_right (n := 10) (by decide) H; omega
      exact ⟨hk'.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hkj)),k,hk,hk'⟩
    · rintro ⟨hn,h⟩; exact ⟨hn.trans_le (gap (Nat.lt_succ_self _)),h⟩
  have eq (j : ℕ) : cnt (2*10^j) = cnt (10^j)+10^j := by
    unfold cnt; rw [a,card_union_of_disjoint (by
      refine Finset.disjoint_left.mpr fun n h h' ↦ ?_
      exact (mem_range.mp (mem_filter.mp h).1).not_ge (mem_Ico.mp h').1),Nat.card_Ico]; omega
  refine ⟨?_,eq k⟩; induction k with
  | zero => simp [cnt,beginsWithOne]
  | succ k ih =>
    have h : cnt (10^(k+1)) = cnt (2*10^k) := congrArg card (b k)
    rw [h,eq,pow_succ]; omega

open scoped Classical in
/-- **First decimal digit one has no natural density.**
Let $A(N)$ be the number of positive integers below $N$ beginning with decimal digit one.
The proportions $A(N)/N$ tend to $1/9$ at $N=10^k$ and to $5/9$ at $N=2\cdot10^k$ as
$k$ tends to infinity. Consequently the unrestricted proportions do not converge.

Source: posed as an exercise in K. Kedlaya, Math 204B, winter 2021, problem set 10, problem 4(a),
p. 1,
<https://kskedlaya.org/math204b-win21/ps10.pdf>. The two limits are derived here. -/
public theorem beginsWithOne_no_natural_density :
    let A := fun n : ℕ ↦ (((range n).filter beginsWithOne).card : ℝ)/n
    Tendsto (fun k : ℕ ↦ A (10^k)) atTop (𝓝 (1/9)) ∧
    Tendsto (fun k : ℕ ↦ A (2*10^k)) atTop (𝓝 (5/9)) ∧ ¬∃ d, Tendsto A atTop (𝓝 d) := by
  intro A
  have ht : Tendsto (fun k : ℕ ↦ ((10:ℝ)^k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h (k : ℕ) : 9*(cnt (10^k):ℝ)+1 = (10:ℝ)^k := by exact_mod_cast (counts k).1
  have h1 : Tendsto (fun k : ℕ ↦ A (10^k)) atTop (𝓝 (1/9)) := by
    convert ((tendsto_const_nhds (x := (1:ℝ))).sub ht).div_const 9 using 1
    · funext k; change (cnt _ : ℝ)/_ = _; push_cast; field_simp; linarith [h k]
    · norm_num
  have h2 : Tendsto (fun k : ℕ ↦ A (2*10^k)) atTop (𝓝 (5/9)) := by
    convert ((tendsto_const_nhds (x := (10:ℝ))).sub ht).div_const 18 using 1
    · funext k; change (cnt _ : ℝ)/_ = _; rw [(counts k).2]; push_cast; field_simp; linarith [h k]
    · norm_num
  refine ⟨h1,h2,?_⟩; rintro ⟨d,hd⟩
  have ht' : Tendsto (fun k : ℕ ↦ 10^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have H := tendsto_nhds_unique h1 (hd.comp ht')
  have J := tendsto_nhds_unique h2 (hd.comp (tendsto_atTop_mono
    (fun k ↦ by omega : ∀ k : ℕ,10^k ≤ 2*10^k) ht'))
  linarith

private noncomputable def block (s : ℝ) (k : ℕ) := ∑ n ∈ Ico (10^k : ℕ) (2*10^k), (n:ℝ)^(-s)
private noncomputable def lead (s : ℝ) := (1-(2:ℝ)^(1-s))/(s-1)
private noncomputable def ratio (s : ℝ) := (10:ℝ)^(1-s)
private lemma bracket {s : ℝ} (hs : 1 < s) (k : ℕ) :
    lead s*(ratio s)^k ≤ block s k ∧ block s k ≤ lead s*(ratio s)^k+(1/10:ℝ)^k := by
  let a : ℕ := 10^k; let b := 2*a
  have ha : 0 < (a:ℝ) := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [b]; omega
  let f := fun x : ℝ ↦ x^(-s)
  have mono : AntitoneOn f (Set.Icc (a:ℝ) b) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (ha.trans_le hx.1) hxy (by linarith)
  have hi : (∫ x in (a:ℝ)..b, f x) = lead s*(ratio s)^k := by
    rw [intervalIntegral.integral_congr (f := f) (g := fun x : ℝ ↦ x^(-s)) (fun _ _ ↦ rfl),
      integral_rpow (Or.inr ⟨by linarith,by
        rw [Set.uIcc_of_le (by exact_mod_cast hab)]; simp [ha.not_ge]⟩)]
    dsimp [b,lead,ratio,a]; push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),Real.rpow_mul_natCast (by norm_num)]
    rw [show -s+1 = 1-s by ring]; field_simp [show 1-s ≠ 0 by linarith]; ring
  have lo := mono.integral_le_sum_Ico hab; have up := mono.sum_le_integral_Ico hab
  rw [hi] at lo up
  refine ⟨lo,?_⟩
  have adj := Finset.sum_Ico_sub (fun n : ℕ ↦ f n) hab
  rw [Finset.sum_sub_distrib] at adj
  have he : f a ≤ (1/10:ℝ)^k := by
    dsimp [f,a]; push_cast
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
    apply pow_le_pow_left₀ (by positivity); rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hnn : 0 ≤ f b := Real.rpow_nonneg (by positivity) _
  change (∑ n ∈ Ico a b, f n) ≤ _; linarith

private abbrev marked := {n : ℕ // beginsWithOne n}
private abbrev strip (k : ℕ) := ↥(Ico (10^k : ℕ) (2*10^k))
private noncomputable def reindex : (Σ k : ℕ, strip k) ≃ marked :=
  Equiv.ofBijective (fun t ↦ ⟨t.2.val,t.1,(Finset.mem_Ico.mp t.2.property)⟩) ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ h; have e : x.val = y.val := congrArg Subtype.val h
    have hx := mem_Ico.mp x.property; have hy := mem_Ico.mp y.property
    have ij : i = j := by rcases lt_trichotomy i j with H | H | H
                          · have := gap H; omega
                          · exact H
                          · have := gap H; omega
    subst j; exact congrArg (Sigma.mk i) (Subtype.ext e),by
    intro n; obtain ⟨k,h⟩ := n.property; exact ⟨⟨k,n.val,mem_Ico.mpr h⟩,rfl⟩⟩
private noncomputable def total (s : ℝ) := ∑' n : marked, (n.val:ℝ)^(-s)
private lemma grouped {s : ℝ} (hs : 1 < s) : total s = ∑' k, block s k := by
  let f := fun n : marked ↦ (n.val:ℝ)^(-s)
  have hf : Summable f := (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).subtype _
  have H := (reindex.summable_iff.mpr hf).tsum_sigma
  change ∑' n, f n = _
  rw [← reindex.tsum_eq f]; exact H.trans (tsum_congr fun k ↦
    Finset.tsum_subtype (Ico (10^k : ℕ) (2*10^k)) (fun n : ℕ ↦ (n:ℝ)^(-s)))

private noncomputable def mainTerm (s : ℝ) := (1-(2:ℝ)^(1-s))/(1-ratio s)
private lemma bounded {s : ℝ} (hs : 1 < s) :
    mainTerm s ≤ (s-1)*total s ∧ (s-1)*total s ≤ mainTerm s + (s-1)*(10/9) := by
  have r0 : 0 ≤ ratio s := Real.rpow_nonneg (by norm_num) _
  have r1 : ratio s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hA := (hasSum_geometric_of_lt_one r0 r1).mul_left (lead s)
  have hB := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/10:ℝ)) (by norm_num)
  have hC := hA.add hB
  have hb : Summable (block s) := Summable.of_nonneg_of_le (fun k ↦ by unfold block; positivity)
    (fun k ↦ (bracket hs k).2) hC.summable
  have hL := hA.summable.tsum_le_tsum (fun k ↦ (bracket hs k).1) hb
  have hU := hb.tsum_le_tsum (fun k ↦ (bracket hs k).2) hC.summable
  rw [hA.tsum_eq] at hL; rw [hC.tsum_eq] at hU
  rw [grouped hs]
  have he : (s-1)*(lead s*(1-ratio s)⁻¹) = mainTerm s := by
    dsimp [lead,mainTerm]; field_simp [show s-1 ≠ 0 by linarith]
  refine ⟨he ▸ mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ s-1),?_⟩
  have := mul_le_mul_of_nonneg_left hU (by linarith : 0 ≤ s-1)
  rw [mul_add,he] at this; convert this using 1; norm_num

private lemma speed (a : ℝ) (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ (1-a^(1-s))/(s-1)) (𝓝[>] 1) (𝓝 (Real.log a)) := by
  have hd := ((hasDerivAt_const (x := (1:ℝ)) 1).sub
    (((hasDerivAt_const (x := (1:ℝ)) 1).sub (hasDerivAt_id (1:ℝ))).const_rpow ha))
  have ht := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 1)
  have hh : (slope ((fun x : ℝ ↦ 1) - (fun x : ℝ ↦ a^(1-x))) 1) =
      (fun s : ℝ ↦ (1-a^(1-s))/(s-1)) := by funext x; simp [slope_def_field]
  simpa [hh] using ht

/-- **Dirichlet density of the integers beginning with one.**
For real $s>1$, sum $n^{-s}$ over positive integers $n$ whose first decimal digit is one,
and divide by the sum over all positive integers. As $s$ decreases to one the quotient tends
to $\log(2)/\log(10)$.

Source: posed as an exercise in K. Kedlaya, Math 204B, winter 2021, problem set 10, problem 4(b),
p. 1,
<https://kskedlaya.org/math204b-win21/ps10.pdf>. The limit is derived here. -/
public theorem beginsWithOne_dirichlet_density :
    Tendsto (fun s : ℝ ↦ (∑' n : {n : ℕ // beginsWithOne n}, (n.val:ℝ)^(-s)) /
      ∑' n : ℕ, 1/(n:ℝ)^s) (𝓝[>] 1) (𝓝 (Real.log 2 / Real.log 10)) := by
  have hm : Tendsto mainTerm (𝓝[>] 1) (𝓝 (Real.log 2 / Real.log 10)) := by
    have hlog : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    apply ((speed 2 (by norm_num)).div (speed 10 (by norm_num)) hlog).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    dsimp [mainTerm,ratio]; rw [div_div_div_cancel_right₀ (sub_ne_zero.mpr (ne_of_gt hs))]
  have he : Tendsto (fun s : ℝ ↦ (s-1)*(10/9:ℝ)) (𝓝[>] 1) (𝓝 0) := by
    have H : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (H.sub (tendsto_const_nhds (x := (1:ℝ)))).mul_const (10/9:ℝ)
  have hl : Tendsto (fun s : ℝ ↦ (s-1)*total s) (𝓝[>] 1) (𝓝 (Real.log 2 / Real.log 10)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hm (by simpa using hm.add he)
    · filter_upwards [self_mem_nhdsWithin] with s hs using (bounded hs).1
    · filter_upwards [self_mem_nhdsWithin] with s hs using (bounded hs).2
  have h := hl.div tendsto_sub_mul_tsum_nat_rpow one_ne_zero
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change (s-1)*total s / ((s-1)*_) = total s / _
  exact mul_div_mul_left _ _ (sub_ne_zero.mpr (ne_of_gt hs))

end MathlibExt.NumberTheory
