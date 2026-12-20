/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrum
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The silver Lagrange value and strict endpoint sharpness

## References

* E. B. Burger et al., [*On a quantitative refinement of the Lagrange spectrum*](https://afolsom.people.amherst.edu/AFolsomLagrange02.pdf),
  §1, pp. 55–56.
-/

namespace MetaMathlibExt

section Silver

open Filter Topology

private noncomputable def cq (ξ : ℝ) : ℕ → ℝ :=
  fun k => (fun x : ℝ => (Int.fract x)⁻¹)^[k] ξ

private theorem irr_fract (y : ℝ) (hy : Irrational y) : Irrational (Int.fract y) := by
  unfold Irrational
  intro hmem
  obtain ⟨q, hq⟩ := hmem
  apply hy
  exact ⟨(⌊y⌋ : ℚ) + q, by
    push_cast
    rw [hq]
    exact Int.floor_add_fract y⟩

private theorem cq_irr {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) : Irrational (cq ξ k) := by
  induction k with
  | zero => exact hξ
  | succ k ih =>
    have hstep : cq ξ (k + 1) = (Int.fract (cq ξ k))⁻¹ := by
      simp [cq, Function.iterate_succ_apply']
    rw [hstep]
    exact (irr_fract _ ih).inv

private theorem fract_cq_ne {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    Int.fract (cq ξ k) ≠ 0 := by
  intro h0
  apply (cq_irr hξ k)
  exact ⟨(⌊cq ξ k⌋ : ℚ), by
    push_cast
    have h1 := Int.floor_add_fract (cq ξ k)
    rw [h0, add_zero] at h1
    exact h1⟩

private noncomputable def revFn (a : ℕ → ℤ) : ℕ → ℝ := fun k =>
  ((List.range (k - 1)).reverse.map (fun i => a (i + 1))).foldr
    (fun b acc => 1 / ((b : ℝ) + acc)) 0

private theorem revFn_one (a : ℕ → ℤ) : revFn a 1 = 0 := rfl

private theorem revFn_succ {a : ℕ → ℤ} (k : ℕ) :
    revFn a (k + 2) = 1 / ((a (k + 1) : ℝ) + revFn a (k + 1)) := by
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 1 - 1 = k := by omega
  simp only [revFn, e1, e2, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.cons_append, List.nil_append, List.map_cons]
  rfl

private theorem cq_gt_one {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ} (hk : 1 ≤ k) :
    1 < cq ξ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hstep : cq ξ (k + 1) = (Int.fract (cq ξ k))⁻¹ := by
    simp [cq, Function.iterate_succ_apply']
  rw [hstep]
  have h0 : 0 < Int.fract (cq ξ k) :=
    lt_of_le_of_ne' (Int.fract_nonneg _) (fract_cq_ne hξ k)
  have h1 : Int.fract (cq ξ k) < 1 := Int.fract_lt_one _
  exact one_lt_inv_iff₀.mpr ⟨h0, h1⟩

private theorem floor_cq_ge_one {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ ⌊cq ξ k⌋ := by
  rw [Int.le_floor]
  simpa using (cq_gt_one hξ hk).le

private theorem rev_nonneg {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    0 ≤ revFn (fun i => ⌊cq ξ i⌋) k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [revFn_succ k]
    have ha : (1 : ℝ) ≤ ((⌊cq ξ (k + 1)⌋ : ℤ) : ℝ) := by
      exact_mod_cast floor_cq_ge_one hξ (by omega : 1 ≤ k + 1)
    exact one_div_nonneg.mpr (by linarith)

private theorem cut_eq {ξ : ℝ} (k : ℕ) :
    (⌊cq ξ k⌋ : ℝ) + revFn (fun i => ⌊cq ξ i⌋) k + Int.fract (cq ξ k) =
      cq ξ k + revFn (fun i => ⌊cq ξ i⌋) k := by
  linear_combination Int.floor_add_fract (cq ξ k)

private theorem tendsto_convergent {ξ : ℝ} (hξ : Irrational ξ) :
    Filter.Tendsto (fun k : ℕ => ((ξ.convergent k : ℚ) : ℝ)) Filter.atTop (𝓝[≠] ξ) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (GenContFract.of_convergence ξ).congr (Real.convs_eq_convergent ξ)
  · exact Filter.Eventually.of_forall fun k heq => hξ ⟨ξ.convergent k, heq⟩

private noncomputable def quality (ξ : ℝ) (q : ℚ) : ℝ :=
  1 / ((q.den : ℝ) ^ 2 * |(q : ℝ) - ξ|)

private theorem lt_quality_iff {ξ c : ℝ} (hξ : Irrational ξ) (hc : 0 < c) (q : ℚ) :
    c < quality ξ q ↔ |ξ - q| < 1 / (c * (q.den : ℝ) ^ 2) := by
  have hdist := abs_pos.mpr (sub_ne_zero.mpr (hξ.ne_rat q))
  rw [quality, abs_sub_comm (q : ℝ), lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  ring_nf

private theorem quality_convergent {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    quality ξ (ξ.convergent k) =
      (⌊cq ξ (k + 1)⌋ : ℝ) + revFn (fun i => ⌊cq ξ i⌋) (k + 1) + Int.fract (cq ξ (k + 1)) := by
  have h := (convergent_quality_and_lagrange_limsup ξ hξ).1 (k + 1) (by omega)
  change (-1 : ℝ) ^ (k + 1) / (((ξ.convergent (k + 1 - 1)).den : ℝ) ^ 2 *
    ((ξ.convergent (k + 1 - 1) : ℝ) - ξ)) = (⌊cq ξ (k + 1)⌋ : ℝ) +
      revFn (fun i ↦ ⌊cq ξ i⌋) (k + 1) + Int.fract (cq ξ (k + 1)) at h
  rw [Nat.add_sub_cancel] at h
  have hpos : 0 < (⌊cq ξ (k + 1)⌋ : ℝ) + revFn (fun i => ⌊cq ξ i⌋) (k + 1) +
      Int.fract (cq ξ (k + 1)) := by
    have h1 : 1 < cq ξ (k + 1) := cq_gt_one hξ (by omega)
    have h2 := rev_nonneg hξ (k + 1)
    rw [cut_eq]
    linarith [h1, h2]
  have hdenpos : 0 < ((ξ.convergent k).den : ℝ) := by exact_mod_cast (ξ.convergent k).pos
  rw [quality, ← abs_of_pos hpos, ← h, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_mul,
    abs_of_pos (pow_pos hdenpos 2)]

-- The public limsup formula indexes cuts starting at zero, and convergent k uses cut k+1.
private theorem limsup_quality_convergent {x : ℝ} (hx : Irrational x) :
    nLagrangeApproximability 1 x = limsup (fun k ↦ (quality x (x.convergent k) : EReal)) atTop := by
  let cut (k : ℕ) := (⌊cq x k⌋ : ℝ) + revFn (fun i ↦ ⌊cq x i⌋) k + Int.fract (cq x k)
  have h : nLagrangeApproximability 1 x = limsup (fun k ↦ (cut k : EReal)) atTop :=
    (convergent_quality_and_lagrange_limsup x hx).2
  rw [h, ← limsup_nat_add (fun k ↦ (cut k : EReal)) 1]
  exact limsup_congr (.of_forall fun k ↦ congrArg Real.toEReal (quality_convergent hx k).symm)

private noncomputable abbrev R (x : ℝ) (k : ℕ) := revFn (fun i ↦ ⌊cq x i⌋) k
private noncomputable abbrev V (x : ℝ) (k : ℕ) := quality x (x.convergent k)

private lemma score_cut {x : ℝ} (hx : Irrational x) (k : ℕ) : V x k = cq x (k+1) + R x (k+1) :=
  (quality_convergent hx k).trans (cut_eq _)

private lemma infinite_of_freq {x c : ℝ} (hx : Irrational x) (hc : 0 < c)
    (h : ∃ᶠ k : ℕ in atTop, c < V x k) :
    {r : ℚ | |x-r| < 1/(c*(r.den:ℝ)^2)}.Infinite := by
  intro hfin
  have ht := (tendsto_convergent hx).mono_right nhdsWithin_le_nhds
  have avoid : ∀ᶠ k : ℕ in atTop, ∀ q ∈ hfin.toFinset, (x.convergent k : ℝ) ≠ (q:ℝ) :=
    (eventually_all_finset _).mpr fun q _ ↦ ht.eventually_ne (hx.ne_rat q)
  obtain ⟨k,hk,hA⟩ := (h.and_eventually avoid).exists
  exact hA _ (hfin.mem_toFinset.mpr ((lt_quality_iff hx hc _).mp hk)) rfl

private lemma finite_of_eventual {x c : ℝ} (hx : Irrational x) (hc : 2 < c)
    (h : ∀ᶠ k : ℕ in atTop, V x k ≤ c) :
    {r : ℚ | |x-r| < 1/(c*(r.den:ℝ)^2)}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  apply ((Finset.range N).image x.convergent).finite_toSet.subset
  intro r hr
  have hs := (lt_quality_iff hx (by linarith : 0<c) r).mpr hr
  obtain ⟨j,rfl⟩ := Real.exists_rat_eq_convergent
    ((lt_quality_iff hx zero_lt_two _).mp (hc.trans hs))
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (lt_of_not_ge fun hj ↦ hs.not_ge (hN j hj)))

private noncomputable abbrev u : ℝ := Real.sqrt 2 - 1
private lemma silver_units : 0 < u ∧ u < 1 ∧ (2+u)*u=1 ∧ u⁻¹=2+u := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₀ := Real.sqrt_nonneg 2
  have hu : 0 < u := by dsimp [u]; nlinarith
  have hh : (2+u)*u=1 := by dsimp [u]; nlinarith
  exact ⟨hu,by dsimp [u]; nlinarith,hh,(inv_eq_iff_eq_inv).mpr (by field_simp; linarith)⟩

private lemma silver_tail (k : ℕ) : cq (Real.sqrt 2) (k+1) = 2+u := by
  obtain ⟨hu,hu',_,hi⟩ := silver_units
  induction k with
  | zero =>
    change (Int.fract (Real.sqrt 2))⁻¹ = _
    have hf : ⌊Real.sqrt 2⌋ = 1 := Int.floor_eq_iff.mpr (by
      constructor <;> dsimp [u] at hu hu' <;> norm_num)
    simpa only [Int.fract,hf,Int.cast_one] using hi
  | succ k ih =>
    rw [show cq (Real.sqrt 2) (k+1+1) = (Int.fract (cq (Real.sqrt 2) (k+1)))⁻¹ by
      simp [cq,Function.iterate_succ_apply'],ih,Int.fract,show ⌊2+u⌋ = 2 from
        Int.floor_eq_iff.mpr (by constructor <;> norm_num; linarith)]
    simpa using hi

private noncomputable abbrev v (k : ℕ) := R (Real.sqrt 2) (k+1)
private lemma vstep (k : ℕ) : v (k+1) = 1/(2+v k) := by
  rw [v,R,revFn_succ,silver_tail]
  have H : ⌊2+u⌋ = 2 := by
    apply Int.floor_eq_iff.mpr; constructor <;> norm_num
    linarith [silver_units.1,silver_units.2.1]
  rw [H]; norm_num

private lemma vcontract (k : ℕ) : |v (k+1)-u| ≤ (1/2)*|v k-u| := by
  have hv := rev_nonneg irrational_sqrt_two (k+1)
  change 0 ≤ v k at hv
  have hu := silver_units.1
  have hh := silver_units.2.2.1
  have hpos : 0 < 2 + v k := by linarith
  have HE : v (k+1)-u = (u-v k)*u/(2+v k) := by
    rw [vstep]; apply (eq_div_iff hpos.ne').mpr; field_simp; nlinarith
  rw [HE, abs_div, abs_mul, abs_of_pos hpos, abs_of_pos hu, abs_sub_comm u]
  apply (div_le_iff₀ hpos).mpr
  have := mul_le_mul_of_nonneg_left (show u ≤ (1/2)*(2+v k) by linarith [silver_units.2.1])
    (abs_nonneg (v k-u)); linarith

private lemma vlim : Tendsto v atTop (𝓝 u) := by
  have H (k : ℕ) : |v k-u| ≤ (1/2:ℝ)^k := by
    induction k with
    | zero =>
      change |0-u| ≤ 1; rw [zero_sub,abs_neg,abs_of_pos silver_units.1]; exact silver_units.2.1.le
    | succ k ih =>
      rw [pow_succ']; exact (vcontract k).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε; obtain ⟨N,hN⟩ := hlim ε hε; refine ⟨N,fun k hk ↦ ?_⟩
  rw [Real.dist_eq]; apply (H k).trans_lt
  simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^k)] using hN k hk

private lemma silver_sum : 2+u+u = Real.sqrt 8 := by
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  dsimp [u]; nlinarith [Real.sqrt_nonneg 2,Real.sqrt_nonneg 8]

private lemma silver_lim : Tendsto (V (Real.sqrt 2)) atTop (𝓝 (Real.sqrt 8)) := by
  rw [← silver_sum]
  exact (vlim.const_add (2+u)).congr fun k ↦ (by rw [score_cut irrational_sqrt_two,silver_tail])

private lemma silver_freq : ∃ᶠ k : ℕ in atTop, Real.sqrt 8 < V (Real.sqrt 2) k := by
  have swap (k : ℕ) : (v k < u → u < v (k+1)) ∧ (u < v k → v (k+1) < u) := by
    have h₀ := rev_nonneg irrational_sqrt_two (k+1); change 0 ≤ v k at h₀
    have hh := silver_units.2.2.1; have hu := silver_units.1
    rw [vstep]; constructor <;> intro h
    · apply (lt_div_iff₀ (by linarith)).mpr; nlinarith [mul_lt_mul_of_pos_left h hu]
    · apply (div_lt_iff₀ (by linarith)).mpr; nlinarith [mul_lt_mul_of_pos_left h hu]
  have low (j : ℕ) : v (2*j) < u := by
    induction j with
    | zero => exact silver_units.1
    | succ j ih => rw [show 2*(j+1)=2*j+1+1 by omega]; exact (swap _).2 ((swap _).1 ih)
  apply frequently_atTop.mpr; intro n; refine ⟨2*n+1,by omega,?_⟩
  rw [score_cut irrational_sqrt_two,silver_tail,← silver_sum]
  change 2+u+u < 2+u+v (2*n+1)
  linarith [(swap _).1 (low n)]

/-- **The silver Lagrange value.** The classical Lagrange value of $\sqrt{2}$ is $\sqrt{8}$.

Source: E. B. Burger et al., [*On a quantitative refinement of the Lagrange spectrum*](https://afolsom.people.amherst.edu/AFolsomLagrange02.pdf),
§1, (1.2) and its following paragraph, pp. 55–56; the representative there is $\sqrt2-1$. -/
public theorem lagrange_value_sqrt_two :
    nLagrangeApproximability 1 (Real.sqrt 2) = Real.sqrt 8 := by
  rw [limsup_quality_convergent irrational_sqrt_two]
  exact (EReal.tendsto_coe.mpr silver_lim).limsup_eq

/-- **Strict approximations at the silver constant, and sharpness.** Infinitely many reduced
rationals $p/q$ satisfy $|\sqrt2-p/q|<1/(\sqrt8 q^2)$, while for each $c>\sqrt8$ only finitely
many satisfy $|\sqrt2-p/q|<1/(c q^2)$.

Source: E. B. Burger et al., [*On a quantitative refinement of the Lagrange spectrum*](https://afolsom.people.amherst.edu/AFolsomLagrange02.pdf),
§1, pp. 55–56, (1.2) and the discussion of the second constant; the strict inequality for infinitely
many approximants is derived here from the alternation of the convergents. -/
public theorem silver_hurwitz_sharp :
    {r : ℚ | |Real.sqrt 2-r| < 1/(Real.sqrt 8*(r.den:ℝ)^2)}.Infinite ∧
      ∀ c : ℝ, Real.sqrt 8 < c → {r : ℚ | |Real.sqrt 2-r| < 1/(c*(r.den:ℝ)^2)}.Finite := by
  refine ⟨infinite_of_freq irrational_sqrt_two (by positivity) silver_freq,fun c hc ↦ ?_⟩
  exact finite_of_eventual irrational_sqrt_two
    ((by norm_num [Real.lt_sqrt] : (2:ℝ)<Real.sqrt 8).trans hc)
    ((silver_lim.eventually_lt_const hc).mono fun _ h ↦ h.le)

end Silver

end MetaMathlibExt
