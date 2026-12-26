/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Two periodic regularizers for the Riemann zeta function

## References

* J. S. Milne, *Class Field Theory*, VI, proof of Lemma 2.3.
-/

namespace Complex
open Finset Filter Set
open scoped Topology Real
private abbrev U := {s : ℂ | 0 < s.re}
private noncomputable abbrev f (n : ℕ) (s : ℂ) := ((n + 1 : ℕ) : ℂ) ^ (-s)
private noncomputable abbrev A (b n : ℕ) : ℂ := (n % b : ℕ)
private noncomputable abbrev F (b n : ℕ) (s : ℂ) := ∑ k ∈ range n,
  (if b ∣ k + 1 then 1 - (b : ℂ) else 1) * f k s
private noncomputable abbrev step (b n : ℕ) (s : ℂ) := A b (n + 1) * (f n s - f (n + 1) s)
private noncomputable abbrev Z (b : ℕ) (s : ℂ) := ∑' n, step b n s
private noncomputable abbrev D (b : ℕ) (s : ℂ) := 1 - (b : ℂ) ^ (1 - s)

private lemma abel {b : ℕ} (hb : b = 2 ∨ b = 3) (n : ℕ) (s : ℂ) :
    F b n s = ∑ i ∈ range n, step b i s + A b n * f n s := by
  induction n with
  | zero => simp [F,A]
  | succ n ih =>
    rw [show F b (n + 1) s = F b n s + _ from sum_range_succ ..,ih,sum_range_succ]
    have e : (if b ∣ n + 1 then 1 - (b : ℂ) else 1) = A b (n + 1) - A b n := by
      dsimp only [A]; split_ifs with h
      · have h1 : (n + 1) % b = 0 := Nat.mod_eq_zero_of_dvd h
        have h2 : n % b + 1 = b := by rcases hb with rfl|rfl <;> omega
        have h3 := congrArg (Nat.cast (R := ℂ)) h2; push_cast at h3
        rw [h1,Nat.cast_zero]; linear_combination h3
      · have h1 : (n + 1) % b = n % b + 1 := by rcases hb with rfl|rfl <;> omega
        rw [h1]; push_cast; ring
    rw [e]; unfold step; ring

private lemma bound (x : ℝ) (hx : 1 ≤ x) (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : a ≤ s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-a - 1) := by
  let v := fun y : ℝ => (y : ℂ) ^ (-s)
  let v' := fun y : ℝ => (-s) * (y : ℂ) ^ (-s - 1)
  have neq : -s ≠ 0 := neg_ne_zero.mpr (fun e => by rw [e] at hs; simpa using ha.not_ge hs)
  have df (y) (hy : y ∈ Icc x (x + 1)) : HasDerivWithinAt v (v' y) (Icc x (x + 1)) y :=
    (hasDerivAt_ofReal_cpow_const (by linarith [hy.1]) neq).hasDerivWithinAt
  have bd (y) (hy : y ∈ Ico x (x + 1)) : ‖v' y‖ ≤ ‖s‖ * x ^ (-a - 1) := by
    dsimp only [v']; rw [norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1])]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc _ ≤ y ^ (-a - 1) := Real.rpow_le_rpow_of_exponent_le (hx.trans hy.1) (by simp; linarith)
         _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by linarith)
  have e := norm_image_sub_le_of_norm_deriv_le_segment' df bd (x + 1) ⟨by linarith,le_rfl⟩
  simpa [v,norm_sub_rev] using e

private lemma loc {b : ℕ} (hb : b = 2 ∨ b = 3) : TendstoLocallyUniformlyOn (F b) (Z b) atTop U := by
  have bpos : 0 < b := by omega
  have coeff (n) : ‖A b n‖ ≤ b := by
    simpa [A] using (show ((n % b : ℕ) : ℝ) ≤ b by exact_mod_cast (Nat.mod_lt n bpos).le)
  rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε z hz
  let a := z.re / 2; let M := ‖z‖+1
  have za : a < z.re := by dsimp [a]; change 0 < z.re at hz; linarith
  have ha : 0 < a := half_pos hz
  let S := {s : ℂ | a < s.re ∧ ‖s‖ < M}
  have op : IsOpen S :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  refine ⟨S,mem_nhdsWithin_of_mem_nhds (op.mem_nhds ⟨za,by dsimp [M]; linarith⟩),?_⟩
  let v := fun n : ℕ => (b : ℝ) * M * ((n + 1 : ℕ) : ℝ) ^ (-a - 1)
  have vs : Summable v := ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (show -a - 1 < -1 by linarith))).mul_left _
  have uniform := tendstoUniformlyOn_tsum_nat (f := step b) (s := S) vs (fun n s hs => by
    rw [step,norm_mul]
    have e :=  bound ((n + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.le_add_left 1 n) a ha s hs.1.le
    have e' : ‖f n s - f (n + 1) s‖ ≤ ‖s‖*((n + 1 : ℕ) : ℝ) ^ (-a - 1) := by
      simpa only [f,Nat.cast_add,Nat.cast_one,ofReal_add,ofReal_natCast,ofReal_one] using e
    exact (mul_le_mul (coeff _) e' (norm_nonneg _) (Nat.cast_nonneg _)).trans (by
      dsimp only [v]; rw [mul_assoc]; gcongr; exact hs.2.le))
  have lim : Tendsto (fun n : ℕ => (b : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (b : ℝ)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp uniform) (ε / 2) (half_pos hε),
    lim.eventually_lt_const (half_pos hε)] with n h1 h2 s hs
  rw [abel hb,dist_eq_norm]; have B : ‖A b n * f n s‖ ≤ (b : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-a) := by
    rw [norm_mul]; apply mul_le_mul (coeff _) _ (norm_nonneg _) (Nat.cast_nonneg _)
    rw [f,show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
      norm_cpow_eq_rpow_re_of_pos (by positivity),neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 n)
      (by linarith [hs.1])
  have H := h1 s hs; rw [dist_eq_norm] at H
  rw [←sub_sub]; linarith [norm_sub_le (Z b s - ∑ i ∈ range n, step b i s) (A b n * f n s)]

private lemma absRegion {b : ℕ} (hb : b = 2 ∨ b = 3) {s : ℂ} (hs : 1 < s.re) :
    Z b s = D b s * riemannZeta s := by
  have hp : 0 < b := by omega
  have summ := LSeriesHasSum_one hs
  have sum : HasSum (fun n : ℕ => f n s) (riemannZeta s) := by
    have := (hasSum_nat_add_iff' 1).mpr summ; simpa [f,LSeries.term,one_div,cpow_neg] using this
  let S := fun n : ℕ => ∑ k ∈ range n, f k s
  have iden (n : ℕ) : F b (b * n) s = S (b * n) - (b : ℂ) * (b : ℂ) ^ (-s) * S n := by
    induction n with
    | zero => simp [S,F]
    | succ n ih =>
      rw [Nat.mul_succ]; dsimp only [S,F] at ih ⊢
      have last : f (b * n + (b - 1)) s = (b : ℂ) ^ (-s)* f n s := by
        rw [f,f,←natCast_mul_natCast_cpow,←Nat.cast_mul]
        congr 2; rw [Nat.mul_add,Nat.mul_one]; omega
      rcases hb with rfl|rfl
      · have r1 : ¬2 ∣ 2 * n + 1 := by omega
        have r2 : 2 ∣ 2 * n + 1 + 1 := by omega
        simp only [sum_range_succ, r1, r2, ite_true, ite_false, one_mul, ih]
        simp only [Nat.reduceSub] at last; rw [last]; ring
      · have r1 : ¬3 ∣ 3 * n + 1 := by omega
        have r2 : ¬3 ∣ 3 * n + 1 + 1 := by omega
        have r3 : 3 ∣ 3 * n + 1 + 1 + 1 := by omega
        simp only [sum_range_succ, r1, r2, r3, ite_true, ite_false, one_mul, ih]
        simp only [Nat.reduceSub] at last; rw [last]; ring
  have t := sum.tendsto_sum_nat
  have bt : Tendsto (fun n : ℕ => b * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hp) tendsto_id
  have one := ((loc hb).tendsto_at (show s ∈ U by exact lt_trans zero_lt_one hs)).comp bt
  have two := ((t.comp bt).sub (t.const_mul ((b : ℂ) * (b : ℂ) ^ (-s))))
  have eq : Z b s = riemannZeta s - (b : ℂ) * (b : ℂ) ^ (-s) * riemannZeta s :=
    tendsto_nhds_unique one (two.congr' (Eventually.of_forall fun n => (iden n).symm))
  rw [eq,D,sub_mul,one_mul]; congr 2
  rw [sub_eq_add_neg,cpow_add _ _ (by exact_mod_cast hp.ne'),cpow_one]

private lemma continuation {b : ℕ} (hb : b = 2 ∨ b = 3) :
    EqOn (Z b) (Function.update (fun s => D b s * riemannZeta s) 1 (Real.log b)) U := by
  classical
  have b0 : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  let G := Function.update (fun s => D b s * riemannZeta s) 1 (Real.log b)
  have op : IsOpen U := isOpen_lt continuous_const continuous_re
  have df : DifferentiableOn ℂ (Z b) U := (loc hb).differentiableOn (by
    filter_upwards with n; unfold F f; fun_prop (disch := positivity)) op
  have dg (s : ℂ) (h : s ≠ 1) : DifferentiableAt ℂ G s := by
    apply DifferentiableAt.congr_of_eventuallyEq (f := fun s => D b s * riemannZeta s)
    · have d : DifferentiableAt ℂ (D b) s := by unfold D; fun_prop (disch := aesop)
      exact d.mul (differentiableAt_riemannZeta h)
    · filter_upwards [isOpen_ne.mem_nhds h] with t ht using Function.update_of_ne ht ..
  have deriv : HasDerivAt (D b) (Real.log b) 1 := by
    have h := ((((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id 1)).const_cpow
      (Or.inl b0))).const_sub (1 : ℂ)
    simpa [D,←Complex.ofReal_log (Nat.cast_nonneg b)] using h
  have c1 : ContinuousAt G 1 := by
    apply continuousAt_update_same.mpr; have lim := deriv.tendsto_slope.mul riemannZeta_residue_one
    rw [mul_one] at lim; apply lim.congr'; filter_upwards [self_mem_nhdsWithin] with s hs
    have h : s ≠ 1 := hs
    rw [slope_def_field,show D b 1 = 0 by simp [D],sub_zero]; field_simp [sub_ne_zero.mpr h]
  have an : AnalyticOnNhd ℂ G U := (show DifferentiableOn ℂ G U by
    intro s _; by_cases h : s = 1
    · subst s; exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (by
        filter_upwards [self_mem_nhdsWithin] with z hz using dg z hz)
        c1).differentiableAt.differentiableWithinAt
    · exact (dg s h).differentiableWithinAt).analyticOnNhd op
  apply (df.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq an
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num [U])
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show 1 < (2 : ℂ).re by norm_num)] with s hs
  have h : s ≠ 1 := by rintro rfl; simp at hs
  dsimp only [G]; rw [Function.update_of_ne h]; exact absRegion hb hs

private lemma independent (s : ℂ) (u : D 2 s = 0) (v : D 3 s = 0) : s = 1 := by
  have logs (n : ℕ) (hn : 0 < n) (e : D n s = 0) :
      ∃ j : ℤ, (Real.log n : ℂ) * (1 - s) = j * (2 * π * I) := by
    unfold D at e; have eq := (sub_eq_zero.mp e).symm
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne')] at eq
    simpa only [ofReal_log (Nat.cast_nonneg n),ofReal_natCast] using exp_eq_one_iff.mp eq
  obtain ⟨i,hi⟩ := logs 2 (by decide) u; obtain ⟨j,hj⟩ := logs 3 (by decide) v
  have eq : (j : ℝ) * Real.log 2 = (i : ℝ) * Real.log 3 := by
    apply ofReal_injective; push_cast
    apply mul_left_cancel₀ two_pi_I_ne_zero
    linear_combination (Real.log (3 : ℕ) : ℂ) * hi - (Real.log (2 : ℕ) : ℂ) * hj
  have eR : (2 : ℝ) ^ j = (3 : ℝ) ^ i := Real.log_injOn_pos
    (show 0 < (2 : ℝ) ^ j by positivity) (show 0 < (3 : ℝ) ^ i by positivity)
    (by simpa only [Real.log_zpow] using eq)
  have eQ : (2:ℚ) ^ j = (3:ℚ) ^ i := by apply Rat.cast_injective (α := ℝ); simpa using eR
  have ep := congrArg (padicValRat 2) eQ
  have val3 : padicValRat 2 (3:ℚ) = 0 := by
    change padicValRat 2 ((3 : ℕ):ℚ) = 0
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)]; rfl
  rw [padicValRat.zpow,padicValRat.zpow,
    show padicValRat 2 (2:ℚ) = 1 from padicValRat.self (by decide),
    val3,mul_one,mul_zero] at ep
  rw [ep,Int.cast_zero,zero_mul] at hj
  have nz : (Real.log (3 : ℕ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left nz)).symm

/-- **The base-two and base-three zeta regularizers have only one common exceptional point.**
For $b=2,3$, the Dirichlet series with coefficient $1-b$ at multiples of $b$ and $1$ elsewhere
converges locally uniformly on $\operatorname{Re}s>0$ to a holomorphic function equal to
$(1-b^{1-s})\zeta(s)$ for $s\ne1$, with value $\log b$ at $s=1$. The two factors $1-2^{1-s}$ and
$1-3^{1-s}$ vanish simultaneously only at $s=1$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
version 4.03, VI, proof of Lemma 2.3, pp. 186–187. For $b=2$ the value $\log 2$ at $s=1$ is
the classical sum of the alternating harmonic series (the Newton–Mercator series at $x=1$).
For $b=3$ the value $\log 3$ is derived here from the simple pole of $\zeta$ at $1$ with
residue $1$ (Lemma 2.4, p. 187) and the derivative of $1-3^{1-s}$ at $s=1$. -/
public theorem zeta_two_regularizers_common_pole :
    (∀ b : ℕ, b = 2 ∨ b = 3 → ∃ g : ℂ → ℂ,
      TendstoLocallyUniformlyOn (fun N s => ∑ i ∈ Finset.range N,
        (if b ∣ i + 1 then 1 - (b : ℂ) else 1) * ((i + 1 : ℕ) : ℂ) ^ (-s))
        g atTop {s : ℂ | 0 < s.re} ∧ DifferentiableOn ℂ g {s : ℂ | 0 < s.re} ∧
        (∀ s : ℂ, 0 < s.re → s ≠ 1 → g s = (1 - (b : ℂ) ^ (1 - s)) * riemannZeta s) ∧
        g 1 = Real.log b) ∧
      ∀ s : ℂ, (1 - (2 : ℂ) ^ (1 - s) = 0 ∧ 1 - (3 : ℂ) ^ (1 - s) = 0) ↔ s = 1 := by
  refine ⟨?_,fun s => ⟨fun h => independent s h.1 h.2,by rintro rfl; simp⟩⟩
  intro b hb; have h := continuation hb; refine ⟨Z b,loc hb,?_,?_,?_⟩
  · apply (loc hb).differentiableOn _ (isOpen_lt continuous_const continuous_re)
    filter_upwards with n; unfold F f; fun_prop (disch := positivity)
  · intro s hs hn; simpa [Function.update_of_ne hn,D] using h hs
  · simpa using h (show (1 : ℂ) ∈ U by norm_num [U])
end Complex
