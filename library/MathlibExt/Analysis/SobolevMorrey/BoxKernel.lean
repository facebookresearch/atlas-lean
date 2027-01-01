/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-! # Smooth averaging kernels with a pure derivative formula for the dyadic difference

Multiply a smooth step by `x^m / m!`. Its derivative of order `m+1` has integral one.
The primitive of the difference with the dilate is compactly supported because the
polynomial tails cancel. In several variables we change one factor at a time.
-/

namespace MathlibExt.Analysis.BoxKernel

open MeasureTheory Set Filter Topology Finset
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)

noncomputable section

private def ramp (m : ℕ) (a b x : ℝ) : ℝ :=
  (m.factorial : ℝ)⁻¹ * x ^ m * Real.smoothTransition ((x - a) / (b - a))

private lemma ramp_smooth (m : ℕ) (a b : ℝ) : ContDiff ℝ ∞ (ramp m a b) := by
  exact (contDiff_const.mul (contDiff_id.pow m)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

private lemma smooth_iter {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private lemma ramp_left (m : ℕ) {a b x : ℝ} (hab : a < b) (hx : x < a) (j : ℕ) :
    iteratedDeriv j (ramp m a b) x = 0 := by
  have h : ramp m a b =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [ramp, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (sub_nonneg.mpr hab.le)), mul_zero]
  rw [h.iteratedDeriv_eq j, iteratedDeriv_const]
  simp

private lemma ramp_right (m : ℕ) {a b x : ℝ} (hab : a < b) (hx : b < x) (j : ℕ) :
    iteratedDeriv j (ramp m a b) x =
      (m.factorial : ℝ)⁻¹ * (m.descFactorial j * x ^ (m - j)) := by
  have h : ramp m a b =ᶠ[𝓝 x] fun y => (m.factorial : ℝ)⁻¹ * y ^ m := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [ramp, Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hab)).mpr (by linarith : b - a ≤ y - a)), mul_one]
  rw [h.iteratedDeriv_eq j, iteratedDeriv_const_mul_field _ (fun y : ℝ => y ^ m),
    iteratedDeriv_pow]

private lemma ramp_integral (m : ℕ) {a b : ℝ} (hab : a < b) :
    ∫ x, iteratedDeriv (m + 1) (ramp m a b) x = 1 := by
  have h := smooth_iter (ramp_smooth m a b) m
  have hzero (x : ℝ) (hx : x ∉ Ioc (a - 1) (b + 1)) :
      iteratedDeriv (m + 1) (ramp m a b) x = 0 := by
    by_cases hxa : x < a
    · exact ramp_left m hab hxa _
    have hxb : b < x := lt_of_not_ge fun hle => hx ⟨by linarith, by linarith⟩
    rw [ramp_right m hab hxb, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self _)]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← intervalIntegral.integral_of_le (by linarith : a - 1 ≤ b + 1), iteratedDeriv_succ,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => h.differentiable (by simp) x)
      ((h.continuous_deriv (by simp)).intervalIntegrable _ _),
    ramp_left m hab (by linarith : a - 1 < a), ramp_right m hab (by linarith : b < b + 1),
    Nat.descFactorial_self]
  simp [Nat.factorial_ne_zero]

private lemma factor (k : ℕ) (hk : 0 < k) {a b : ℝ} (hab : a < b) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (∫ x, f x) = 1 ∧
      (∀ x, f x ≠ 0 → x ∈ Icc a b) ∧
      (∀ x, g x ≠ 0 → x ∈ Icc (min a (a / 2)) (max b (b / 2))) ∧
      ∀ x, iteratedDeriv k g x = f x - 2 * f (2 * x) := by
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ m =>
    let F := ramp m a b
    let G (x : ℝ) := ((2 : ℝ) ^ m)⁻¹ * F (2 * x)
    have hF : ContDiff ℝ ∞ F := ramp_smooth m a b
    have hG : ContDiff ℝ ∞ G := contDiff_const.mul (hF.comp (contDiff_const.mul contDiff_id))
    refine ⟨iteratedDeriv (m + 1) F, F - G, smooth_iter hF _, hF.sub hG,
      ramp_integral m hab, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨le_of_not_gt fun h => hx (ramp_left m hab h _), le_of_not_gt fun h => hx ?_⟩
      unfold F
      rw [ramp_right m hab h, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self _)]
      simp
    · intro x hx
      rw [Pi.sub_apply, sub_ne_zero] at hx
      unfold G F at hx
      constructor
      · by_contra! h
        obtain ⟨ha,ha'⟩ := lt_min_iff.mp h
        have h2 : 2 * x < a := by linarith
        apply hx
        simp [ramp, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) (sub_nonneg.mpr hab.le)),
          Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2.le) (sub_nonneg.mpr hab.le))]
      · by_contra! h
        obtain ⟨hb,hb'⟩ := max_lt_iff.mp h
        have h2 : b < 2 * x := by linarith
        apply hx
        rw [ramp, ramp, Real.smoothTransition.one_of_one_le
          ((one_le_div (sub_pos.mpr hab)).mpr (by linarith : b - a ≤ x - a)),
          Real.smoothTransition.one_of_one_le
          ((one_le_div (sub_pos.mpr hab)).mpr (by linarith : b - a ≤ 2 * x - a)), mul_pow]
        field_simp
    · intro x
      have h := hF.of_le (by simp : ((m + 1 : ℕ) : ℕ∞ω) ≤ ∞)
      rw [iteratedDeriv_sub h.contDiffAt (hG.of_le (by simp)).contDiffAt]
      unfold G
      rw [iteratedDeriv_const_mul_field _ (fun x => F (2 * x)),
        iteratedDeriv_comp_const_mul h, pow_succ]
      field_simp

variable {n : ℕ} {a b : Fin n → ℝ} {u : E n → ℝ}

/-- A smooth compactly supported function whose closed support lies in the coordinate box
with lower endpoints `a` and upper endpoints `b`, including the endpoints. -/
@[expose] public def BoxTest (a b : Fin n → ℝ) (u : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ∀ x ∈ tsupport u, ∀ i, x i ∈ Icc (a i) (b i)

private lemma boxTest_of_support (hu : ContDiff ℝ ∞ u)
    (hs : ∀ x, u x ≠ 0 → ∀ i, x i ∈ Icc (a i) (b i)) : BoxTest a b u := by
  let S := Set.univ.pi (fun i => Icc (a i) (b i))
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have hc : IsCompact (e ⁻¹' S) := e.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : Function.support u ⊆ e ⁻¹' S := fun x hx i _ => hs x hx i
  exact ⟨hu, HasCompactSupport.of_support_subset_isCompact hc hsub,
    fun x hx i => closure_minimal hsub hc.isClosed hx i (Set.mem_univ _)⟩

private lemma smooth_partial (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (partialDeriv i u) := by
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- A coordinate derivative of a box test is a test in the same closed box. -/
public lemma BoxTest.partial (h : BoxTest a b u) (i : Fin n) :
    BoxTest a b (partialDeriv i u) := by
  refine ⟨smooth_partial h.1 i, h.2.1.fderiv_apply (𝕜 := ℝ) _, fun x hx => h.2.2 x ?_⟩
  apply tsupport_fderiv_subset ℝ
  refine closure_mono (s := Function.support (partialDeriv i u)) ?_ hx
  intro y hy
  by_contra he
  exact hy (by simp [partialDeriv, Function.notMem_support.mp he])

/-- A multi-index supported in one coordinate gives the corresponding iterate, including
order zero. No differentiability is required for this identity of operators. -/
public lemma mixedDeriv_pure (i : Fin n) (k : ℕ) (u : E n → ℝ) :
    mixedDeriv (Pi.single i k) u = (partialDeriv i)^[k] u := by
  have fold (l : List (Fin n)) (hl : l.Nodup) :
      l.foldr (fun j v => (partialDeriv j)^[(Pi.single i k : Fin n → ℕ) j] v) u =
        if i ∈ l then (partialDeriv i)^[k] u else u := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp hl
      rw [List.foldr_cons, ih hd]
      by_cases h : j = i
      · subst j; simp [hn]
      · rw [Pi.single_eq_of_ne h]
        simp [Ne.symm h]
  rw [mixedDeriv, fold _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange i)]

private lemma partial_iter (hu : ContDiff ℝ ∞ u) (i j : Fin n) (k : ℕ) :
    ContDiff ℝ ∞ ((partialDeriv i)^[k] u) ∧
      partialDeriv j ((partialDeriv i)^[k] u) = (partialDeriv i)^[k] (partialDeriv j u) := by
  induction k with
  | zero => exact ⟨hu, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2]
    refine ⟨smooth_partial ih.1 i, ?_⟩
    funext x
    let v := (partialDeriv i)^[k] u
    have hv : ContDiff ℝ ∞ v := ih.1
    have hd := (hv.fderiv_right (m := 1) (by norm_num)).differentiable_one x
    change partialDeriv j (partialDeriv i v) x = partialDeriv i (partialDeriv j v) x
    unfold partialDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using (hv.contDiffAt.isSymmSndFDerivAt (by simp) :
      IsSymmSndFDerivAt ℝ v x) (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i 1)

private def other (f : Fin n → ℝ → ℝ) (i : Fin n) (x : E n) : ℝ :=
  (∏ j with j < i, f j (x j)) * ∏ j with i < j, 2 * f j (2 * x j)

private lemma other_smooth {f : Fin n → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : Fin n) :
    ContDiff ℝ ∞ (other f i) := by
  refine ContDiff.mul (contDiff_prod fun j _ => ?_) (contDiff_prod fun j _ => ?_)
  · exact (hf j).comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  · exact contDiff_const.mul
      ((hf j).comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff))

private lemma partial_product {f : Fin n → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : Fin n)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    (partialDeriv i)^[k] (fun x : E n => g (x i) * other f i x) =
      fun x => iteratedDeriv k g (x i) * other f i x := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, iteratedDeriv_succ]
    funext x
    let A := iteratedDeriv k g
    let e : E n := EuclideanSpace.single i 1
    let F (z : E n) := A (z i) * other f i z
    have hA : ContDiff ℝ ∞ A := smooth_iter hg k
    have hF : ContDiff ℝ ∞ F :=
      (hA.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).mul (other_smooth hf i)
    have hed : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x)
    have he := ((hF.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hed (by simp)).deriv
    have hline : F ∘ (fun t : ℝ => x + t • e) = fun t => A (x i + t) * other f i x := by
      funext t
      have hcoord (j : Fin n) (hj : j ≠ i) : (x + t • e) j = x j := by
        simp [e, EuclideanSpace.single, hj]
      have hi : (x + t • e) i = x i + t := by
        simp [e, EuclideanSpace.single]
      simp only [Function.comp_apply, F, hi, other]
      refine congrArg (A (x i + t) * ·) (congrArg₂ (· * ·) ?_ ?_)
      · exact prod_congr rfl fun j hj => congrArg (f j) (hcoord j (mem_filter.mp hj).2.ne)
      · refine prod_congr rfl fun j hj => ?_
        rw [hcoord j (mem_filter.mp hj).2.ne']
    have hd : DifferentiableAt ℝ (fun t => A (x i + t)) 0 :=
      (hA.differentiable (by simp) _).comp 0 (differentiableAt_const _ |>.add differentiableAt_id)
    rw [hline, deriv_mul_const hd, deriv_comp_const_add, add_zero] at he
    exact he.symm

private lemma tensor_test {f : Fin n → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hs : ∀ i x, f i x ≠ 0 → x ∈ Icc (a i) (b i)) (hm : ∀ i, (∫ x, f i x) = 1) :
    BoxTest a b (fun x : E n => ∏ i, f i (x i)) ∧
      (∫ x : E n, ∏ i, f i (x i)) = 1 := by
  constructor
  · apply boxTest_of_support
    · exact contDiff_prod fun i _ => (hf i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    intro x hx i
    exact hs i _ ((prod_ne_zero_iff.mp hx) i (Finset.mem_univ _))
  · have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
      (fun x => ∏ i, f i (x i))
    refine h.trans ?_
    rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) f]
    exact prod_eq_one fun i _ => hm i

private lemma primitive_test {f : Fin n → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hs : ∀ i x, f i x ≠ 0 → x ∈ Icc (a i) (b i)) (i : Fin n) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (ht : ∀ x, g x ≠ 0 → x ∈
      Icc (min (a i) (a i / 2)) (max (b i) (b i / 2))) :
    BoxTest (fun j => min (a j) (a j / 2)) (fun j => max (b j) (b j / 2))
      (fun x : E n => g (x i) * other f i x) := by
  apply boxTest_of_support
    ((hg.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).mul (other_smooth hf i))
  intro x hx j
  have hu := right_ne_zero_of_mul hx
  unfold other at hu
  rcases lt_trichotomy j i with h | rfl | h
  · have hz := prod_ne_zero_iff.mp (left_ne_zero_of_mul hu) j (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact ⟨(min_le_left ..).trans (hs j _ hz).1, (hs j _ hz).2.trans (le_max_left ..)⟩
  · exact ht _ (left_ne_zero_of_mul hx)
  · have hz := prod_ne_zero_iff.mp (right_ne_zero_of_mul hu) j (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨hl,hr⟩ := hs j _ (right_ne_zero_of_mul hz)
    exact ⟨(min_le_right ..).trans (by linarith), le_trans (by linarith) (le_max_right ..)⟩

private lemma telescope (f : Fin n → ℝ → ℝ) (x : E n) :
    (∏ i, f i (x i)) - 2 ^ n * ∏ i, f i (2 * x i) =
      ∑ i, (f i (x i) - 2 * f i (2 * x i)) * other f i x := by
  have h := prod_add_ordered univ (fun i => 2 * f i (2 * x i))
    (fun i => f i (x i) - 2 * f i (2 * x i))
  have ht (c d : ℝ) : c + (d - c) = d := by ring
  simp only [ht] at h
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h
  exact sub_eq_iff_eq_add'.mpr (by simpa only [other, mul_assoc] using h)

private lemma differentiate {k : ℕ} {H : Fin n → E n → ℝ} (hs : ∀ i, ContDiff ℝ ∞ (H i))
    (eq : ∀ x, u x = ∑ i, mixedDeriv (Pi.single i k) (H i) x) (j : Fin n) (x : E n) :
    partialDeriv j u x = ∑ i, mixedDeriv (Pi.single i k) (partialDeriv j (H i)) x := by
  simp only [mixedDeriv_pure] at eq ⊢
  rw [funext eq, partialDeriv, fderiv_fun_sum (fun i _ =>
    (partial_iter (hs i) i j k).1.differentiable (by simp) x), sum_apply]
  exact sum_congr rfl fun i _ => congrFun (partial_iter (hs i) i j k).2 x

/-- In a box with strictly ordered endpoints in every coordinate, for every `k > 0` there
is a smooth compactly supported kernel `K` of integral one. Its difference from the dyadic
dilate is a sum of pure derivatives of order `k` of smooth tests `H i` supported in the
closed rectangular hull of the box and its half. The same formula holds after taking a
first partial derivative of the difference and of each test. -/
public theorem exists_kernel (hab : ∀ i, a i < b i) (k : ℕ) (hk : 0 < k) :
    ∃ (K : E n → ℝ) (H : Fin n → E n → ℝ), BoxTest a b K ∧ (∫ x, K x) = 1 ∧
      (∀ i, BoxTest (fun j => min (a j) (a j / 2)) (fun j => max (b j) (b j / 2)) (H i)) ∧
      (∀ x, K x - 2 ^ n * K ((2 : ℝ) • x) = ∑ i, mixedDeriv (Pi.single i k) (H i) x) ∧
      ∀ j x, partialDeriv j (fun v => K v - 2 ^ n * K ((2 : ℝ) • v)) x =
        ∑ i, mixedDeriv (Pi.single i k) (partialDeriv j (H i)) x := by
  choose f g hf hg hm hs ht hd using fun i => factor k hk (hab i)
  let K (x : E n) := ∏ i, f i (x i)
  let H (i : Fin n) (x : E n) := g i (x i) * other f i x
  have hH (i) := primitive_test hf hs i (hg i) (ht i)
  obtain ⟨hK, hint⟩ := tensor_test hf hs hm
  have he (x : E n) : K x - 2 ^ n * K ((2 : ℝ) • x) =
      ∑ i, mixedDeriv (Pi.single i k) (H i) x := by
    refine (telescope f x).trans (sum_congr rfl fun i _ => ?_)
    unfold H
    rw [mixedDeriv_pure, partial_product hf i (hg i), ← hd i]
  exact ⟨K, H, hK, hint, hH, he, differentiate (fun i => (hH i).1) he⟩

end

end MathlibExt.Analysis.BoxKernel
