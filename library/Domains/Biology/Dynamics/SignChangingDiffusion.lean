/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.FisherKPPClassification
public import MathlibExt.Dynamics.PoincareBendixson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Smooth monotone travelling waves with sign-changing diffusivity

For `lambda > 0` and `Di > 4 Dg > 0` the aggregation diffusivity
`D(u) = Di (1 - 4 u + 3 u ^ 2) + Dg (4 u - 3 u ^ 2)` is positive on `[0, α) ∪ (β, 1]` and
negative on `(α, β)` for two zeros `0 < α < β < 1`. This file proves
`exists_smooth_monotone_wave` (Li, van Heijster, Marangell and Simpson 2020, Theorem 1): for
every speed `c ≥ 2 √(lambda Di)` there is a `C¹`, nonincreasing profile `u` from `1` to `0`
whose flux `D(u) u'` has derivative `-c u' - lambda u (1 - u)` at every point, including the
points where `D(u) = 0`.

## Proof

Along a decreasing wave, the squared flux `Q = (D(u) u')²`, read as a function of `u`, solves
`Q' = ± 2 c √Q - 2 F(u)` with `F = D R`. The three intervals `(0, α)`, `(α, β)`, `(β, 1)` each
join a saddle (`α` or `1`) to a node (`0` or `β`). On each of them, in the distance `t` from the
saddle:

* a solution of `Q' = 2 G(t) - 2 c √Q`, `Q(0) = 0`, is the uniform limit of the solutions with
  the Lipschitz cut-off `√(max Q δ²)`; they are uniformly Cauchy because `-√` is nonincreasing;
* `Q > 0` inside, and the barrier `Q ≤ (c / 2)² (distance to the node)²` holds because
  `c² ≥ 4 lambda Di` and `Di > 4 Dg`;
* comparison with `(m ± ε)² t²` gives `√Q / t → m` at the saddle, where
  `m² + c m = G′₊(0) = g(0)` uses the right derivative;
* at `β` on the two adjoining segments, a logarithmic escape argument followed by comparison
  gives the same slow characteristic root from both sides.

The glued flux `P(u)` is differentiable on `(0, 1)`, the slope `q = P / D` extends continuously
and negatively through `α` and `β`, and inverting `z(u) = ∫ du / q` gives the profile.

## References

* Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *Travelling wave solutions in a
  negative nonlinear diffusion-reaction model*, J. Math. Biol. 81 (2020), 1495–1522,
  Theorem 1, https://doi.org/10.1007/s00285-020-01547-1.
-/

@[expose] public section

namespace WantedExt.Biology.SignChangingDiffusionWanted

open Filter Topology Set
open scoped ContDiff

/-- Diffusivity of isolated (`Di`) and grouped (`Dg`) agents:
`D(s) = Di * (1 - 4 * s + 3 * s ^ 2) + Dg * (4 * s - 3 * s ^ 2)`. -/
def diffusivity (Di Dg s : ℝ) : ℝ :=
  Di * (1 - 4 * s + 3 * s ^ 2) + Dg * (4 * s - 3 * s ^ 2)

/-- Logistic reaction with proliferation rate `lambda`. -/
def reaction (lambda s : ℝ) : ℝ := lambda * s * (1 - s)

/-- A classical, non-shock-fronted profile for `U(x,t) = u(x - c*t)` solving
`U_t = (D(U) U_x)_x + R(U)`. Here smoothness means `C¹` regularity with a pointwise
differentiable flux. The flux equation also holds at zeros of `D`. -/
def IsSmoothWaveProfile (Di Dg lambda c : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧
    ∀ z : ℝ, HasDerivAt (fun y => diffusivity Di Dg (u y) * deriv u y)
      (-c * deriv u z - reaction lambda (u z)) z

/-! ### Existence for `Q' = 2 G - 2 c √Q` -/

private lemma sqrt_cut_lipschitz {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    |√(max a (d ^ 2)) - √(max b (d ^ 2))| ≤ |a - b| / (2 * d) := by
  set A := max a (d ^ 2) with hA
  set B := max b (d ^ 2) with hB
  have hA0 : d ^ 2 ≤ A := le_max_right _ _
  have hB0 : d ^ 2 ≤ B := le_max_right _ _
  have hsA : d ≤ √A := Real.le_sqrt_of_sq_le hA0
  have hsB : d ≤ √B := Real.le_sqrt_of_sq_le hB0
  have hAB : |A - B| ≤ |a - b| := abs_max_sub_max_le_abs a b (d ^ 2)
  have key : (√A - √B) * (√A + √B) = A - B := by
    have h1 := Real.sq_sqrt (le_trans (sq_nonneg d) hA0)
    have h2 := Real.sq_sqrt (le_trans (sq_nonneg d) hB0)
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc |√A - √B| * (2 * d) ≤ |√A - √B| * (√A + √B) := by gcongr; linarith
    _ = |A - B| := by
      rw [← abs_of_pos (show 0 < √A + √B by linarith), ← abs_mul, key]
    _ ≤ |a - b| := hAB

private lemma sqrt_cut_sub_le {d : ℝ} (hd : 0 < d) (a : ℝ) :
    0 ≤ √(max a (d ^ 2)) - √a ∧ √(max a (d ^ 2)) - √a ≤ d := by
  refine ⟨sub_nonneg.2 (Real.sqrt_le_sqrt (le_max_left _ _)), ?_⟩
  have hs := Real.sqrt_nonneg a
  have ha : a ≤ √a ^ 2 := by
    rcases le_total 0 a with h | h
    · rw [Real.sq_sqrt h]
    · nlinarith
  have : √(max a (d ^ 2)) ≤ √a + d :=
    Real.sqrt_le_iff.2 ⟨by positivity, max_le (by nlinarith) (by nlinarith)⟩
  linarith

private lemma abs_sqrt_sub_sqrt_le (a b : ℝ) : |√a - √b| ≤ √|a - b| := by
  have hx := Real.sqrt_nonneg a
  have hy := Real.sqrt_nonneg b
  have sq_eq : ∀ x : ℝ, √x ^ 2 = max x 0 := fun x => by
    rcases le_total 0 x with h | h
    · rw [Real.sq_sqrt h, max_eq_left h]
    · rw [Real.sqrt_eq_zero'.2 h, max_eq_right h]; ring
  have h1 : |√a ^ 2 - √b ^ 2| ≤ |a - b| := by
    rw [sq_eq, sq_eq]; exact abs_max_sub_max_le_abs a b 0
  rw [Real.le_sqrt (abs_nonneg _) (abs_nonneg _), sq_abs]
  refine le_trans ?_ h1
  rcases le_total (√a) (√b) with h | h
  · rw [abs_of_nonpos (by nlinarith)]; nlinarith
  · rw [abs_of_nonneg (by nlinarith)]; nlinarith

private lemma tendstoUniformlyOn_of_abs_le {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n, ∀ x ∈ s, |F n x - f x| ≤ b n) :
    TendstoUniformlyOn F f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (h n x hx).trans_lt hn

private lemma exists_sqrt_ode_aux {G : ℝ → ℝ} (hG : Continuous G) {c : ℝ} (hc : 0 < c)
    (t₀ : ℝ) : ∃ Q : ℝ → ℝ, Q t₀ = 0 ∧ (∀ T, ContinuousOn Q (Icc t₀ T)) ∧
      ∀ t, t₀ < t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t := by
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set f : ℕ → ℝ → ℝ → ℝ := fun n t x => 2 * G t - 2 * c * √(max x (δ n ^ 2)) with hf
  have hfc : ∀ n, Continuous (Function.uncurry (f n)) := fun n =>
    (continuous_const.mul (hG.comp continuous_fst)).sub
      (continuous_const.mul ((continuous_snd.max continuous_const).sqrt))
  have hfl : ∀ n t, LipschitzWith ⟨c / δ n, (div_pos hc (hδpos n)).le⟩ (f n t) := by
    intro n t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, hf]
    have := sqrt_cut_lipschitz (hδpos n) x y
    have hδn := hδpos n
    calc |2 * G t - 2 * c * √(max x (δ n ^ 2)) - (2 * G t - 2 * c * √(max y (δ n ^ 2)))|
        = 2 * c * |√(max x (δ n ^ 2)) - √(max y (δ n ^ 2))| := by
          rw [show 2 * G t - 2 * c * √(max x (δ n ^ 2)) - (2 * G t - 2 * c * √(max y (δ n ^ 2)))
            = -(2 * c) * (√(max x (δ n ^ 2)) - √(max y (δ n ^ 2))) by ring, abs_mul, abs_neg,
            abs_of_pos (by positivity)]
      _ ≤ 2 * c * (|x - y| / (2 * δ n)) := by gcongr
      _ = c / δ n * |x - y| := by field_simp
  choose X hX using fun n =>
    (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (f n) t₀ 0 _ (hfc n) (hfl n)).exists
  have hXd : ∀ n t, HasDerivAt (X n) (f n t (X n t)) t := fun n => (hX n).2
  have hX0 : ∀ n, X n t₀ = 0 := fun n => (hX n).1
  have one : ∀ n m t, t₀ ≤ t → X n t - X m t ≤ 4 * c * (δ n + δ m) * (t - t₀) := by
    intro n m t ht
    have hδn := hδpos n
    have hδm := hδpos m
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => X n s - X m s)
      (f' := fun s => f n s (X n s) - f m s (X m s))
      (B := fun s => 4 * c * (δ n + δ m) * (s - t₀)) (B' := fun _ => 4 * c * (δ n + δ m))
      (fun s _ => ((hXd n s).sub (hXd m s)).continuousAt.continuousWithinAt)
      (fun s _ => ((hXd n s).sub (hXd m s)).hasDerivWithinAt) (by simp [hX0])
      (by fun_prop) (fun s _ => ?_) (fun s hs heq => ?_) ⟨ht, le_rfl⟩
    · simpa using (((hasDerivAt_id s).sub_const t₀).const_mul
        (4 * c * (δ n + δ m))).hasDerivWithinAt
    · have hpos : 0 ≤ 4 * c * (δ n + δ m) * (s - t₀) :=
        mul_nonneg (by positivity) (sub_nonneg.2 hs.1)
      have heq' : X n s - X m s = 4 * c * (δ n + δ m) * (s - t₀) := heq
      have hge : X m s ≤ X n s := by linarith
      have h1 := sqrt_cut_sub_le (hδpos n) (X n s)
      have h2 := sqrt_cut_sub_le (hδpos m) (X m s)
      have h3 : √(X m s) ≤ √(X n s) := Real.sqrt_le_sqrt hge
      have hA : -(δ m) ≤ √(max (X n s) (δ n ^ 2)) - √(max (X m s) (δ m ^ 2)) := by linarith
      simp only [hf]
      nlinarith [mul_le_mul_of_nonneg_left hA hc.le]
  have hest : ∀ n m t, t₀ ≤ t → |X n t - X m t| ≤ 4 * c * (δ n + δ m) * (t - t₀) := by
    intro n m t ht
    rw [abs_le]
    refine ⟨?_, one n m t ht⟩
    have := one m n t ht
    linarith
  set Q : ℝ → ℝ := fun t => limUnder atTop (fun n => X n t) with hQ
  have hQlim : ∀ t, t₀ ≤ t → Tendsto (fun n => X n t) atTop (𝓝 (Q t)) := by
    intro t ht
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
    refine cauchySeq_of_le_tendsto_0 (fun N => 8 * c * δ N * (t - t₀)) (fun n m N hn hm => ?_) ?_
    · rw [Real.dist_eq]
      refine (hest n m t ht).trans ?_
      have hn' : δ n ≤ δ N := by
        simp only [hδ]; gcongr
      have hm' : δ m ≤ δ N := by
        simp only [hδ]; gcongr
      have := sub_nonneg.2 ht
      calc 4 * c * (δ n + δ m) * (t - t₀) ≤ 4 * c * (δ N + δ N) * (t - t₀) := by gcongr
        _ = 8 * c * δ N * (t - t₀) := by ring
    · simpa using ((hδlim.const_mul (8 * c)).mul_const (t - t₀))
  have hXQ : ∀ n t, t₀ ≤ t → |X n t - Q t| ≤ 4 * c * δ n * (t - t₀) := by
    intro n t ht
    have h1 : Tendsto (fun m => |X n t - X m t|) atTop (𝓝 (|X n t - Q t|)) :=
      ((tendsto_const_nhds.sub (hQlim t ht))).abs
    have h2 : Tendsto (fun m => 4 * c * (δ n + δ m) * (t - t₀)) atTop
        (𝓝 (4 * c * (δ n + 0) * (t - t₀))) :=
      ((tendsto_const_nhds.add hδlim).const_mul (4 * c)).mul_const _
    have := le_of_tendsto_of_tendsto' h1 h2 (fun m => hest n m t ht)
    simpa using this
  refine ⟨Q, ?_, fun T => ?_, fun t ht => ?_⟩
  · have := hQlim t₀ le_rfl
    simp only [hX0] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  · have hu : TendstoUniformlyOn X Q atTop (Icc t₀ T) := by
      refine tendstoUniformlyOn_of_abs_le (b := fun n => 4 * c * δ n * |T - t₀|) ?_ ?_
      · simpa using ((hδlim.const_mul (4 * c)).mul_const |T - t₀|)
      · intro n x hx
        refine (hXQ n x hx.1).trans ?_
        have : x - t₀ ≤ |T - t₀| := by
          rw [abs_of_nonneg (by linarith [hx.1, hx.2])]; linarith [hx.2]
        have := hδpos n
        gcongr
    exact hu.continuousOn (Frequently.of_forall fun n =>
      fun x _ => (hXd n x).continuousAt.continuousWithinAt)
  · set T := t + 1
    have hb : Tendsto (fun n => 2 * c * (δ n + √(4 * c * δ n * (T - t₀))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => √(4 * c * δ n * (T - t₀))) atTop (𝓝 0) := by
        have := ((hδlim.const_mul (4 * c)).mul_const (T - t₀)).sqrt
        simpa using this
      simpa using (hδlim.add h1).const_mul (2 * c)
    have hu : TendstoUniformlyOn (fun n x => f n x (X n x))
        (fun x => 2 * G x - 2 * c * √(Q x)) atTop (Ioo t₀ T) := by
      refine tendstoUniformlyOn_of_abs_le hb fun n x hx => ?_
      have h1 := sqrt_cut_sub_le (hδpos n) (X n x)
      have h2 := abs_sqrt_sub_sqrt_le (X n x) (Q x)
      have h3 : √|X n x - Q x| ≤ √(4 * c * δ n * (T - t₀)) := by
        refine Real.sqrt_le_sqrt ((hXQ n x hx.1.le).trans ?_)
        have := hδpos n
        gcongr
        linarith [hx.2]
      simp only [hf]
      rw [show 2 * G x - 2 * c * √(max (X n x) (δ n ^ 2)) - (2 * G x - 2 * c * √(Q x))
        = -(2 * c) * ((√(max (X n x) (δ n ^ 2)) - √(X n x)) + (√(X n x) - √(Q x))) by ring,
        abs_mul, abs_neg, abs_of_pos (by positivity)]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg h1.1]
      linarith [h1.2]
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu
      (Eventually.of_forall fun n x _ => hXd n x) (fun x hx => hQlim x hx.1.le)
      ⟨ht, by linarith⟩

/-- Existence of a forward solution of `Q' = 2 G - 2 c √Q`, `Q(0) = 0`, for `c > 0`
and continuous `G` vanishing on `(-∞, 0]`. -/
private lemma exists_sqrt_ode {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t ≤ 0, G t = 0)
    {c : ℝ} (hc : 0 < c) : ∃ Q : ℝ → ℝ, Q 0 = 0 ∧
      ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t := by
  obtain ⟨Q, hQ0, hQc, hQd⟩ := exists_sqrt_ode_aux hG hc (-1)
  have hint : interior (Icc (-1 : ℝ) 0) = Ioo (-1) 0 := interior_Icc
  have hanti : AntitoneOn Q (Icc (-1) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hQc 0)
      (fun x hx => ?_) (fun x hx => ?_) <;> rw [hint] at hx
    · exact (hQd x hx.1).differentiableAt.differentiableWithinAt
    · rw [(hQd x hx.1).deriv, hG0 x hx.2.le]
      have := Real.sqrt_nonneg (Q x)
      nlinarith
  have hle : ∀ x ∈ Icc (-1 : ℝ) 0, Q x ≤ 0 := fun x hx => by
    have := hanti ⟨le_rfl, by norm_num⟩ hx hx.1
    rwa [hQ0] at this
  have hmono : MonotoneOn Q (Icc (-1) 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hQc 0)
      (fun x hx => ?_) (fun x hx => ?_) <;> rw [hint] at hx
    · exact (hQd x hx.1).differentiableAt.differentiableWithinAt
    · rw [(hQd x hx.1).deriv, hG0 x hx.2.le,
        Real.sqrt_eq_zero'.2 (hle x (Ioo_subset_Icc_self hx))]
      simp
  have h0 : Q 0 = 0 := by
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    rw [hQ0] at this
    exact le_antisymm (hle 0 ⟨by norm_num, le_rfl⟩) this
  exact ⟨Q, h0, fun t ht => hQd t (by linarith)⟩

/-! ### A saddle-to-node segment -/

private lemma exists_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' x a : ℝ} (hf : HasDerivAt f f' x)
    (hf' : 0 < f') (ha : a < x) : ∃ y ∈ Ioo a x, f y < f x := by
  have h := hasDerivAt_iff_tendsto_slope.1 hf
  have h2 : ∀ᶠ y in 𝓝[<] x, 0 < slope f x y :=
    (h.mono_left (nhdsWithin_mono _ (show Iio x ⊆ {x}ᶜ from fun y hy =>
      Set.mem_compl_singleton_iff.2 (ne_of_lt hy)))).eventually
      (lt_mem_nhds hf')
  obtain ⟨y, hy1, hy2⟩ := (h2.and (Ioo_mem_nhdsLT ha)).exists
  refine ⟨y, hy2, ?_⟩
  have hyx : y - x < 0 := by linarith [hy2.2]
  have hne : y - x ≠ 0 := hyx.ne
  have key : f y - f x = slope f x y * (y - x) := by
    rw [slope_def_field]; field_simp
  nlinarith [mul_neg_of_pos_of_neg hy1 hyx]

private lemma seg_pos {G Q : ℝ → ℝ} {c L : ℝ} (hQ0 : Q 0 = 0)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGpos : ∀ t ∈ Ioo 0 L, 0 < G t) : ∀ t ∈ Ioo 0 L, 0 < Q t := by
  intro t1 ht1
  by_contra hneg
  rw [not_lt] at hneg
  have hs : √(Q t1) = 0 := Real.sqrt_eq_zero'.2 hneg
  have hd := hQd t1 ht1.1.le
  rw [hs] at hd
  obtain ⟨t2, ht2, hlt⟩ :=
    exists_lt_of_hasDerivAt_pos hd (by have := hGpos t1 ht1; linarith) ht1.1
  have hcont : ContinuousOn Q (Icc 0 t1) := fun x hx =>
    (hQd x hx.1).continuousAt.continuousWithinAt
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 ht1.1.le⟩ hcont
  have hle2 : Q tm ≤ Q t2 := hmin ⟨ht2.1.le, ht2.2.le⟩
  have htm0 : tm ≠ 0 := by rintro rfl; linarith
  have htm1 : tm ≠ t1 := by rintro rfl; linarith
  have htmI : tm ∈ Ioo 0 t1 :=
    ⟨lt_of_le_of_ne htm.1 (Ne.symm htm0), lt_of_le_of_ne htm.2 htm1⟩
  have hloc : IsLocalMin Q tm := hmin.isLocalMin (Icc_mem_nhds htmI.1 htmI.2)
  have hd2 := hloc.hasDerivAt_eq_zero (hQd tm htm.1)
  rw [Real.sqrt_eq_zero'.2 (by linarith)] at hd2
  have := hGpos tm ⟨htmI.1, htmI.2.trans ht1.2⟩
  linarith

private lemma seg_barrier {G Q h : ℝ → ℝ} {c L : ℝ} (hc : 0 < c) (hQ0 : Q 0 = 0)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGh : ∀ t ∈ Icc 0 L, G t = (L - t) * h t) (hh : ∀ t ∈ Ico 0 L, h t < c ^ 2 / 4) :
    ∀ t ∈ Icc 0 L, Q t ≤ (c / 2) ^ 2 * (L - t) ^ 2 := by
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := Q)
    (f' := fun t => 2 * G t - 2 * c * √(Q t)) (B := fun t => (c / 2) ^ 2 * (L - t) ^ 2)
    (B' := fun t => -(2 * (c / 2) ^ 2 * (L - t)))
    (fun x hx => (hQd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hQd x hx.1).hasDerivWithinAt)
    (by rw [hQ0]; positivity) (by fun_prop)
    (fun x _ => ?_) (fun x hx heq => ?_)
  · have := (((hasDerivAt_id' x).const_sub L).pow 2).const_mul ((c / 2) ^ 2)
    convert this.hasDerivWithinAt using 1
    push_cast; ring
  · have heq' : Q x = (c / 2) ^ 2 * (L - x) ^ 2 := heq
    have hLx : 0 < L - x := by linarith [hx.2]
    have hs : √(Q x) = c / 2 * (L - x) := by
      rw [heq', show (c / 2) ^ 2 * (L - x) ^ 2 = (c / 2 * (L - x)) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    change 2 * G x - 2 * c * √(Q x) < -(2 * (c / 2) ^ 2 * (L - x))
    rw [hs, hGh x (Ico_subset_Icc_self hx)]
    have := hh x hx
    nlinarith [mul_pos hLx (show 0 < c ^ 2 / 4 - h x by linarith)]

private lemma sqrt_div_le_of_le {q p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (h : q ≤ p ^ 2 * r ^ 2) :
    √q / r ≤ p := by
  rw [div_le_iff₀ hr]
  calc √q ≤ √((p * r) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = p * r := Real.sqrt_sq (by positivity)

private lemma le_sqrt_div_of_le {q p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (h : p ^ 2 * r ^ 2 ≤ q) :
    p ≤ √q / r := by
  rw [le_div_iff₀ hr]
  calc p * r = √((p * r) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ √q := Real.sqrt_le_sqrt (by nlinarith)

private lemma seg_saddle {G Q g : ℝ → ℝ} {c m L : ℝ} (hc : 0 < c) (hm : 0 < m) (hL : 0 < L)
    (hQ0 : Q 0 = 0) (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGg : ∀ t ∈ Icc 0 L, G t = t * g t) (hg : ContinuousAt g 0)
    (hgm : g 0 = m ^ 2 + c * m) : Tendsto (fun t => √(Q t) / t) (𝓝[>] 0) (𝓝 m) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- lower bound
    set p := (max a 0 + m) / 2 with hp
    have hp0 : 0 < p := by have := le_max_right a 0; rw [hp]; linarith
    have hpm : p < m := by
      rw [hp]; have := max_lt ha hm; linarith
    have hap : a < p := by rw [hp]; have := le_max_left a 0; have := max_lt ha hm; linarith
    have hlt : p ^ 2 + c * p < g 0 := by rw [hgm]; nlinarith
    obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1 (hg.eventually (lt_mem_nhds hlt))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hL)] with t ht
    refine lt_of_lt_of_le hap (le_sqrt_div_of_le hp0.le ht.1 ?_)
    have key : ∀ θ > 0, p ^ 2 * t ^ 2 - θ * t ≤ Q t := by
      intro θ hθ
      refine image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := t)
        (f := fun s => p ^ 2 * s ^ 2 - θ * s) (f' := fun s => 2 * p ^ 2 * s - θ) (B := Q)
        (B' := fun s => 2 * G s - 2 * c * √(Q s)) (by fun_prop) (fun x _ => ?_)
        (by simp [hQ0]) (fun x hx => (hQd x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hQd x hx.1).hasDerivWithinAt) (fun x hx heq => ?_) ⟨ht.1.le, le_rfl⟩
      · have := ((hasDerivAt_pow 2 x).const_mul (p ^ 2)).sub ((hasDerivAt_id' x).const_mul θ)
        convert this.hasDerivWithinAt using 1
        push_cast; ring
      · have heq' : p ^ 2 * x ^ 2 - θ * x = Q x := heq
        have hx0 := hx.1
        have hxL : x ≤ L := by linarith [hx.2, ht.2, min_le_right δ L]
        have hsq : √(Q x) ≤ p * x := by
          rw [← heq']
          calc √(p ^ 2 * x ^ 2 - θ * x) ≤ √((p * x) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = p * x := Real.sqrt_sq (by positivity)
        have hgx : p ^ 2 + c * p < g x := hδg (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
          linarith [hx.2, ht.2, min_le_left δ L])
        change 2 * p ^ 2 * x - θ < 2 * G x - 2 * c * √(Q x)
        rw [hGg x ⟨hx0, hxL⟩]
        nlinarith [mul_le_mul_of_nonneg_left hsq hc.le, mul_le_mul_of_nonneg_left hgx.le hx0]
    by_contra hcon
    rw [not_le] at hcon
    have h1 := key ((p ^ 2 * t ^ 2 - Q t) / (2 * t)) (div_pos (by linarith) (by linarith [ht.1]))
    have ht0 : t ≠ 0 := ht.1.ne'
    have h2 : (p ^ 2 * t ^ 2 - Q t) / (2 * t) * t = (p ^ 2 * t ^ 2 - Q t) / 2 := by
      field_simp
    linarith
  · -- upper bound
    set p := (m + a) / 2 with hp
    have hp0 : 0 < p := by rw [hp]; linarith
    have hpm : m < p := by rw [hp]; linarith
    have hap : p < a := by rw [hp]; linarith
    have hlt : g 0 < p ^ 2 + c * p := by rw [hgm]; nlinarith
    obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1 (hg.eventually (gt_mem_nhds hlt))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hL)] with t ht
    refine lt_of_le_of_lt (sqrt_div_le_of_le hp0.le ht.1 ?_) hap
    have key : ∀ θ > 0, Q t ≤ p ^ 2 * t ^ 2 + θ * t := by
      intro θ hθ
      refine image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := t) (f := Q)
        (f' := fun s => 2 * G s - 2 * c * √(Q s)) (B := fun s => p ^ 2 * s ^ 2 + θ * s)
        (B' := fun s => 2 * p ^ 2 * s + θ)
        (fun x hx => (hQd x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hQd x hx.1).hasDerivWithinAt) (by simp [hQ0]) (by fun_prop)
        (fun x _ => ?_) (fun x hx heq => ?_) ⟨ht.1.le, le_rfl⟩
      · have := ((hasDerivAt_pow 2 x).const_mul (p ^ 2)).add ((hasDerivAt_id' x).const_mul θ)
        convert this.hasDerivWithinAt using 1
        push_cast; ring
      · have heq' : Q x = p ^ 2 * x ^ 2 + θ * x := heq
        have hx0 := hx.1
        have hxL : x ≤ L := by linarith [hx.2, ht.2, min_le_right δ L]
        have hsq : p * x ≤ √(Q x) := by
          rw [heq']
          calc p * x = √((p * x) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ √(p ^ 2 * x ^ 2 + θ * x) := Real.sqrt_le_sqrt (by nlinarith)
        have hgx : g x < p ^ 2 + c * p := hδg (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
          linarith [hx.2, ht.2, min_le_left δ L])
        change 2 * G x - 2 * c * √(Q x) < 2 * p ^ 2 * x + θ
        rw [hGg x ⟨hx0, hxL⟩]
        nlinarith [mul_le_mul_of_nonneg_left hsq hc.le, mul_le_mul_of_nonneg_left hgx.le hx0]
    by_contra hcon
    rw [not_le] at hcon
    have h1 := key ((Q t - p ^ 2 * t ^ 2) / (2 * t)) (div_pos (by linarith) (by linarith [ht.1]))
    have ht0 : t ≠ 0 := ht.1.ne'
    have h2 : (Q t - p ^ 2 * t ^ 2) / (2 * t) * t = (Q t - p ^ 2 * t ^ 2) / 2 := by
      field_simp
    linarith

/-! ### The slow approach to the node -/

private lemma hasDerivAt_ratio_log {Q : ℝ → ℝ} {q' L k t : ℝ} (hQ : HasDerivAt Q q' t)
    (ht : t < L) : HasDerivAt (fun s => Q s / (L - s) ^ 2 + k * Real.log (L - s))
      ((q' * (L - t) + 2 * Q t - k * (L - t) ^ 2) / (L - t) ^ 3) t := by
  have hr : HasDerivAt (fun s => L - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub L
  have hne : L - t ≠ 0 := (sub_pos.2 ht).ne'
  have := (hQ.div (hr.pow 2) (pow_ne_zero 2 hne)).add ((hr.log hne).const_mul k)
  convert this using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private lemma node_alg_upper {r s h mn mp p κ : ℝ} (hr : 0 < r) (hs1 : p * r ≤ s)
    (hs2 : s ≤ (mn + mp) / 2 * r) (hp : mn < p) (hκ : κ = (p - mn) * (mp - mn) / 2)
    (hh : h < mn * mp + κ / 2) :
    2 * r ^ 2 * h - 2 * (mn + mp) * r * s + 2 * s ^ 2 + κ * r ^ 2 ≤ 0 := by
  have hA : (p - mn) * r ≤ s - mn * r := by nlinarith
  have hB : (mp - mn) / 2 * r ≤ mp * r - s := by nlinarith
  have hA0 : 0 ≤ (p - mn) * r := mul_nonneg (by linarith) hr.le
  have hprod : (p - mn) * r * ((mp - mn) / 2 * r) ≤ (s - mn * r) * (mp * r - s) :=
    mul_le_mul hA hB (by nlinarith) (by linarith)
  have hr2 : 0 < r ^ 2 := by positivity
  subst hκ
  nlinarith [mul_lt_mul_of_pos_right hh hr2]

private lemma node_alg_lower {r s h mn mp p κ : ℝ} (hr : 0 < r) (hs1 : s ≤ p * r)
    (hp : p < mn) (hmnp : mn < mp) (hκ : κ = (mn - p) * (mp - mn))
    (hh : mn * mp - κ / 2 < h) :
    0 ≤ 2 * r ^ 2 * h - 2 * (mn + mp) * r * s + 2 * s ^ 2 - κ * r ^ 2 := by
  have hA : (mn - p) * r ≤ mn * r - s := by nlinarith
  have hB : (mp - mn) * r ≤ mp * r - s := by nlinarith
  have hA0 : 0 ≤ (mn - p) * r := mul_nonneg (by linarith) hr.le
  have hprod : (mn - p) * r * ((mp - mn) * r) ≤ (mn * r - s) * (mp * r - s) :=
    mul_le_mul hA hB (mul_nonneg (by linarith) hr.le) (by linarith)
  have hr2 : 0 < r ^ 2 := by positivity
  subst hκ
  nlinarith [mul_lt_mul_of_pos_right hh hr2]

private lemma seg_node_upper {G Q h : ℝ → ℝ} {c L mn mp p : ℝ} (hL : 0 < L) (hmn : 0 < mn)
    (hcm : c = mn + mp) (hp1 : mn < p) (hp2 : p ≤ c / 2)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGh : ∀ t ∈ Icc 0 L, G t = (L - t) * h t) (hh : ContinuousAt h L) (hhL : h L = mn * mp)
    (hQpos : ∀ t ∈ Ioo 0 L, 0 < Q t) (hbar : ∀ t ∈ Icc 0 L, Q t ≤ (c / 2) ^ 2 * (L - t) ^ 2) :
    ∀ᶠ t in 𝓝[<] L, Q t ≤ p ^ 2 * (L - t) ^ 2 := by
  have hmnp : mn < mp := by linarith
  set κ := (p - mn) * (mp - mn) / 2 with hκ
  have hκpos : 0 < κ := by
    rw [hκ]; exact div_pos (mul_pos (by linarith) (by linarith)) two_pos
  have hlt : h L < mn * mp + κ / 2 := by rw [hhL]; linarith
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.1 (hh.eventually (gt_mem_nhds hlt))
  set t1 := max (L - δ / 2) (L / 2) with ht1
  have ht1L : t1 < L := max_lt (by linarith) (by linarith)
  have ht10 : 0 < t1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hnear : ∀ x ∈ Icc t1 L, h x < mn * mp + κ / 2 := fun x hx => hδh (by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hx.1, hx.2, le_max_left (L - δ / 2) (L / 2)])
  have hp0 : 0 < p := by linarith
  obtain ⟨t2, ht2, hQt2⟩ : ∃ t2 ∈ Ico t1 L, Q t2 ≤ p ^ 2 * (L - t2) ^ 2 := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    set W : ℝ → ℝ := fun s => Q s / (L - s) ^ 2 + -κ * Real.log (L - s) with hW
    have hWd : ∀ x ∈ Ioo 0 L, HasDerivAt W
        (((2 * G x - 2 * c * √(Q x)) * (L - x) + 2 * Q x - -κ * (L - x) ^ 2) / (L - x) ^ 3) x :=
      fun x hx => hasDerivAt_ratio_log (hQd x hx.1.le) hx.2
    set Y1 := Q t1 / (L - t1) ^ 2 with hY1
    have hY1pos : 0 ≤ Y1 := div_nonneg (hQpos t1 ⟨ht10, ht1L⟩).le (sq_nonneg _)
    set e := Real.exp (-(Y1 / κ) - 1) with he
    have he1 : e < 1 := by
      have h0 : -(Y1 / κ) - 1 < 0 := by have := div_nonneg hY1pos hκpos.le; linarith
      calc e = Real.exp (-(Y1 / κ) - 1) := he
        _ < Real.exp 0 := Real.exp_lt_exp.2 h0
        _ = 1 := Real.exp_zero
    have he0 : 0 < e := Real.exp_pos _
    set ts := L - (L - t1) * e with hts
    have hts1 : t1 < ts := by rw [hts]; nlinarith
    have htsL : ts < L := by rw [hts]; nlinarith
    have hsub : Icc t1 ts ⊆ Ioo 0 L := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hanti : AntitoneOn W (Icc t1 ts) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => (hWd x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => ?_) (fun x hx => ?_) <;> rw [interior_Icc] at hx
      · exact (hWd x (hsub (Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
      · rw [(hWd x (hsub (Ioo_subset_Icc_self hx))).deriv]
        have hxL : x < L := by linarith [hx.2]
        have hr : 0 < L - x := by linarith
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have hQx := hQpos x (hsub (Ioo_subset_Icc_self hx))
        have hsq : √(Q x) ^ 2 = Q x := Real.sq_sqrt hQx.le
        have hs1 : p * (L - x) ≤ √(Q x) := by
          have := hcon x ⟨hx.1.le, hxL⟩
          calc p * (L - x) = √((p * (L - x)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ √(Q x) := Real.sqrt_le_sqrt (by nlinarith)
        have hs2 : √(Q x) ≤ (mn + mp) / 2 * (L - x) := by
          have := hbar x ⟨by linarith [hx.1], hxL.le⟩
          rw [← hcm]
          calc √(Q x) ≤ √((c / 2 * (L - x)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = c / 2 * (L - x) := Real.sqrt_sq (by nlinarith)
        have halg := node_alg_upper hr hs1 hs2 hp1 hκ (hnear x ⟨hx.1.le, hxL.le⟩)
        rw [hGh x ⟨by linarith [hx.1], hxL.le⟩, hcm]
        nlinarith
    have hle := hanti ⟨le_rfl, hts1.le⟩ ⟨hts1.le, le_rfl⟩ hts1.le
    have hlog : Real.log (L - ts) = Real.log (L - t1) + (-(Y1 / κ) - 1) := by
      rw [show L - ts = (L - t1) * e by rw [hts]; ring, Real.log_mul (by linarith) he0.ne',
        he, Real.log_exp]
    have hYs : 0 < Q ts / (L - ts) ^ 2 :=
      div_pos (hQpos ts (hsub ⟨hts1.le, le_rfl⟩)) (by nlinarith)
    simp only [hW] at hle
    rw [hlog] at hle
    have hκY : κ * (Y1 / κ) = Y1 := by field_simp
    nlinarith
  filter_upwards [Ioo_mem_nhdsLT ht2.2] with t ht
  refine image_le_of_deriv_right_lt_deriv_boundary' (a := t2) (b := L) (f := Q)
    (f' := fun s => 2 * G s - 2 * c * √(Q s)) (B := fun s => p ^ 2 * (L - s) ^ 2)
    (B' := fun s => -(2 * p ^ 2 * (L - s)))
    (fun x hx => (hQd x (by linarith [hx.1, ht2.1])).continuousAt.continuousWithinAt)
    (fun x hx => (hQd x (by linarith [hx.1, ht2.1])).hasDerivWithinAt) hQt2 (by fun_prop)
    (fun x _ => ?_) (fun x hx heq => ?_) ⟨ht.1.le, ht.2.le⟩
  · have := (((hasDerivAt_id' x).const_sub L).pow 2).const_mul (p ^ 2)
    convert this.hasDerivWithinAt using 1
    push_cast; ring
  · have heq' : Q x = p ^ 2 * (L - x) ^ 2 := heq
    have hr : 0 < L - x := by linarith [hx.2]
    have hs : √(Q x) = p * (L - x) := by
      rw [heq', show p ^ 2 * (L - x) ^ 2 = (p * (L - x)) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    have hx1 : t1 ≤ x := by linarith [hx.1, ht2.1]
    have halg := node_alg_upper hr le_rfl (by rw [← hcm]; nlinarith) hp1 hκ
      (hnear x ⟨hx1, hx.2.le⟩)
    have hA : 0 < -(2 * h x - 2 * (mn + mp) * p + 2 * p ^ 2) := by
      refine pos_of_mul_pos_right (a := (L - x) ^ 2) ?_ (sq_nonneg _)
      have e : (L - x) ^ 2 * -(2 * h x - 2 * (mn + mp) * p + 2 * p ^ 2) =
          -(2 * (L - x) ^ 2 * h x - 2 * (mn + mp) * (L - x) * (p * (L - x)) +
            2 * (p * (L - x)) ^ 2 + κ * (L - x) ^ 2) + κ * (L - x) ^ 2 := by ring
      rw [e]
      linarith [mul_pos hκpos (pow_pos hr 2)]
    change 2 * G x - 2 * c * √(Q x) < -(2 * p ^ 2 * (L - x))
    rw [hs, hGh x ⟨by linarith, hx.2.le⟩, hcm]
    have e2 : -(2 * p ^ 2 * (L - x)) - (2 * ((L - x) * h x) - 2 * (mn + mp) * (p * (L - x))) =
        (L - x) * -(2 * h x - 2 * (mn + mp) * p + 2 * p ^ 2) := by ring
    linarith [mul_pos hr hA]

private lemma seg_node_lower {G Q h : ℝ → ℝ} {c L mn mp p : ℝ} (hL : 0 < L) (hmnp : mn < mp)
    (hcm : c = mn + mp) (hp0 : 0 < p) (hp1 : p < mn)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGh : ∀ t ∈ Icc 0 L, G t = (L - t) * h t) (hh : ContinuousAt h L) (hhL : h L = mn * mp)
    (hQpos : ∀ t ∈ Ioo 0 L, 0 < Q t) :
    ∀ᶠ t in 𝓝[<] L, p ^ 2 * (L - t) ^ 2 ≤ Q t := by
  set κ := (mn - p) * (mp - mn) with hκ
  have hκpos : 0 < κ := by rw [hκ]; exact mul_pos (by linarith) (by linarith)
  have hlt : mn * mp - κ / 2 < h L := by rw [hhL]; linarith
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.1 (hh.eventually (lt_mem_nhds hlt))
  set t1 := max (L - δ / 2) (L / 2) with ht1
  have ht1L : t1 < L := max_lt (by linarith) (by linarith)
  have ht10 : 0 < t1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hnear : ∀ x ∈ Icc t1 L, mn * mp - κ / 2 < h x := fun x hx => hδh (by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hx.1, hx.2, le_max_left (L - δ / 2) (L / 2)])
  obtain ⟨t2, ht2, hQt2⟩ : ∃ t2 ∈ Ico t1 L, p ^ 2 * (L - t2) ^ 2 ≤ Q t2 := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    set W : ℝ → ℝ := fun s => Q s / (L - s) ^ 2 + κ * Real.log (L - s) with hW
    have hWd : ∀ x ∈ Ioo 0 L, HasDerivAt W
        (((2 * G x - 2 * c * √(Q x)) * (L - x) + 2 * Q x - κ * (L - x) ^ 2) / (L - x) ^ 3) x :=
      fun x hx => hasDerivAt_ratio_log (hQd x hx.1.le) hx.2
    set Y1 := Q t1 / (L - t1) ^ 2 with hY1
    have hY1pos : 0 ≤ Y1 := div_nonneg (hQpos t1 ⟨ht10, ht1L⟩).le (sq_nonneg _)
    set e := Real.exp (-(p ^ 2 / κ) - 1) with he
    have he1 : e < 1 := by
      have h0 : -(p ^ 2 / κ) - 1 < 0 := by have := div_nonneg (sq_nonneg p) hκpos.le; linarith
      calc e = Real.exp (-(p ^ 2 / κ) - 1) := he
        _ < Real.exp 0 := Real.exp_lt_exp.2 h0
        _ = 1 := Real.exp_zero
    have he0 : 0 < e := Real.exp_pos _
    set ts := L - (L - t1) * e with hts
    have hts1 : t1 < ts := by rw [hts]; nlinarith
    have htsL : ts < L := by rw [hts]; nlinarith
    have hsub : Icc t1 ts ⊆ Ioo 0 L := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmono : MonotoneOn W (Icc t1 ts) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hWd x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => ?_) (fun x hx => ?_) <;> rw [interior_Icc] at hx
      · exact (hWd x (hsub (Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
      · rw [(hWd x (hsub (Ioo_subset_Icc_self hx))).deriv]
        have hxL : x < L := by linarith [hx.2]
        have hr : 0 < L - x := by linarith
        refine div_nonneg ?_ (by positivity)
        have hQx := hQpos x (hsub (Ioo_subset_Icc_self hx))
        have hsq : √(Q x) ^ 2 = Q x := Real.sq_sqrt hQx.le
        have hs1 : √(Q x) ≤ p * (L - x) := by
          have := hcon x ⟨hx.1.le, hxL⟩
          calc √(Q x) ≤ √((p * (L - x)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = p * (L - x) := Real.sqrt_sq (by positivity)
        have halg := node_alg_lower hr hs1 hp1 hmnp hκ (hnear x ⟨hx.1.le, hxL.le⟩)
        rw [hGh x ⟨by linarith [hx.1], hxL.le⟩, hcm]
        nlinarith
    have hle := hmono ⟨le_rfl, hts1.le⟩ ⟨hts1.le, le_rfl⟩ hts1.le
    have hlog : Real.log (L - ts) = Real.log (L - t1) + (-(p ^ 2 / κ) - 1) := by
      rw [show L - ts = (L - t1) * e by rw [hts]; ring, Real.log_mul (by linarith) he0.ne',
        he, Real.log_exp]
    have hYs : Q ts / (L - ts) ^ 2 < p ^ 2 := by
      rw [div_lt_iff₀ (by nlinarith)]
      exact hcon ts ⟨hts1.le, htsL⟩
    simp only [hW] at hle
    rw [hlog] at hle
    have hκY : κ * (p ^ 2 / κ) = p ^ 2 := by field_simp
    nlinarith
  filter_upwards [Ioo_mem_nhdsLT ht2.2] with t ht
  refine image_le_of_deriv_right_lt_deriv_boundary' (a := t2) (b := L)
    (f := fun s => p ^ 2 * (L - s) ^ 2) (f' := fun s => -(2 * p ^ 2 * (L - s))) (B := Q)
    (B' := fun s => 2 * G s - 2 * c * √(Q s)) (by fun_prop) (fun x _ => ?_) hQt2
    (fun x hx => (hQd x (by linarith [hx.1, ht2.1])).continuousAt.continuousWithinAt)
    (fun x hx => (hQd x (by linarith [hx.1, ht2.1])).hasDerivWithinAt)
    (fun x hx heq => ?_) ⟨ht.1.le, ht.2.le⟩
  · have := (((hasDerivAt_id' x).const_sub L).pow 2).const_mul (p ^ 2)
    convert this.hasDerivWithinAt using 1
    push_cast; ring
  · have heq' : p ^ 2 * (L - x) ^ 2 = Q x := heq
    have hr : 0 < L - x := by linarith [hx.2]
    have hs : √(Q x) = p * (L - x) := by
      rw [← heq', show p ^ 2 * (L - x) ^ 2 = (p * (L - x)) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    have hx1 : t1 ≤ x := by linarith [hx.1, ht2.1]
    have halg := node_alg_lower hr le_rfl hp1 hmnp hκ (hnear x ⟨hx1, hx.2.le⟩)
    have hA : 0 < 2 * h x - 2 * (mn + mp) * p + 2 * p ^ 2 := by
      by_contra hA
      rw [not_lt] at hA
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (L - x)) hA,
        mul_pos hκpos (pow_pos hr 2)]
    change -(2 * p ^ 2 * (L - x)) < 2 * G x - 2 * c * √(Q x)
    rw [hs, hGh x ⟨by linarith, hx.2.le⟩, hcm]
    nlinarith [mul_pos hr hA]

/-! ### From a slope function to the wave profile -/

private lemma exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 :=
  calc Real.exp (-x) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

private lemma wave_of_slope {Di Dg lambda c : ℝ} {P q P' : ℝ → ℝ}
    (hq : ∀ v ∈ Ioo (0 : ℝ) 1, q v < 0) (hqc : ∀ v ∈ Ioo (0 : ℝ) 1, ContinuousAt q v)
    (hP : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' v) v)
    (hflux : ∀ v ∈ Ioo (0 : ℝ) 1, diffusivity Di Dg v * q v = P v)
    (hode : ∀ v ∈ Ioo (0 : ℝ) 1, P' v * q v = -c * q v - reaction lambda v)
    {a C : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hC : 0 < C) (h0 : ∀ v ∈ Ioc 0 a, -q v ≤ C * v)
    {b C' : ℝ} (hb : b ∈ Ioo a 1) (hC' : 0 < C') (h1 : ∀ v ∈ Ico b 1, -q v ≤ C' * (1 - v)) :
    ∃ u : ℝ → ℝ, IsSmoothWaveProfile Di Dg lambda c u ∧ Antitone u ∧
      (∀ z : ℝ, 0 ≤ u z) ∧ Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0) := by
  set r : ℝ → ℝ := fun v => (q v)⁻¹ with hr
  have hrc : ContinuousOn r (Ioo 0 1) := fun v hv =>
    ((hqc v hv).inv₀ (hq v hv).ne).continuousWithinAt
  have hsub : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, uIcc v w ⊆ Ioo 0 1 :=
    fun v hv w hw => ordConnected_Ioo.uIcc_subset hv hw
  have hint : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable r MeasureTheory.volume v w :=
    fun v hv w hw => (hrc.mono (hsub v hv w hw)).intervalIntegrable
  set Z : ℝ → ℝ := fun v => ∫ w in a..v, r w with hZ
  have hZd : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt Z (r v) v := fun v hv =>
    intervalIntegral.integral_hasDerivAt_right (hint a ha v hv)
      (hrc.stronglyMeasurableAtFilter isOpen_Ioo v hv) ((hqc v hv).inv₀ (hq v hv).ne)
  have hZanti : StrictAntiOn Z (Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun v hv => (hZd v hv).continuousAt.continuousWithinAt) fun v hv => ?_
    rw [interior_Ioo] at hv
    rw [(hZd v hv).deriv]
    exact inv_lt_zero.2 (hq v hv)
  have hb1 : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hb.1, hb.2⟩
  -- `Z → +∞` at `0`
  have hlim0 : ∀ M : ℝ, ∃ v ∈ Ioo 0 a, M < Z v := by
    intro M
    set v := a * Real.exp (-(C * |M| + 1)) with hv
    have he : Real.exp (-(C * |M| + 1)) < 1 := exp_neg_lt_one (by positivity)
    have hv0 : 0 < v := mul_pos ha.1 (Real.exp_pos _)
    have hva : v < a := by rw [hv]; nlinarith [ha.1]
    have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv0, hva.trans ha.2⟩
    refine ⟨v, ⟨hv0, hva⟩, ?_⟩
    have hle : ∫ w in v..a, C⁻¹ * w⁻¹ ≤ ∫ w in v..a, -r w := by
      refine intervalIntegral.integral_mono_on hva.le ?_ ((hint v hv1 a ha).neg) fun w hw => ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hva.le]
        exact continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun x hx =>
          (hv0.trans_le hx.1).ne')
      · have hw0 : 0 < w := lt_of_lt_of_le hv0 hw.1
        have hw1 : w ∈ Ioo (0 : ℝ) 1 := ⟨hw0, lt_of_le_of_lt hw.2 ha.2⟩
        have hqw := hq w hw1
        have hb := h0 w ⟨hw0, hw.2⟩
        have hinv : (C * w)⁻¹ ≤ (-q w)⁻¹ := inv_anti₀ (by linarith) hb
        simp only [hr]
        rw [mul_inv] at hinv
        rw [← inv_neg]
        exact hinv
    have hcomp : ∫ w in v..a, C⁻¹ * w⁻¹ = C⁻¹ * Real.log (a / v) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hv0 ha.1]
    have hlog : Real.log (a / v) = C * |M| + 1 := by
      rw [hv, div_mul_eq_div_div, div_self ha.1.ne', one_div, ← Real.exp_neg, neg_neg,
        Real.log_exp]
    have hZv : Z v = ∫ w in v..a, -r w := by
      simp only [hZ]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm]
    rw [hZv]
    refine lt_of_lt_of_le ?_ hle
    rw [hcomp, hlog, mul_add, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
    have := le_abs_self M
    have := inv_pos.2 hC
    linarith
  -- `Z → -∞` at `1`
  have hlim1 : ∀ M : ℝ, ∃ v ∈ Ioo b 1, Z v < M := by
    intro M
    set A := C' * (|M| + |Z b|) + 1 with hA
    have hA0 : 0 < A := by rw [hA]; positivity
    set v := 1 - (1 - b) * Real.exp (-A) with hv
    have he : Real.exp (-A) < 1 := exp_neg_lt_one hA0
    have hb0 : 0 < 1 - b := by linarith [hb.2]
    have hv1 : v < 1 := by rw [hv]; nlinarith [Real.exp_pos (-A)]
    have hvb : b < v := by rw [hv]; nlinarith
    have hvI : v ∈ Ioo (0 : ℝ) 1 := ⟨hb1.1.trans hvb, hv1⟩
    refine ⟨v, ⟨hvb, hv1⟩, ?_⟩
    have hle : ∫ w in b..v, r w ≤ ∫ w in b..v, -(C'⁻¹ * (1 - w)⁻¹) := by
      refine intervalIntegral.integral_mono_on hvb.le (hint b hb1 v hvI) ?_ fun w hw => ?_
      · refine (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_)).neg
          |>.intervalIntegrable
        rw [uIcc_of_le hvb.le] at hx
        linarith [hx.2]
      · have hw1 : w ∈ Ioo (0 : ℝ) 1 := ⟨hb1.1.trans_le hw.1, lt_of_le_of_lt hw.2 hv1⟩
        have hqw := hq w hw1
        have hb' := h1 w ⟨hw.1, hw1.2⟩
        have h1w : 0 < 1 - w := by linarith [hw1.2]
        have hinv : (C' * (1 - w))⁻¹ ≤ (-q w)⁻¹ := inv_anti₀ (by linarith) hb'
        rw [mul_inv] at hinv
        simp only [hr]
        rw [show (q w)⁻¹ = -(-q w)⁻¹ by rw [inv_neg, neg_neg]]
        linarith
    have hcomp : ∫ w in b..v, -(C'⁻¹ * (1 - w)⁻¹) = -(C'⁻¹ * A) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x => x⁻¹) 1,
        integral_inv_of_pos (by linarith) hb0]
      congr 2
      rw [show 1 - v = (1 - b) * Real.exp (-A) by rw [hv]; ring, div_mul_eq_div_div,
        div_self hb0.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hZv : Z v = Z b + ∫ w in b..v, r w := by
      simp only [hZ]
      rw [intervalIntegral.integral_add_adjacent_intervals (hint a ha b hb1) (hint b hb1 v hvI)]
    rw [hZv]
    have h2 : C'⁻¹ * A = |M| + |Z b| + C'⁻¹ := by
      rw [hA, mul_add, ← mul_assoc, inv_mul_cancel₀ hC'.ne', one_mul, mul_one]
    have := neg_abs_le M
    have := le_abs_self (Z b)
    have := inv_pos.2 hC'
    linarith
  have hsurj : ∀ z : ℝ, ∃ v ∈ Ioo (0 : ℝ) 1, Z v = z := by
    intro z
    obtain ⟨v1, hv1, hz1⟩ := hlim0 z
    obtain ⟨v2, hv2, hz2⟩ := hlim1 z
    have h12 : v1 ≤ v2 := by linarith [hv1.2, hb.1, hv2.1]
    have hIcc : Icc v1 v2 ⊆ Ioo 0 1 := fun x hx =>
      ⟨hv1.1.trans_le hx.1, lt_of_le_of_lt hx.2 hv2.2⟩
    obtain ⟨v, hv, hZv⟩ := intermediate_value_Icc' h12
      (fun x hx => (hZd x (hIcc hx)).continuousAt.continuousWithinAt) ⟨hz2.le, hz1.le⟩
    exact ⟨v, hIcc hv, hZv⟩
  choose u hu hZu using hsurj
  have hleft : ∀ v ∈ Ioo (0 : ℝ) 1, u (Z v) = v := fun v hv =>
    hZanti.injOn (hu (Z v)) hv (hZu (Z v))
  have hanti : StrictAnti u := by
    intro z1 z2 h12
    by_contra hcon
    rw [not_lt] at hcon
    have := hZanti.antitoneOn (hu z1) (hu z2) hcon
    rw [hZu, hZu] at this
    linarith
  have hucont : ∀ z, ContinuousAt u z := by
    intro z
    have hmono : MonotoneOn (fun y => -u y) univ := fun x _ y _ hxy =>
      neg_le_neg (hanti.antitone hxy)
    have himg : Ioo (-1 : ℝ) 0 ⊆ (fun y => -u y) '' univ := by
      intro y hy
      refine ⟨Z (-y), trivial, ?_⟩
      simp only
      rw [hleft (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩, neg_neg]
    have h := continuousAt_of_monotoneOn_of_image_mem_nhds hmono univ_mem
      (mem_of_superset (Ioo_mem_nhds (by linarith [(hu z).2]) (by linarith [(hu z).1])) himg)
    simpa using h.neg
  have hud : ∀ z, HasDerivAt u (q (u z)) z := by
    intro z
    have := HasDerivAt.of_local_left_inverse (hucont z) (hZd (u z) (hu z))
      (inv_ne_zero (hq (u z) (hu z)).ne) (Eventually.of_forall hZu)
    simpa [hr] using this
  have hderiv : deriv u = fun z => q (u z) := funext fun z => (hud z).deriv
  refine ⟨u, ⟨?_, fun z => ?_⟩, hanti.antitone, fun z => (hu z).1.le, ?_, ?_⟩
  · refine contDiff_one_iff_deriv.2 ⟨fun z => (hud z).differentiableAt, ?_⟩
    rw [hderiv, continuous_iff_continuousAt]
    exact fun z => ContinuousAt.comp (g := q) (hqc (u z) (hu z)) (hucont z)
  · have hfun : (fun y => diffusivity Di Dg (u y) * deriv u y) = fun y => P (u y) := by
      funext y
      rw [hderiv]
      exact hflux (u y) (hu y)
    rw [hfun, hderiv]
    have := (hP (u z) (hu z)).comp z (hud z)
    rw [hode (u z) (hu z)] at this
    exact this
  · refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
    · set v := max a' (1 / 2) with hv
      have hvI : v ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt ha' (by norm_num)⟩
      filter_upwards [eventually_lt_atBot (Z v)] with z hz
      refine lt_of_le_of_lt (le_max_left a' (1 / 2)) ?_
      by_contra hcon
      rw [not_lt] at hcon
      have := hZanti.antitoneOn (hu z) hvI hcon
      rw [hZu] at this
      linarith
    · exact Eventually.of_forall fun z => (hu z).2.trans ha'
  · refine tendsto_order.2 ⟨fun a' ha' => Eventually.of_forall fun z => ha'.trans (hu z).1,
      fun a' ha' => ?_⟩
    set v := min a' (1 / 2) with hv
    have hvI : v ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min ha' (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    filter_upwards [eventually_gt_atTop (Z v)] with z hz
    refine lt_of_lt_of_le ?_ (min_le_left a' (1 / 2))
    by_contra hcon
    rw [not_lt] at hcon
    have := hZanti.antitoneOn hvI (hu z) hcon
    rw [hZu] at this
    linarith

/-! ### Assembling a segment -/

private lemma exists_segment {G g h : ℝ → ℝ} {c L m : ℝ} (hc : 0 < c) (hL : 0 < L) (hm : 0 < m)
    (hG : Continuous G) (hG0 : ∀ t ≤ 0, G t = 0)
    (hGg : ∀ t ∈ Icc 0 L, G t = t * g t) (hGh : ∀ t ∈ Icc 0 L, G t = (L - t) * h t)
    (hg : ContinuousAt g 0) (hgm : g 0 = m ^ 2 + c * m)
    (hGpos : ∀ t ∈ Ioo 0 L, 0 < G t) (hh : ∀ t ∈ Ico 0 L, h t < c ^ 2 / 4) :
    ∃ Q : ℝ → ℝ, Q 0 = 0 ∧ Q L = 0 ∧ (∀ t ∈ Ioo 0 L, 0 < Q t) ∧
      (∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t) ∧
      (∀ t ∈ Icc 0 L, Q t ≤ (c / 2) ^ 2 * (L - t) ^ 2) ∧
      Tendsto (fun t => √(Q t) / t) (𝓝[>] 0) (𝓝 m) := by
  obtain ⟨Q, hQ0, hQd⟩ := exists_sqrt_ode hG hG0 hc
  have hpos := seg_pos hQ0 hQd hGpos
  have hbar := seg_barrier hc hQ0 hQd hGh hh
  refine ⟨Q, hQ0, le_antisymm ?_ ?_, hpos, hQd, hbar, seg_saddle hc hm hL hQ0 hQd hGg hg hgm⟩
  · simpa using hbar L ⟨hL.le, le_rfl⟩
  · exact ge_of_tendsto ((hQd L hL.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT hL] with t ht using (hpos t ht).le)

private lemma seg_node {G Q h : ℝ → ℝ} {c L mn mp : ℝ} (hL : 0 < L) (hmn : 0 < mn)
    (hmnp : mn < mp) (hcm : c = mn + mp)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGh : ∀ t ∈ Icc 0 L, G t = (L - t) * h t) (hh : ContinuousAt h L) (hhL : h L = mn * mp)
    (hQpos : ∀ t ∈ Ioo 0 L, 0 < Q t) (hbar : ∀ t ∈ Icc 0 L, Q t ≤ (c / 2) ^ 2 * (L - t) ^ 2) :
    Tendsto (fun t => √(Q t) / (L - t)) (𝓝[<] L) (𝓝 mn) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set p := (max a 0 + mn) / 2 with hp
    have hp0 : 0 < p := by have := le_max_right a 0; rw [hp]; linarith
    have hpm : p < mn := by have := max_lt ha hmn; rw [hp]; linarith
    have hap : a < p := by
      have := le_max_left a 0; have := max_lt ha hmn; rw [hp]; linarith
    filter_upwards [seg_node_lower hL hmnp hcm hp0 hpm hQd hGh hh hhL hQpos,
      Ioo_mem_nhdsLT hL] with t h1 ht
    exact lt_of_lt_of_le hap (le_sqrt_div_of_le hp0.le (by linarith [ht.2]) h1)
  · set p := min ((mn + a) / 2) (c / 2) with hp
    have hp1 : mn < p := lt_min (by linarith) (by rw [hcm]; linarith)
    have hp2 : p ≤ c / 2 := min_le_right _ _
    have hpa : p < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [seg_node_upper hL hmn hcm hp1 hp2 hQd hGh hh hhL hQpos hbar,
      Ioo_mem_nhdsLT hL] with t h1 ht
    exact lt_of_le_of_lt (sqrt_div_le_of_le (by linarith) (by linarith [ht.2]) h1) hpa

private lemma exists_saddle_root {c g : ℝ} (hc : 0 < c) (hg : 0 < g) :
    ∃ m, 0 < m ∧ g = m ^ 2 + c * m := by
  have h := Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 * g by positivity)
  have hlt : c < √(c ^ 2 + 4 * g) := by rw [Real.lt_sqrt hc.le]; linarith
  exact ⟨(-c + √(c ^ 2 + 4 * g)) / 2, by linarith, by linear_combination (-1 / 4 : ℝ) * h⟩

private lemma exists_node_roots {c f : ℝ} (hc : 0 < c) (hf : 0 < f) (hfc : f < c ^ 2 / 4) :
    ∃ mn mp, 0 < mn ∧ mn < mp ∧ c = mn + mp ∧ f = mn * mp := by
  have hS2 : √(c ^ 2 - 4 * f) ^ 2 = c ^ 2 - 4 * f := Real.sq_sqrt (by linarith)
  have hS0 : 0 < √(c ^ 2 - 4 * f) := Real.sqrt_pos.2 (by linarith)
  have hSc : √(c ^ 2 - 4 * f) < c := by rw [Real.sqrt_lt' hc]; linarith
  exact ⟨(c - √(c ^ 2 - 4 * f)) / 2, (c + √(c ^ 2 - 4 * f)) / 2, by linarith, by linarith,
    by ring, by linear_combination (1 / 4 : ℝ) * hS2⟩

private lemma tendsto_const_sub_nhdsLT (a : ℝ) :
    Tendsto (fun u => a - u) (𝓝[<] a) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Continuous.tendsto' (f := fun u : ℝ => a - u) (by fun_prop) a 0 (sub_self a)).mono_left
      nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with u (hu : u < a) using sub_pos.2 hu)

private lemma tendsto_sub_const_nhdsGT (a : ℝ) :
    Tendsto (fun u => u - a) (𝓝[>] a) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Continuous.tendsto' (f := fun u : ℝ => u - a) (by fun_prop) a 0 (sub_self a)).mono_left
      nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with u (hu : a < u) using sub_pos.2 hu)

private lemma tendsto_sub_const_nhdsLT (a b : ℝ) :
    Tendsto (fun u => u - a) (𝓝[<] b) (𝓝[<] (b - a)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Continuous.tendsto' (f := fun u : ℝ => u - a) (by fun_prop) b (b - a) rfl).mono_left
      nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with u (hu : u < b) using
      show u - a < b - a by linarith)

private lemma tendsto_const_sub_nhdsGT (a b : ℝ) :
    Tendsto (fun u => a - u) (𝓝[>] b) (𝓝[<] (a - b)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Continuous.tendsto' (f := fun u : ℝ => a - u) (by fun_prop) b (a - b) rfl).mono_left
      nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with u (hu : b < u) using
      show a - u < a - b by linarith)

/-! ### Gluing the three segments -/

private lemma wave_of_segments {Di Dg lambda c E α β K m mC mn mp : ℝ} {F QA QB QC : ℝ → ℝ}
    (hc0 : 0 < c) (hE0 : 0 < E) (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1)
    (hD : ∀ u, diffusivity Di Dg u = 3 * E * (u - α) * (u - β)) (hK : K = 3 * lambda * E)
    (hFDR : ∀ u, F u = diffusivity Di Dg u * reaction lambda u)
    (hm0 : 0 < m) (hm : K * (β - α) * α * (1 - α) = m ^ 2 + c * m)
    (hmn0 : 0 < mn) (hcm : c = mn + mp) (hf : K * (β - α) * β * (1 - β) = mn * mp)
    (hQA0 : QA 0 = 0) (hQApos : ∀ t ∈ Ioo 0 α, 0 < QA t)
    (hQAd : ∀ t, 0 ≤ t → HasDerivAt QA (2 * F (α - max t 0) - 2 * c * √(QA t)) t)
    (hQAbar : ∀ t ∈ Icc 0 α, QA t ≤ (c / 2) ^ 2 * (α - t) ^ 2)
    (hQAs : Tendsto (fun t => √(QA t) / t) (𝓝[>] 0) (𝓝 m))
    (hQBL : QB (β - α) = 0) (hQBpos : ∀ t ∈ Ioo 0 (β - α), 0 < QB t)
    (hQBd : ∀ t, 0 ≤ t → HasDerivAt QB (2 * -F (α + max t 0) - 2 * c * √(QB t)) t)
    (hQBs : Tendsto (fun t => √(QB t) / t) (𝓝[>] 0) (𝓝 m))
    (hQBn : Tendsto (fun t => √(QB t) / (β - α - t)) (𝓝[<] (β - α)) (𝓝 mn))
    (hQCpos : ∀ t ∈ Ioo 0 (1 - β), 0 < QC t)
    (hQCd : ∀ t, 0 ≤ t → HasDerivAt QC (2 * F (1 - max t 0) - 2 * c * √(QC t)) t)
    (hmC0 : 0 < mC) (hQCs : Tendsto (fun t => √(QC t) / t) (𝓝[>] 0) (𝓝 mC))
    (hQCn : Tendsto (fun t => √(QC t) / (1 - β - t)) (𝓝[<] (1 - β)) (𝓝 mn)) :
    ∃ u : ℝ → ℝ, IsSmoothWaveProfile Di Dg lambda c u ∧ Antitone u ∧
      (∀ z : ℝ, 0 ≤ u z) ∧ Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0) := by
  have hDc : Continuous (diffusivity Di Dg) := by unfold diffusivity; fun_prop
  -- the flux `P = D(u) u'` as a function of `u`
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun u => if u ≤ α then -√(QA (α - u))
      else if u ≤ β then √(QB (u - α)) else -√(QC (1 - u)) := ⟨_, rfl⟩
  have hPA : ∀ u, u ≤ α → P u = -√(QA (α - u)) := fun u hu => by
    rw [hP]; simp [hu]
  have hPB : ∀ u, α < u → u ≤ β → P u = √(QB (u - α)) := fun u h1 h2 => by
    rw [hP]; simp [not_le.2 h1, h2]
  have hPC : ∀ u, β < u → P u = -√(QC (1 - u)) := fun u hu => by
    rw [hP]; simp [not_le.2 (hαβ.trans hu), not_le.2 hu]
  have hPα : P α = 0 := by rw [hPA α le_rfl, sub_self, hQA0, Real.sqrt_zero, neg_zero]
  have hPβ : P β = 0 := by rw [hPB β hαβ le_rfl, hQBL, Real.sqrt_zero]
  have hPneg1 : ∀ u ∈ Ioo 0 α, P u < 0 := fun u hu => by
    rw [hPA u hu.2.le]
    exact neg_neg_of_pos (Real.sqrt_pos.2 (hQApos _ ⟨by linarith [hu.2], by linarith [hu.1]⟩))
  have hPpos2 : ∀ u ∈ Ioo α β, 0 < P u := fun u hu => by
    rw [hPB u hu.1 hu.2.le]
    exact Real.sqrt_pos.2 (hQBpos _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hPneg3 : ∀ u ∈ Ioo β 1, P u < 0 := fun u hu => by
    rw [hPC u hu.1]
    exact neg_neg_of_pos (Real.sqrt_pos.2 (hQCpos _ ⟨by linarith [hu.2], by linarith [hu.1]⟩))
  obtain ⟨P', hP'⟩ : ∃ P' : ℝ → ℝ, P' = fun u => if u = α then m else if u = β then -mn
      else -c - F u / P u := ⟨_, rfl⟩
  have hP'α : P' α = m := by rw [hP']; simp
  have hP'β : P' β = -mn := by rw [hP']; simp [hαβ.ne']
  have hP'o : ∀ u, u ≠ α → u ≠ β → P' u = -c - F u / P u := fun u h1 h2 => by
    rw [hP']; simp [h1, h2]
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun u => if u = α then m / (3 * E * (α - β))
      else if u = β then -mn / (3 * E * (β - α)) else P u / diffusivity Di Dg u := ⟨_, rfl⟩
  have hqα : q α = m / (3 * E * (α - β)) := by rw [hq]; simp
  have hqβ : q β = -mn / (3 * E * (β - α)) := by
    rw [hq]; simp [hαβ.ne']
  have hqo : ∀ u, u ≠ α → u ≠ β → q u = P u / diffusivity Di Dg u := fun u h1 h2 => by
    rw [hq]; simp [h1, h2]
  have hDne : ∀ u, u ≠ α → u ≠ β → diffusivity Di Dg u ≠ 0 := fun u h1 h2 => by
    rw [hD]; exact mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.2 h1)) (sub_ne_zero.2 h2)
  -- derivative of the flux
  have hPd1 : ∀ v ∈ Ioo 0 α, HasDerivAt P (P' v) v := by
    intro v hv
    have hpos : 0 < QA (α - v) := hQApos _ ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have h1 : HasDerivAt (fun y => QA (α - y))
        ((2 * F (α - max (α - v) 0) - 2 * c * √(QA (α - v))) * -1) v :=
      (hQAd (α - v) (by linarith [hv.2])).comp v ((hasDerivAt_id' v).const_sub α)
    have hloc : P =ᶠ[𝓝 v] fun y => -√(QA (α - y)) := by
      filter_upwards [Iio_mem_nhds hv.2] with y hy using hPA y (le_of_lt hy)
    refine ((h1.sqrt hpos.ne').neg.congr_of_eventuallyEq hloc).congr_deriv ?_
    have hw : 0 < √(QA (α - v)) := Real.sqrt_pos.2 hpos
    rw [hP'o v (ne_of_lt hv.2) (ne_of_lt (hv.2.trans hαβ)), max_eq_left (by linarith [hv.2]),
      sub_sub_cancel, hPA v hv.2.le]
    field_simp
    ring
  have hPd2 : ∀ v ∈ Ioo α β, HasDerivAt P (P' v) v := by
    intro v hv
    have hpos : 0 < QB (v - α) := hQBpos _ ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1 : HasDerivAt (fun y => QB (y - α))
        ((2 * -F (α + max (v - α) 0) - 2 * c * √(QB (v - α))) * 1) v :=
      (hQBd (v - α) (by linarith [hv.1])).comp v ((hasDerivAt_id' v).sub_const α)
    have hloc : P =ᶠ[𝓝 v] fun y => √(QB (y - α)) := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with y hy using hPB y hy.1 hy.2.le
    refine ((h1.sqrt hpos.ne').congr_of_eventuallyEq hloc).congr_deriv ?_
    have hw : 0 < √(QB (v - α)) := Real.sqrt_pos.2 hpos
    rw [hP'o v (ne_of_gt hv.1) (ne_of_lt hv.2), max_eq_left (by linarith [hv.1]),
      show α + (v - α) = v by ring, hPB v hv.1 hv.2.le]
    field_simp
    ring
  have hPd3 : ∀ v ∈ Ioo β 1, HasDerivAt P (P' v) v := by
    intro v hv
    have hpos : 0 < QC (1 - v) := hQCpos _ ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have h1 : HasDerivAt (fun y => QC (1 - y))
        ((2 * F (1 - max (1 - v) 0) - 2 * c * √(QC (1 - v))) * -1) v :=
      (hQCd (1 - v) (by linarith [hv.2])).comp v ((hasDerivAt_id' v).const_sub 1)
    have hloc : P =ᶠ[𝓝 v] fun y => -√(QC (1 - y)) := by
      filter_upwards [Ioi_mem_nhds hv.1] with y hy using hPC y hy
    refine ((h1.sqrt hpos.ne').neg.congr_of_eventuallyEq hloc).congr_deriv ?_
    have hw : 0 < √(QC (1 - v)) := Real.sqrt_pos.2 hpos
    rw [hP'o v (ne_of_gt (hαβ.trans hv.1)) (ne_of_gt hv.1), max_eq_left (by linarith [hv.2]),
      sub_sub_cancel, hPC v hv.1]
    field_simp
    ring
  have hPdα : HasDerivAt P m α := by
    rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT]
    refine Tendsto.sup ?_ ?_
    · refine (hQAs.comp (tendsto_const_sub_nhdsLT α)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : u < α)
      rw [Function.comp_apply, slope_def_field, hPα, hPA u hu.le,
        div_eq_div_iff (sub_ne_zero.2 hu.ne') (sub_ne_zero.2 hu.ne)]
      ring
    · refine (hQBs.comp (tendsto_sub_const_nhdsGT α)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hαβ] with u hu
      rw [Function.comp_apply, slope_def_field, hPα, hPB u hu.1 hu.2.le, sub_zero]
  have hPdβ : HasDerivAt P (-mn) β := by
    rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT]
    refine Tendsto.sup ?_ ?_
    · refine (hQBn.comp (tendsto_sub_const_nhdsLT α β)).neg.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hαβ] with u hu
      change -(√(QB (u - α)) / (β - α - (u - α))) = slope P β u
      rw [slope_def_field, hPβ, hPB u hu.1 hu.2.le, sub_zero, ← neg_div,
        div_eq_div_iff (by linarith [hu.2]) (sub_ne_zero.2 hu.2.ne)]
      ring
    · refine (hQCn.comp (tendsto_const_sub_nhdsGT 1 β)).neg.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hβ1] with u hu
      change -(√(QC (1 - u)) / (1 - β - (1 - u))) = slope P β u
      rw [slope_def_field, hPβ, hPC u hu.1, sub_zero, show 1 - β - (1 - u) = u - β by ring,
        neg_div]
  have hPd : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' v) v := by
    intro v hv
    rcases lt_trichotomy v α with h | h | h
    · exact hPd1 v ⟨hv.1, h⟩
    · rw [h, hP'α]; exact hPdα
    · rcases lt_trichotomy v β with h' | h' | h'
      · exact hPd2 v ⟨h, h'⟩
      · rw [h', hP'β]; exact hPdβ
      · exact hPd3 v ⟨h', hv.2⟩
  -- the slope `q = u'` as a function of `u`
  have hqneg : ∀ v ∈ Ioo (0 : ℝ) 1, q v < 0 := by
    intro v hv
    rcases lt_trichotomy v α with h | h | h
    · rw [hqo v h.ne (h.trans hαβ).ne, hD]
      exact div_neg_of_neg_of_pos (hPneg1 v ⟨hv.1, h⟩) (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by linarith))
    · rw [h, hqα]
      exact div_neg_of_pos_of_neg hm0 (mul_neg_of_pos_of_neg (by positivity) (by linarith))
    · rcases lt_trichotomy v β with h' | h' | h'
      · rw [hqo v h.ne' h'.ne, hD]
        exact div_neg_of_pos_of_neg (hPpos2 v ⟨h, h'⟩)
          (mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith)) (by linarith))
      · rw [h', hqβ]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos hmn0) (mul_pos (by positivity) (by linarith))
      · rw [hqo v (hαβ.trans h').ne' h'.ne', hD]
        exact div_neg_of_neg_of_pos (hPneg3 v ⟨h', hv.2⟩)
          (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith))
  have hflux : ∀ v ∈ Ioo (0 : ℝ) 1, diffusivity Di Dg v * q v = P v := by
    intro v _
    by_cases h1 : v = α
    · rw [h1, hD, hPα]; ring
    by_cases h2 : v = β
    · rw [h2, hD, hPβ]; ring
    rw [hqo v h1 h2]
    field_simp [hDne v h1 h2]
  have hode : ∀ v ∈ Ioo (0 : ℝ) 1, P' v * q v = -c * q v - reaction lambda v := by
    intro v hv
    by_cases h1 : v = α
    · rw [h1, hP'α, hqα]
      have hd : 3 * E * (α - β) ≠ 0 := mul_ne_zero (by positivity) (sub_ne_zero.2 hαβ.ne)
      have key : m * m = -c * m - lambda * α * (1 - α) * (3 * E * (α - β)) := by
        linear_combination -hm + (β - α) * α * (1 - α) * hK
      simp only [reaction]
      calc m * (m / (3 * E * (α - β))) = m * m / (3 * E * (α - β)) := by ring
        _ = (-c * m - lambda * α * (1 - α) * (3 * E * (α - β))) / (3 * E * (α - β)) := by
          rw [key]
        _ = -c * (m / (3 * E * (α - β))) - lambda * α * (1 - α) := by
          rw [sub_div, mul_div_cancel_right₀ _ hd, mul_div_assoc]
    by_cases h2 : v = β
    · rw [h2, hP'β, hqβ]
      have hd : 3 * E * (β - α) ≠ 0 := mul_ne_zero (by positivity) (sub_ne_zero.2 hαβ.ne')
      have key : mn * mn = c * mn - lambda * β * (1 - β) * (3 * E * (β - α)) := by
        rw [hcm]; linear_combination hf - (β - α) * β * (1 - β) * hK
      simp only [reaction]
      calc -mn * (-mn / (3 * E * (β - α))) = mn * mn / (3 * E * (β - α)) := by ring
        _ = (c * mn - lambda * β * (1 - β) * (3 * E * (β - α))) / (3 * E * (β - α)) := by
          rw [key]
        _ = -c * (-mn / (3 * E * (β - α))) - lambda * β * (1 - β) := by
          rw [sub_div, mul_div_cancel_right₀ _ hd]; ring
    have hPne : P v ≠ 0 := by
      rcases lt_or_gt_of_ne h1 with h | h
      · exact (hPneg1 v ⟨hv.1, h⟩).ne
      rcases lt_or_gt_of_ne h2 with h' | h'
      · exact (hPpos2 v ⟨h, h'⟩).ne'
      · exact (hPneg3 v ⟨h', hv.2⟩).ne
    rw [hP'o v h1 h2, hqo v h1 h2, hFDR]
    have := hDne v h1 h2
    field_simp
  have hqc : ∀ v ∈ Ioo (0 : ℝ) 1, ContinuousAt q v := by
    intro v hv
    by_cases h1 : v = α
    · rw [h1]
      have hlim := (hasDerivAt_iff_tendsto_slope.1 hPdα).div
        ((Continuous.tendsto (f := fun u => 3 * E * (u - β)) (by fun_prop) α).mono_left
          nhdsWithin_le_nhds) (mul_ne_zero (by positivity) (sub_ne_zero.2 hαβ.ne))
      refine continuousWithinAt_compl_self.1 ?_
      rw [ContinuousWithinAt, hqα]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds hαβ.ne)] with u
        (hu1 : u ≠ α) (hu2 : u ≠ β)
      rw [Pi.div_apply, hqo u hu1 hu2, slope_def_field, hPα, hD, sub_zero, div_div]
      congr 1
      ring
    by_cases h2 : v = β
    · rw [h2]
      have hlim := (hasDerivAt_iff_tendsto_slope.1 hPdβ).div
        ((Continuous.tendsto (f := fun u => 3 * E * (u - α)) (by fun_prop) β).mono_left
          nhdsWithin_le_nhds) (mul_ne_zero (by positivity) (sub_ne_zero.2 hαβ.ne'))
      refine continuousWithinAt_compl_self.1 ?_
      rw [ContinuousWithinAt, hqβ]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds hαβ.ne')] with u
        (hu1 : u ≠ β) (hu2 : u ≠ α)
      rw [Pi.div_apply, hqo u hu2 hu1, slope_def_field, hPβ, hD, sub_zero, div_div]
      congr 1
      ring
    have hev : q =ᶠ[𝓝 v] fun u => P u / diffusivity Di Dg u := by
      filter_upwards [compl_singleton_mem_nhds h1, compl_singleton_mem_nhds h2] with u hu1 hu2
        using hqo u hu1 hu2
    exact ((hPd v hv).continuousAt.div hDc.continuousAt (hDne v h1 h2)).congr hev.symm
  -- linear bounds on `-q` near the two ends
  obtain ⟨Dm, hDm⟩ : ∃ x : ℝ, x = 3 * E * (α / 2) * (β - α / 2) := ⟨_, rfl⟩
  have hDm0 : 0 < Dm := by
    rw [hDm]; exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have h0 : ∀ v ∈ Ioc 0 (α / 2), -q v ≤ c / (2 * Dm) * v := by
    intro v hv
    have hvα : v < α := by linarith [hv.2]
    have hsq : √(QA (α - v)) ≤ c / 2 * v := by
      have := hQAbar (α - v) ⟨by linarith, by linarith [hv.1]⟩
      calc √(QA (α - v)) ≤ √((c / 2 * v) ^ 2) := Real.sqrt_le_sqrt (by
            rw [show (c / 2 * v) ^ 2 = (c / 2) ^ 2 * (α - (α - v)) ^ 2 by ring]; exact this)
        _ = c / 2 * v := Real.sqrt_sq (mul_nonneg (by positivity) hv.1.le)
    have hDv : Dm ≤ diffusivity Di Dg v := by
      rw [hD, hDm]
      have h1 : α / 2 * (β - α / 2) ≤ (α - v) * (β - v) :=
        mul_le_mul (by linarith [hv.2]) (by linarith [hv.2]) (by linarith) (by linarith)
      calc 3 * E * (α / 2) * (β - α / 2) = 3 * E * (α / 2 * (β - α / 2)) := by ring
        _ ≤ 3 * E * ((α - v) * (β - v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 3 * E * (v - α) * (v - β) := by ring
    rw [hqo v hvα.ne (hvα.trans hαβ).ne, hPA v hvα.le, neg_div, neg_neg]
    calc √(QA (α - v)) / diffusivity Di Dg v ≤ c / 2 * v / diffusivity Di Dg v :=
          div_le_div_of_nonneg_right hsq (hDm0.le.trans hDv)
      _ ≤ c / 2 * v / Dm :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) hv.1.le) hDm0 hDv
      _ = c / (2 * Dm) * v := by field_simp
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, √(QC t) / t < mC + 1 := by
    obtain ⟨δ, hδ, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (hQCs.eventually (gt_mem_nhds (lt_add_one mC)))
    exact ⟨δ, hδ, fun t ht => hsub ht⟩
  obtain ⟨b, hb⟩ : ∃ x : ℝ, x = max (1 - δ / 2) ((1 + β) / 2) := ⟨_, rfl⟩
  have hb1 : b < 1 := by rw [hb]; exact max_lt (by linarith) (by linarith)
  have hbβ : (1 + β) / 2 ≤ b := by rw [hb]; exact le_max_right _ _
  have hbδ : 1 - δ / 2 ≤ b := by rw [hb]; exact le_max_left _ _
  obtain ⟨Dm', hDm'⟩ : ∃ x : ℝ, x = 3 * E * ((1 + β) / 2 - α) * ((1 + β) / 2 - β) :=
    ⟨_, rfl⟩
  have hDm'0 : 0 < Dm' := by
    rw [hDm']; exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have h1 : ∀ v ∈ Ico b 1, -q v ≤ (mC + 1) / Dm' * (1 - v) := by
    intro v hv
    have hvβ : β < v := by linarith [hv.1]
    have ht : 1 - v ∈ Ioo 0 δ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hsq : √(QC (1 - v)) ≤ (mC + 1) * (1 - v) := by
      have := hδs _ ht
      rw [div_lt_iff₀ ht.1] at this
      exact this.le
    have hDv : Dm' ≤ diffusivity Di Dg v := by
      rw [hD, hDm']
      have h1 : ((1 + β) / 2 - α) * ((1 + β) / 2 - β) ≤ (v - α) * (v - β) :=
        mul_le_mul (by linarith [hv.1]) (by linarith [hv.1]) (by linarith) (by linarith)
      calc 3 * E * ((1 + β) / 2 - α) * ((1 + β) / 2 - β)
          = 3 * E * (((1 + β) / 2 - α) * ((1 + β) / 2 - β)) := by ring
        _ ≤ 3 * E * ((v - α) * (v - β)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 3 * E * (v - α) * (v - β) := by ring
    rw [hqo v (hαβ.trans hvβ).ne' hvβ.ne', hPC v hvβ, neg_div, neg_neg]
    calc √(QC (1 - v)) / diffusivity Di Dg v ≤ (mC + 1) * (1 - v) / diffusivity Di Dg v :=
          div_le_div_of_nonneg_right hsq (hDm'0.le.trans hDv)
      _ ≤ (mC + 1) * (1 - v) / Dm' :=
          div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith [hv.2])) hDm'0 hDv
      _ = (mC + 1) / Dm' * (1 - v) := by field_simp
  exact wave_of_slope hqneg hqc hPd hflux hode ⟨by linarith, by linarith⟩ (by positivity) h0
    ⟨by linarith, hb1⟩ (div_pos (by linarith) hDm'0) h1

/-- **Smooth monotone travelling waves with sign-changing diffusivity.**
For `lambda > 0` and `Di > 4*Dg > 0`, every speed `c ≥ 2*sqrt(lambda*Di)` admits a smooth,
nonincreasing, nonnegative profile tending to `1` at negative infinity and `0` at positive
infinity. The wave `U(x,t) = u(x - c*t)` solves
`U_t = (D(U) U_x)_x + lambda*U*(1-U)`, with `D = diffusivity Di Dg`.
Here "smooth" means a classical, non-shock-fronted wave: the profile is `C¹` and its flux
has the specified derivative at every real point, including where the diffusivity vanishes.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson,
"Travelling wave solutions in a negative nonlinear diffusion-reaction model",
Journal of Mathematical Biology 81 (2020), 1495–1522, Theorem 1,
https://doi.org/10.1007/s00285-020-01547-1. -/
public theorem exists_smooth_monotone_wave
    (Di Dg lambda c : ℝ) (hlambda : 0 < lambda) (hDg : 0 < Dg) (hDi : 4 * Dg < Di)
    (hc : 2 * Real.sqrt (lambda * Di) ≤ c) :
    ∃ u : ℝ → ℝ, IsSmoothWaveProfile Di Dg lambda c u ∧ Antitone u ∧
      (∀ z : ℝ, 0 ≤ u z) ∧ Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0)
    := by
  have hDi0 : 0 < Di := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Di - Dg := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; linarith
  have hEDi : E < Di := by rw [hE]; linarith
  have hsq : 0 < √(lambda * Di) := Real.sqrt_pos.2 (by positivity)
  have hc0 : 0 < c := by linarith
  have hc2 : lambda * Di ≤ c ^ 2 / 4 := by
    have h1 := Real.sq_sqrt (show 0 ≤ lambda * Di by positivity)
    nlinarith
  -- the zeros `α < β` of the diffusivity
  obtain ⟨α, β, hα0, hαβ, hβ1, hD⟩ : ∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧
      ∀ u, diffusivity Di Dg u = 3 * E * (u - α) * (u - β) := by
    obtain ⟨s, hs⟩ : ∃ s, s = √((Di - 4 * Dg) / E) := ⟨_, rfl⟩
    have hs2 : s ^ 2 = (Di - 4 * Dg) / E := by
      rw [hs]; exact Real.sq_sqrt (div_nonneg (by linarith) hE0.le)
    have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (div_pos (by linarith) hE0)
    have hs1 : s < 1 := by
      rw [hs, Real.sqrt_lt' one_pos, one_pow, div_lt_one hE0, hE]; linarith
    refine ⟨(2 - s) / 3, (2 + s) / 3, by linarith, by linarith, by linarith, fun u => ?_⟩
    have hsE : s ^ 2 * E = Di - 4 * Dg := by rw [hs2]; field_simp
    simp only [diffusivity]
    linear_combination (-(3 * u ^ 2 - 4 * u + 4 / 3)) * hE + (1 / 3 : ℝ) * hsE
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * lambda * E := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun u => K * (u - α) * (u - β) * u * (1 - u) := ⟨_, rfl⟩
  have hFDR : ∀ u, F u = diffusivity Di Dg u * reaction lambda u := by
    intro u; rw [hD, hF, hK]; simp only [reaction]; ring
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hbound : ∀ u ∈ Icc α 1, K * (u - α) * u * (1 - u) < c ^ 2 / 4 := by
    intro u hu
    have h1 : (u - α) * (u * (1 - u)) ≤ 1 * (1 / 4) :=
      mul_le_mul (by linarith [hu.2]) (by nlinarith [sq_nonneg (u - 1 / 2)])
        (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])) (by norm_num)
    have h2 : K * (u - α) * u * (1 - u) ≤ K / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hK0.le]
    have h3 : K / 4 < lambda * Di := by
      rw [hK]; nlinarith [mul_lt_mul_of_pos_left hEDi hlambda]
    linarith
  -- characteristic slopes
  obtain ⟨m, hm0, hm⟩ := exists_saddle_root hc0 (show 0 < K * (β - α) * α * (1 - α) from
    mul_pos (mul_pos (mul_pos hK0 (by linarith)) hα0) (by linarith))
  obtain ⟨mC, hmC0, hmC⟩ := exists_saddle_root hc0 (show 0 < K * (1 - α) * (1 - β) from
    mul_pos (mul_pos hK0 (by linarith)) (by linarith))
  have hf0 : 0 < K * (β - α) * β * (1 - β) :=
    mul_pos (mul_pos (mul_pos hK0 (by linarith)) (by linarith)) (by linarith)
  obtain ⟨mn, mp, hmn0, hmnp, hcm, hf⟩ :=
    exists_node_roots hc0 hf0 (hbound β ⟨hαβ.le, hβ1.le⟩)
  -- segment `(0, α)`
  obtain ⟨QA, hQA0, -, hQApos, hQAd, hQAbar, hQAs⟩ := exists_segment
    (G := fun t => F (α - max t 0)) (g := fun t => K * (β - α + t) * (α - t) * (1 - α + t))
    (h := fun t => K * t * (β - α + t) * (1 - α + t)) (L := α) (m := m) hc0 hα0 hm0
    (by fun_prop) (fun t ht => by simp [max_eq_right ht, hF])
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring)
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring) (by fun_prop)
    (by simp only [add_zero, sub_zero]; exact hm)
    (fun t ht => by
      simp only [max_eq_left ht.1.le, hF]
      have e : K * (α - t - α) * (α - t - β) * (α - t) * (1 - (α - t)) =
          K * t * (β - α + t) * (α - t) * (1 - α + t) := by ring
      rw [e]
      exact mul_pos (mul_pos (mul_pos (mul_pos hK0 ht.1) (by linarith [ht.1]))
        (by linarith [ht.2])) (by linarith [ht.1]))
    (fun t ht => by
      have hv0 : 0 < α - t := by linarith [ht.2]
      have e : K * t * (β - α + t) * (1 - α + t) =
          lambda * diffusivity Di Dg (α - t) * (1 - (α - t)) := by rw [hD, hK]; ring
      have hDv : diffusivity Di Dg (α - t) < Di := by
        simp only [diffusivity]
        nlinarith [mul_pos (mul_pos (show 0 < Di - Dg by linarith) hv0)
          (show 0 < 4 - 3 * (α - t) by linarith [ht.1])]
      have hDv0 : 0 ≤ diffusivity Di Dg (α - t) := by
        rw [hD]
        have e2 : 3 * E * (α - t - α) * (α - t - β) = 3 * E * t * (β - α + t) := by ring
        rw [e2]
        exact mul_nonneg (mul_nonneg (by positivity) ht.1) (by linarith [ht.1])
      rw [e]
      have h1 : lambda * diffusivity Di Dg (α - t) * (1 - (α - t)) ≤
          lambda * diffusivity Di Dg (α - t) := by
        nlinarith [mul_nonneg hlambda.le hDv0, ht.1]
      have h2 := mul_lt_mul_of_pos_left hDv hlambda
      linarith)
  -- segment `(α, β)`
  obtain ⟨QB, -, hQBL, hQBpos, hQBd, hQBbar, hQBs⟩ := exists_segment
    (G := fun t => -F (α + max t 0)) (g := fun t => K * (β - α - t) * (α + t) * (1 - α - t))
    (h := fun t => K * t * (α + t) * (1 - α - t)) (L := β - α) (m := m) hc0
    (by linarith) hm0 (by fun_prop) (fun t ht => by simp [max_eq_right ht, hF])
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring)
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring) (by fun_prop)
    (by simp only [add_zero, sub_zero]; exact hm)
    (fun t ht => by
      simp only [max_eq_left ht.1.le, hF]
      have e : -(K * (α + t - α) * (α + t - β) * (α + t) * (1 - (α + t))) =
          K * t * (β - α - t) * (α + t) * (1 - α - t) := by ring
      rw [e]
      exact mul_pos (mul_pos (mul_pos (mul_pos hK0 ht.1) (by linarith [ht.2]))
        (by linarith [ht.1])) (by linarith [ht.2]))
    (fun t ht => by
      have e : K * t * (α + t) * (1 - α - t) = K * (α + t - α) * (α + t) * (1 - (α + t)) := by
        ring
      rw [e]
      exact hbound _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  -- segment `(β, 1)`
  obtain ⟨QC, -, hQCL, hQCpos, hQCd, hQCbar, hQCs⟩ := exists_segment
    (G := fun t => F (1 - max t 0)) (g := fun t => K * (1 - α - t) * (1 - β - t) * (1 - t))
    (h := fun t => K * t * (1 - α - t) * (1 - t)) (L := 1 - β) (m := mC) hc0
    (by linarith) hmC0 (by fun_prop) (fun t ht => by simp [max_eq_right ht, hF])
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring)
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring) (by fun_prop)
    (by simp only [sub_zero, mul_one]; exact hmC)
    (fun t ht => by
      simp only [max_eq_left ht.1.le, hF]
      have e : K * (1 - t - α) * (1 - t - β) * (1 - t) * (1 - (1 - t)) =
          K * t * (1 - α - t) * (1 - β - t) * (1 - t) := by ring
      rw [e]
      exact mul_pos (mul_pos (mul_pos (mul_pos hK0 ht.1) (by linarith [ht.2]))
        (by linarith [ht.2])) (by linarith [ht.2]))
    (fun t ht => by
      have e : K * t * (1 - α - t) * (1 - t) = K * (1 - t - α) * (1 - t) * (1 - (1 - t)) := by
        ring
      rw [e]
      exact hbound _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  -- slow approach to the node `β` from both sides
  have hQBn : Tendsto (fun t => √(QB t) / (β - α - t)) (𝓝[<] (β - α)) (𝓝 mn) :=
    seg_node (h := fun t => K * t * (α + t) * (1 - α - t)) (by linarith) hmn0 hmnp hcm hQBd
      (fun t ht => by simp only [max_eq_left ht.1, hF]; ring) (by fun_prop)
      (by rw [← hf]; ring) hQBpos hQBbar
  have hQCn : Tendsto (fun t => √(QC t) / (1 - β - t)) (𝓝[<] (1 - β)) (𝓝 mn) :=
    seg_node (h := fun t => K * t * (1 - α - t) * (1 - t)) (by linarith) hmn0 hmnp hcm hQCd
      (fun t ht => by simp only [max_eq_left ht.1, hF]; ring) (by fun_prop)
      (by rw [← hf]; ring) hQCpos hQCbar
  exact wave_of_segments hc0 hE0 hα0 hαβ hβ1 hD hK hFDR hm0 hm hmn0 hcm hf hQA0 hQApos hQAd
    hQAbar hQAs hQBL hQBpos hQBd hQBs hQBn hQCpos hQCd hmC0 hQCs hQCn

end WantedExt.Biology.SignChangingDiffusionWanted
