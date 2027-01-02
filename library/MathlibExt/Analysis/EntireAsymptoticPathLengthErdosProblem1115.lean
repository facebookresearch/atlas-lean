/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Entire functions without short asymptotic paths

`asymptoticPathOfLinearLength_refuted` uses polynomials small on concentric arcs
whose gaps alternate between opposite sides of the imaginary axis.
-/

@[expose] public section

namespace MathlibExt.Analysis.EntireAsymptoticPathLengthErdosProblem1115Wanted

/-- `f` has finite order: `log M(r) = O(r^ρ)` for some `ρ`, written `|f(z)| ≤ exp(C (1 + |z|)^ρ)`.
-/
def HasFiniteOrder (f : ℂ → ℂ) : Prop :=
  ∃ ρ C : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)

/-- Erdős Problem 1115 asks whether every non-constant
entire function of finite order tends to `∞` along a rectifiable path `Γ` whose length `ℓ(r)` inside
`|z| < r` is `O(r)`. Paths are parametrized by arc length, so `Γ` is a `1`-Lipschitz map `γ` on
`[0, ∞)` and `ℓ(r)` is at most the measure of `{t ≥ 0 : |γ(t)| < r}`, with equality for unit
speed. -/
def asymptoticPathOfLinearLength : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → HasFiniteOrder f → (∃ z w, f z ≠ f w) →
    ∃ γ : ℝ → ℂ, LipschitzWith 1 γ ∧
      Filter.Tendsto (fun t => ‖f (γ t)‖) Filter.atTop Filter.atTop ∧
      ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
        MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤ ENNReal.ofReal (C * r)

open Set Filter Metric Polynomial
open scoped Topology

section Helpers

private def Sep (K : Set ℂ) (a : ℂ) : Prop :=
  ∃ p : ℂ[X], p.eval a = 1 ∧ ∀ z ∈ K, ‖p.eval z‖ ≤ 1 / 2

-- Cubing leaves room to move the point where the polynomial takes value one.
-- The quotient by X - a controls the resulting error uniformly on K.
private lemma move {K : Set ℂ} {a b : ℂ} (h : Sep K a)
    (hd : ∀ z ∈ K, 3 * ‖a - b‖ ≤ ‖z - a‖) : Sep K b := by
  obtain ⟨p, hp, hK⟩ := h
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr
    (show IsRoot (p ^ 3 - 1) a by simp [IsRoot, hp])
  refine ⟨1 + (X - C b) * q, by simp, fun z hz => ?_⟩
  have he := congrArg (eval z) hq
  simp only [eval_sub, eval_pow, eval_one, eval_mul, eval_X, eval_C] at he
  have h1 : ‖p.eval z ^ 3‖ ≤ 1 / 8 := by
    rw [norm_pow]
    calc ‖p.eval z‖ ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hK z hz) 3
      _ = 1 / 8 := by norm_num
  have h2 : ‖z - a‖ * ‖q.eval z‖ ≤ 9 / 8 := by
    rw [← norm_mul, ← he]
    linarith [norm_sub_le (p.eval z ^ 3) 1, norm_one (α := ℂ)]
  have h3 : ‖a - b‖ * ‖q.eval z‖ ≤ 3 / 8 := by
    linarith [mul_le_mul_of_nonneg_right (hd z hz) (norm_nonneg (q.eval z))]
  simp only [eval_add, eval_one, eval_mul, eval_sub, eval_X, eval_C]
  rw [show 1 + (z - b) * q.eval z = p.eval z ^ 3 + (a - b) * q.eval z by
    linear_combination -he]
  exact (norm_add_le ..).trans (by rw [norm_mul]; linarith)

private lemma transport {K S : Set ℂ} (hk : IsClosed K) (hs : IsPreconnected S)
    (hd : ∀ z ∈ S, z ∉ K) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    Sep K a → Sep K b := by
  let U := {z | Sep K z}
  have cover : S ⊆ interior U ∪ interior Uᶜ := by
    intro x hx
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hk.isOpen_compl x (hd x hx)
    have localEq (y) (hy : y ∈ ball x (r / 6)) : Sep K x ↔ Sep K y := by
      have d (z) (hz : z ∈ K) : r ≤ dist z x :=
        le_of_not_gt fun lt => h (mem_ball.mpr lt) hz
      have hy' := mem_ball.mp hy
      constructor
      · refine fun p => move p (fun z hz => ?_)
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x y]
        linarith [d z hz]
      · refine fun p => move p (fun z hz => ?_)
        rw [← dist_eq_norm, ← dist_eq_norm]
        linarith [d z hz, dist_triangle z y x]
    by_cases p : Sep K x
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (ball_mem_nhds _ (by positivity : 0 < r / 6))
          fun y hy => (localEq y hy).mp p))
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (ball_mem_nhds _ (by positivity : 0 < r / 6))
          fun y hy q => p ((localEq y hy).mpr q)))
  intro h
  by_contra hn
  obtain ⟨z, _, h₁, h₂⟩ := hs _ _ isOpen_interior isOpen_interior cover
    ⟨a, ha, (cover ha).resolve_right fun t => interior_subset t h⟩
    ⟨b, hb, (cover hb).resolve_left fun t => hn (interior_subset t)⟩
  exact interior_subset h₂ (interior_subset h₁)

-- Each pair leaves a gap on the right at the smaller radius and on the left
-- at the larger radius. The circles of even integral radius remain free.
private def walls (n : ℕ) : Set ℂ :=
  ⋃ i : Fin n, {z : ℂ | ‖z‖ = 4 * ((n : ℝ) + i.val) + 1 ∧ z.re ≤ n} ∪
    {z : ℂ | ‖z‖ = 4 * ((n : ℝ) + i.val) + 3 ∧ -(n : ℝ) ≤ z.re}

private lemma closed_walls (n : ℕ) : IsClosed (walls n) := by
  apply isClosed_iUnion_of_finite
  exact fun i => ((isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le Complex.continuous_re continuous_const)).union
    ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))

private lemma walls_bound {n : ℕ} {z : ℂ} (hz : z ∈ walls n) : ‖z‖ ≤ 8 * n := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  rcases hi with ⟨e, _⟩ | ⟨e, _⟩ <;> linarith


private lemma clear_radius {n : ℕ} {z : ℂ} {k : ℕ}
    (e : ‖z‖ = 2 * (k : ℝ)) : z ∉ walls n := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  rcases hi with ⟨u, _⟩ | ⟨u, _⟩
  · have : 2 * k = 4 * (n + i.val) + 1 := by exact_mod_cast e.symm.trans u
    omega
  · have : 2 * k = 4 * (n + i.val) + 3 := by exact_mod_cast e.symm.trans u
    omega

private lemma flip_side (n : ℕ) (r : ℝ) (k : ℕ) (e : r = 2 * (k : ℝ)) :
    Sep (walls n) (-↑r) → Sep (walls n) (r : ℂ) := by
  have hr : 0 ≤ r := by rw [e]; positivity
  apply transport (closed_walls n) (isPreconnected_sphere
    (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) r)
  · intro z hz
    exact clear_radius (k := k) (by simpa [mem_sphere, e] using hz)
  · simp [abs_of_nonneg hr]
  · simp [abs_of_nonneg hr]

private lemma along (n : ℕ) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ x : ℝ, a ≤ x → x ≤ b → (x : ℂ) ∉ walls n) :
    Sep (walls n) (b : ℂ) → Sep (walls n) (a : ℂ) := by
  apply transport (closed_walls n)
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn)
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx.1 hx.2
  · exact ⟨b, right_mem_Icc.mpr hab, rfl⟩
  · exact ⟨a, left_mem_Icc.mpr hab, rfl⟩

private lemma across (n j : ℕ) :
    Sep (walls n) (↑(4 * ((n : ℝ) + j) + 4) : ℂ) →
      Sep (walls n) (↑(4 * ((n : ℝ) + j)) : ℂ) := by
  let r := 4 * ((n : ℝ) + j)
  intro h
  have hn : Sep (walls n) (-↑(r + 4)) := by
    apply transport (closed_walls n) (isPreconnected_sphere
      (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) (r + 4)) _ _ _ h
    · intro z hz
      have e : ‖z‖ = r + 4 := by simpa [mem_sphere] using hz
      apply clear_radius (k := 2 * (n + j) + 2)
      rw [e]; unfold r; push_cast; ring
    · change (↑(r + 4) : ℂ) ∈ _
      simp only [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ r + 4 by unfold r; positivity)]
    · simp only [mem_sphere, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ r + 4 by unfold r; positivity)]
  have hm : Sep (walls n) (-↑(r + 2)) := by
    have t := @transport (walls n) (Complex.ofReal '' Icc (-(r + 4)) (-(r + 2)))
    rw [← Complex.ofReal_neg] at hn ⊢
    have hl : -(r + 4) ≤ -(r + 2) := by linarith
    refine t (closed_walls n) (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn)
      ?_ ⟨_, left_mem_Icc.mpr hl, rfl⟩ ⟨_, right_mem_Icc.mpr hl, rfl⟩ hn
    rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩ hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    unfold r at hx hy
    have hx' : x ≤ 0 := by linarith
    simp only [Set.mem_union, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos hx', Complex.ofReal_re] at hi
    rcases hi with ⟨e, _⟩ | ⟨_, e⟩
    · rcases le_or_gt i.val j with h' | h'
      · have : (i.val : ℝ) ≤ j := by exact_mod_cast h'
        linarith
      · have : (j : ℝ) + 1 ≤ i.val := by exact_mod_cast h'
        linarith
    · linarith
  apply along n r (r + 2) (by linarith) _
    (flip_side n _ (2 * (n + j) + 1) (by unfold r; push_cast; ring) hm)
  intro x hx hy hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  unfold r at hx hy
  have hx' : 0 ≤ x := by linarith
  simp only [Set.mem_union, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx', Complex.ofReal_re] at hi
  rcases hi with ⟨e, u⟩ | ⟨e, _⟩
  · linarith
  · rcases le_or_gt j i.val with h' | h'
    · have : (j : ℝ) ≤ i.val := by exact_mod_cast h'
      linarith
    · have : (i.val : ℝ) + 1 ≤ j := by exact_mod_cast h'
      linarith

private lemma separator (n : ℕ) : Sep (walls n) 0 := by
  let R : ℝ := 16 * n + 1
  have hr : 0 < R := by unfold R; positivity
  have h : Sep (walls n) (R : ℂ) := by
    refine ⟨X * C (R : ℂ)⁻¹, by simp [hr.ne'], fun z hz => ?_⟩
    rw [eval_mul, eval_X, eval_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, ← div_eq_mul_inv, div_le_iff₀ hr]
    unfold R
    linarith [walls_bound hz]
  have step (j : ℕ) : Sep (walls n) (↑(4 * ((n : ℝ) + j)) : ℂ) →
      Sep (walls n) (↑(4 * (n : ℝ)) : ℂ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 4 * ((n : ℝ) + ↑(j + 1)) = 4 * ((n : ℝ) + j) + 4 by push_cast; ring]
      exact ih ∘ across n j
  have t := step n (along n _ R (by unfold R; linarith) (by
    intro x hx _ hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have he : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    simp only [Set.mem_union, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ x by linarith)] at hi
    rcases hi with ⟨e, _⟩ | ⟨e, _⟩ <;> linarith) h)
  rw [← Complex.ofReal_zero]
  apply along n _ _ (by positivity) _ t
  intro x hx hy hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  simp only [Set.mem_union, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx] at hi
  rcases hi with ⟨e, _⟩ | ⟨e, _⟩ <;> linarith


private lemma poly_bound (p : ℂ[X]) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ (z : ℂ) (r : ℝ), 1 ≤ r → ‖z‖ ≤ r →
      ‖p.eval z‖ ≤ K * r ^ d := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨‖a‖ + 1, by positivity, n, fun z r _ hz => ?_⟩
    rw [← C_mul_X_pow_eq_monomial, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
    gcongr
    linarith
  | add p q hp hq =>
    obtain ⟨K, hK, d, hd⟩ := hp
    obtain ⟨L, hL, e, he⟩ := hq
    refine ⟨K + L, by positivity, d + e, fun z r hr hz => ?_⟩
    rw [eval_add, add_mul]
    apply (norm_add_le ..).trans
    exact add_le_add ((hd z r hr hz).trans (by gcongr; omega))
      ((he z r hr hz).trans (by gcongr; omega))

private lemma deviation (p : ℂ[X]) (hp : p.eval 0 = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, ‖p.eval z - 1‖ + 1 ≤ Real.exp (K * ‖z‖) := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show IsRoot (p - 1) 0 by simp [IsRoot, hp])
  obtain ⟨K, hK, d, hd⟩ := poly_bound q
  refine ⟨K + d, by positivity, fun z => ?_⟩
  have he := congrArg (eval z) hq
  simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C, sub_zero] at he
  rw [he, norm_mul, add_mul, Real.exp_add, Real.exp_nat_mul]
  have hx := hd z (‖z‖ + 1) (by simp) (by linarith)
  calc
    _ ≤ ‖z‖ * (K * (‖z‖ + 1) ^ d) + (‖z‖ + 1) ^ d :=
      add_le_add (by gcongr) (one_le_pow₀ (by simp))
    _ = (K * ‖z‖ + 1) * (‖z‖ + 1) ^ d := by ring
    _ ≤ _ := by gcongr <;> apply Real.add_one_le_exp

private lemma pow_dev (w : ℂ) (m : ℕ) :
    ‖w ^ m - 1‖ + 1 ≤ (‖w - 1‖ + 1) ^ m := by
  have hw : ‖w‖ ≤ ‖w - 1‖ + 1 := by
    simpa using norm_add_le (w - 1) 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, show w ^ m * w - 1 = (w ^ m - 1) * w + (w - 1) by ring]
    have t := norm_add_le ((w ^ m - 1) * w) (w - 1)
    rw [norm_mul] at t
    nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg (w ^ m - 1)),
      mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ ‖w - 1‖ + 1)]

-- Raise a separator to power m and dilate the walls by A * m. At that scale
-- the old polynomial grows at most polynomially in m, while the new factor
-- is bounded by 2⁻ᵐ on the walls. Choosing A large controls growth everywhere.
private lemma factor (n : ℕ) (p : ℂ[X]) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ q : ℂ[X], q.eval 0 = 1 ∧
      (∀ z, ‖q.eval z - 1‖ + 1 ≤ Real.exp (δ * ‖z‖)) ∧
      ∀ z ∈ walls n, ‖(p * q).eval (↑R * z)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨1, le_rfl, 1, by simp, fun z => ?_, fun z hz => ?_⟩
    · simpa using Real.one_le_exp (by positivity : 0 ≤ δ * ‖z‖)
    · obtain ⟨i, -⟩ := mem_iUnion.mp hz
      exact i.elim0
  have hn : 1 ≤ n := hn0
  obtain ⟨s, hs, hw⟩ := separator n
  obtain ⟨K, hK, hk⟩ := deviation s hs
  obtain ⟨L, hL, d, hd⟩ := poly_bound p
  let A := K / δ + 1
  have ha : 1 ≤ A := by unfold A; simp only [le_add_iff_nonneg_left]; positivity
  have ha' : 0 < A := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one d
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (L * (A * (8 * n)) ^ d)
  obtain ⟨m, hm, hsmall⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually_lt_const (by simp : L * (A * (8 * n)) ^ d * 0 < 1))).exists
  let R := A * m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le ha hm'
  have hr' : 0 < R := by linarith
  have hr0 : (R : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  refine ⟨R, hr, (s.comp (X * C (R : ℂ)⁻¹)) ^ m, by simp [eval_comp, hs], ?_, ?_⟩
  · intro z
    rw [eval_pow, eval_comp, eval_mul, eval_X, eval_C]
    apply (pow_dev ..).trans
    apply (pow_le_pow_left₀ (by positivity) (hk _) m).trans
    rw [← Real.exp_nat_mul, Real.exp_le_exp, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr', ← div_eq_mul_inv, ← mul_div_assoc, ← mul_div_assoc,
      div_le_iff₀ hr']
    have hka : K ≤ δ * A := by unfold A; field_simp; linarith
    unfold R
    nlinarith [mul_le_mul_of_nonneg_right hka (by positivity : 0 ≤ (m : ℝ) * ‖z‖)]
  · intro z hz
    rw [eval_mul, eval_pow, eval_comp, eval_mul, eval_X, eval_C,
      show (R : ℂ) * z * (R : ℂ)⁻¹ = z by field_simp, norm_mul, norm_pow]
    have hnr : 1 ≤ R * (8 * n) := one_le_mul_of_one_le_of_one_le hr (by linarith)
    apply (mul_le_mul (hd _ _ hnr (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']
      exact mul_le_mul_of_nonneg_left (walls_bound hz) hr'.le))
      (pow_le_pow_left₀ (norm_nonneg _) (hw z hz) m) (by positivity) (by positivity)).trans
    change L * (A * m * (8 * n)) ^ d * _ ≤ _
    rw [show A * m * (8 * n) = A * (8 * n) * m by ring, mul_pow]
    convert hsmall.le using 1
    ring


private noncomputable def ε (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private lemma eps_pos (n : ℕ) : 0 < ε n := by unfold ε; positivity

-- A stage stores the current polynomial and a disk containing all earlier walls.
-- Both the exponential growth rate and the error on that disk have summable budgets.
private def Step (n : ℕ) (s t : ℂ[X] × ℝ) : Prop :=
  s.2 ≤ t.2 ∧ (n : ℝ) + 1 ≤ t.2 ∧ t.1.eval 0 = s.1.eval 0 ∧
  (∀ z, ‖t.1.eval z‖ ≤ ‖s.1.eval z‖ * Real.exp (ε (n + 1) * ‖z‖)) ∧
  (∀ z, ‖z‖ ≤ s.2 → dist (s.1.eval z) (t.1.eval z) ≤ ε (n + 1)) ∧
  ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ walls (n + 1),
    ‖(R : ℂ) * z‖ ≤ t.2 ∧ ‖t.1.eval (↑R * z)‖ ≤ 1

private lemma next_step (n : ℕ) (s : ℂ[X] × ℝ) : ∃ t, Step n s t := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) s.2).exists_bound_of_continuousOn
    s.1.differentiable.continuous.continuousOn
  have hc : Continuous (fun x : ℝ => M * (Real.exp (x * s.2) - 1)) := by fun_prop
  have h := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds
    (s := Ioi (0 : ℝ)))
  obtain ⟨δ, hδ, hδ', hm⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (eps_pos (n + 1)))).and
      (h.eventually_lt_const (by simpa using eps_pos (n + 1) :
        M * (Real.exp (0 * s.2) - 1) < ε (n + 1))))).exists
  change 0 < δ at hδ
  change δ < ε (n + 1) at hδ'
  obtain ⟨R, hR, q, hq, hg, hw⟩ := factor (n + 1) s.1 δ hδ
  refine ⟨(s.1 * q, max s.2 (max (n + 1 : ℝ) (R * (8 * ↑(n + 1))))),
    le_max_left .., le_trans (le_max_left ..) (le_max_right ..), by simp [hq], ?_, ?_,
    R, hR, ?_⟩
  · intro z
    rw [eval_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      ‖q.eval z‖ ≤ ‖q.eval z - 1‖ + 1 := by simpa using norm_add_le (q.eval z - 1) 1
      _ ≤ _ := (hg z).trans (by gcongr)
  · intro z hz
    rw [dist_comm, dist_eq_norm, eval_mul, ← mul_sub_one, norm_mul]
    apply le_trans _ hm.le
    have hb := hM z (by simpa using hz)
    apply mul_le_mul hb _ (norm_nonneg _) ((norm_nonneg _).trans hb)
    linarith [hg z, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hδ.le)]
  · intro z hz
    refine ⟨le_trans ?_ (le_trans (le_max_right ..) (le_max_right ..)), hw z hz⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R)]
    exact mul_le_mul_of_nonneg_left (walls_bound hz) (by linarith)

private lemma limit_poly (P : ℕ → ℂ[X]) (B : ℕ → ℝ) (hB : Monotone B)
    (hN : Tendsto B atTop atTop)
    (h : ∀ n z, ‖z‖ ≤ B n → dist ((P n).eval z) ((P (n + 1)).eval z) ≤ ε (n + 1)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z, Tendsto (fun n => (P n).eval z) atTop (𝓝 (f z))) ∧
      ∀ n z, ‖z‖ ≤ B n → dist ((P n).eval z) (f z) ≤ ε n := by
  have shift (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ B n) (i : ℕ) :
      dist ((P (i + n)).eval z) ((P (i + 1 + n)).eval z) ≤ ε (n + 1) * (1 / 2) ^ i := by
    rw [show i + 1 + n = i + n + 1 by omega, ε, ← pow_add, add_comm (n + 1), ← add_assoc]
    exact h _ _ (hz.trans (hB (by omega)))
  have conv (z : ℂ) : ∃ a, Tendsto (fun n => (P n).eval z) atTop (𝓝 a) := by
    obtain ⟨n, hn⟩ := (hN.eventually_ge_atTop ‖z‖).exists
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (f := fun i => (P (i + n)).eval z) _ _ (by norm_num :
        (1 / 2 : ℝ) < 1) (shift n z hn))
    exact ⟨a, (tendsto_add_atTop_iff_nat n).mp ha⟩
  choose f hf using conv
  have err (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ B n) : dist ((P n).eval z) (f z) ≤ ε n := by
    have ht := dist_le_of_le_geometric_of_tendsto₀ (f := fun i => (P (i + n)).eval z)
      (1 / 2) (ε (n + 1)) (by norm_num) (shift n z hz)
      ((tendsto_add_atTop_iff_nat n).mpr (hf z))
    rw [zero_add] at ht
    apply ht.trans
    unfold ε
    rw [pow_succ]
    exact le_of_eq (by ring)
  have hu : TendstoLocallyUniformly (fun n z => (P n).eval z) f atTop := by
    refine Metric.tendstoLocallyUniformly_iff.mpr fun η hη z => ?_
    refine ⟨ball 0 (‖z‖ + 1), isOpen_ball.mem_nhds (by simp), ?_⟩
    filter_upwards [hN.eventually_ge_atTop (‖z‖ + 1),
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).eventually_lt_const hη] with n hn he y hy
    rw [dist_comm]
    exact (err n y ((show ‖y‖ < ‖z‖ + 1 by simpa using hy).le.trans
      hn)).trans_lt he
  exact ⟨f, differentiableOn_univ.mp (hu.tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun n => (P n).differentiable.differentiableOn) isOpen_univ), hf, err⟩


private lemma construction :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ HasFiniteOrder f ∧ f 0 = 4 ∧
      ∀ n : ℕ, 1 ≤ n → ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ walls n, ‖f (↑R * z)‖ ≤ 2 := by
  choose advance hn using next_step
  let s : ℕ → ℂ[X] × ℝ := Nat.rec (C 4, 0) advance
  have hs (n : ℕ) : Step n (s n) (s (n + 1)) := hn n (s n)
  have hB : Monotone (fun n => (s n).2) :=
    monotone_nat_of_le_succ fun n => (hs n).1
  have hN (n : ℕ) : (n : ℝ) ≤ (s n).2 := by
    cases n with
    | zero => simp [s]
    | succ n => simpa using (hs n).2.1
  obtain ⟨f, hf, ht, he⟩ := limit_poly (fun n => (s n).1) _ hB
    (tendsto_atTop_mono hN tendsto_natCast_atTop_atTop)
    (fun n => (hs n).2.2.2.2.1)
  refine ⟨f, hf, ⟨1, 4, fun z => ?_⟩, ?_, ?_⟩
  · rw [Real.rpow_one]
    have bound (n : ℕ) :
        ‖(s n).1.eval z‖ ≤ Real.exp (4 + (1 - ε n) * ‖z‖) := by
      induction n with
      | zero =>
        simp only [s, Nat.rec_zero, eval_C, ε, pow_zero, sub_self, zero_mul, add_zero]
        norm_num
        linarith [Real.add_one_le_exp 4]
      | succ n ih =>
        apply ((hs n).2.2.2.1 z).trans
        apply (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans
        rw [← Real.exp_add]
        unfold ε
        rw [pow_succ]
        exact le_of_eq (by ring_nf)
    apply le_of_tendsto (ht z).norm
    exact .of_forall fun n => (bound n).trans (Real.exp_le_exp.mpr (by
      nlinarith [eps_pos n, norm_nonneg z]))
  · refine tendsto_nhds_unique (ht 0) (tendsto_const_nhds.congr ?_)
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih => exact ih.trans (hs n).2.2.1.symm
  · rintro (_ | n) hn'
    · omega
    obtain ⟨R, hR, hw⟩ := (hs n).2.2.2.2.2
    refine ⟨R, hR, fun z hz => ?_⟩
    obtain ⟨hz', hp⟩ := hw z hz
    have e := he (n + 1) _ hz'
    rw [dist_comm, dist_eq_norm] at e
    have hε : ε (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (norm_le_norm_sub_add _ ((s (n + 1)).1.eval (↑R * z))).trans (by linarith)


-- Crossing each pair of gaps costs at least twice the inner scale in distance.
private lemma crossing (n : ℕ) (g : ℝ → ℂ)
    (T : ℝ) (hT : ‖g T‖ ≤ 4 * n) (hw : ∀ t, T ≤ t → g t ∉ walls n)
    (R : ℝ)
    (hl : ∀ a b, a ≤ b → R * ‖g a - g b‖ ≤ b - a)
    (j : ℕ) (hj : j ≤ n) (t : ℝ) (ht : T ≤ t) (he : 4 * ((n : ℝ) + j) ≤ ‖g t‖) :
    R * (2 * n) * j ≤ t - T := by
  rcases le_or_gt R 0 with hR | hR
  · have : R * (2 * n) * j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hR (by positivity)) (by positivity)
    linarith
  have hg : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal R⁻¹) fun x y => ?_).continuous
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hR.le), le_inv_mul_iff₀ hR, dist_eq_norm,
      Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
      linarith [hl x y hxy]
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - y), ← norm_neg, neg_sub]
      linarith [hl y x hxy]
  induction j generalizing t with
  | zero => simpa using sub_nonneg.mpr ht
  | succ j ih =>
    push_cast at he
    let r := 4 * ((n : ℝ) + j)
    have h0 : ‖g T‖ ≤ r := by unfold r; linarith
    have h1 : r + 3 ≤ ‖g t‖ := by unfold r; linarith
    obtain ⟨b, ⟨hb, hbt⟩, eb⟩ := intermediate_value_Icc ht hg.norm.continuousOn
      (show r + 3 ∈ Icc ‖g T‖ ‖g t‖ from ⟨by linarith, h1⟩)
    obtain ⟨a, ⟨ha, hab⟩, ea⟩ := intermediate_value_Icc hb hg.norm.continuousOn
      (show r + 1 ∈ Icc ‖g T‖ ‖g b‖ from ⟨by linarith, by linarith⟩)
    have hA : (n : ℝ) < (g a).re := by
      by_contra! h
      exact hw a ha (mem_iUnion.mpr ⟨⟨j, hj⟩, Or.inl ⟨ea, h⟩⟩)
    have hB : (g b).re < -(n : ℝ) := by
      by_contra! h
      exact hw b hb (mem_iUnion.mpr ⟨⟨j, hj⟩, Or.inr ⟨eb, h⟩⟩)
    have cost : R * (2 * n) ≤ b - a := by
      apply le_trans _ (hl a b hab)
      apply mul_le_mul_of_nonneg_left _ hR.le
      apply le_trans _ (Complex.re_le_norm _)
      rw [Complex.sub_re]
      linarith
    have prev := ih (by omega) a ha (show r ≤ ‖g a‖ by linarith)
    rw [Nat.cast_succ, mul_add, mul_one]
    linarith

private lemma obstruction (γ : ℝ → ℂ) (hl : LipschitzWith 1 γ)
    (T C : ℝ) (ht : 0 ≤ T)
    (hv : ∀ r : ℝ, 1 ≤ r →
      MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤ ENNReal.ofReal (C * r))
    (n : ℕ) (hc : 8 * C < n) (hg : ‖γ T‖ < n)
    (R : ℝ) (hr : 1 ≤ R) (hw : ∀ t, T ≤ t → γ t / (R : ℂ) ∉ walls n) : False := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl
    simpa using (norm_nonneg _).trans_lt hg)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 0 < R := by linarith
  have hN : (0 : ℝ) < n := by linarith
  let g (t : ℝ) := γ t / (R : ℂ)
  have en (t : ℝ) : ‖g t‖ = ‖γ t‖ / R := by
    unfold g
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hT : ‖g T‖ ≤ 4 * n := by
    rw [en, div_le_iff₀ hR]
    nlinarith
  have lip (a b : ℝ) (hab : a ≤ b) : R * ‖g a - g b‖ ≤ b - a := by
    unfold g
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      mul_div_cancel₀ _ hR.ne']
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      using
        hl.dist_le_mul a b
  let L := R * n * n
  let r := R * (8 * n)
  have hr' : 1 ≤ r := one_le_mul_of_one_le_of_one_le hr (by linarith)
  have inside : Icc T (T + L) ⊆ {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} := by
    rintro t ⟨ha, hb⟩
    refine ⟨ht.trans ha, ?_⟩
    by_contra! h
    have e : 4 * ((n : ℝ) + n) ≤ ‖g t‖ := by
      rw [en, le_div_iff₀ hR]
      unfold r at h
      linarith
    have low := crossing n g T hT hw R lip n le_rfl t ha e
    unfold L at hb
    linarith [show 0 < R * n * n by positivity]
  have high := (MeasureTheory.measure_mono inside).trans (hv r hr')
  rw [Real.volume_Icc, add_sub_cancel_left] at high
  apply (not_lt_of_ge high)
  apply (ENNReal.ofReal_lt_ofReal_iff (show 0 < L by unfold L; positivity)).mpr
  unfold L r
  linarith [mul_lt_mul_of_pos_left hc (by positivity : 0 < R * n)]

end Helpers

-- The historical credit in the following statement is retained from the challenge.
-- A. A. Gol’dberg and A. È. Erëmenko, *Asymptotic curves of entire functions of finite order*,
-- Mat. Sb. (N.S.) (1979), 555–581 (not read; unverified).

/--
Resolved false: Gol'dberg and Erëmenko proved that for each function `φ(r) → ∞` there is a
non-constant entire function `f` with `log M(r) ≪ φ(r) (log r)²` admitting no path `Γ` with
`f → ∞` and `ℓ(r) ≪ r`. With a slowly growing `φ`, for instance `φ(r) = log r`, such an `f` has
order `0`, so it is a non-constant entire function of finite order and a counterexample; they also
construct such functions of any prescribed finite order. This answers Hayman's question (which he
proved has a positive answer when `log M(r) ≪ (log r)²`).
erdosproblems.com/1115 records the disproof. Source: T. F. Bloom, Erdős Problems, Problem #1115,
https://www.erdosproblems.com/1115 (status SOLVED); resolution: A. A. Gol'dberg and A. È. Erëmenko,
Asymptotic curves of entire functions of finite order, Mat. Sb. (N.S.) (1979), 555-581, for every
φ(r) → ∞ there is a non-constant entire f with log M(r) ≪ φ(r) (log r)² and no path Γ with
f → ∞ and ℓ(r) ≪ r; also of any prescribed finite order (erdosproblems.com/1115),
https://www.erdosproblems.com/1115.
-/
public theorem asymptoticPathOfLinearLength_refuted : ¬ asymptoticPathOfLinearLength
    := by
  intro h
  obtain ⟨f, hf, ho, h0, hw⟩ := construction
  have hnc : ∃ z w, f z ≠ f w := by
    obtain ⟨R, _, hr⟩ := hw 1 le_rfl
    have hm : (-5 : ℂ) ∈ walls 1 := by
      refine mem_iUnion.mpr ⟨0, Or.inl ⟨?_, ?_⟩⟩ <;> norm_num
    refine ⟨0, ↑R * (-5), fun he => ?_⟩
    have ht := hr _ hm
    rw [← he, h0] at ht
    norm_num at ht
  obtain ⟨γ, hl, hlim, C, hv⟩ := h f hf ho hnc
  obtain ⟨T, ht⟩ := eventually_atTop.1
    ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually_gt_atTop 2))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (8 * C) ‖γ T‖)
  obtain ⟨hc, hg⟩ := max_lt_iff.mp hn
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
    intro he
    simpa [he] using (norm_nonneg _).trans_lt hg)
  obtain ⟨R, hr, hR⟩ := hw n hn'
  apply obstruction γ hl T C (ht T le_rfl).1 hv n hc hg R hr
  intro t hT hz
  have he := hR _ hz
  have hne : (R : ℂ) ≠ 0 := by exact_mod_cast (show 0 < R by linarith).ne'
  rw [mul_div_cancel₀ _ hne] at he
  exact (ht t hT).2.not_ge he

end MathlibExt.Analysis.EntireAsymptoticPathLengthErdosProblem1115Wanted
