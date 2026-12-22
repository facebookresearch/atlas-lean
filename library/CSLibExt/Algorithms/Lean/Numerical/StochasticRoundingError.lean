/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import CSLibExt.Algorithms.Lean.Numerical.StochasticRounding

/-!
# One-step error bounds for binary stochastic rounding

Either representable neighbor of a real input has error at most $2u$ times the magnitude
of the input, where $u = 2^{-p}$ at binary precision $p \ge 1$. This applies with unbounded
exponents and in the normal range of a bounded format, including its largest finite input.
The bounds give a multiplicative error model almost surely under the proportional rounding
law. In the subnormal range, rounding half the smallest positive subnormal instead gives
relative-error magnitude one at both endpoints.

See Connolly, Higham and Mary, *Stochastic rounding and its probabilistic backward error
analysis*, SIAM J. Sci. Comput. 43(1) (2021), A566–A585, §1 (1.2) and §2 (2.4a),
[MIMS EPrint 2020.12](https://eprints.maths.manchester.ac.uk/2763/1/paper.pdf).
-/

namespace Cslib.Algorithms.Lean.Numerical.StochasticRounding

open FloatingPoint MeasureTheory ProbabilityTheory

variable {p : ℕ} {qmin qmax : ℤ} {x : ℝ}

private theorem abs_floor_ceil_le {s : ℝ} (n : ℤ) (hs : |s| ≤ (n : ℝ)) :
    |⌊s⌋| ≤ n ∧ |⌈s⌉| ≤ n := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  have hf : -n ≤ ⌊s⌋ := Int.le_floor.mpr (by simpa using hlo)
  have hc : ⌈s⌉ ≤ n := Int.ceil_le.mpr hhi
  have hfc := Int.floor_le_ceil s
  exact ⟨abs_le.mpr ⟨hf, hfc.trans hc⟩, abs_le.mpr ⟨hf.trans hfc, hc⟩⟩

-- At a binade boundary a full-width integer significand can carry one bit.
private theorem normalize_grid_point (hp : 1 ≤ p) (e k : ℤ) (hk : |k| ≤ 2 ^ p) :
    ∃ (m d : ℤ), |m| < 2 ^ p ∧ (d = e ∨ d = e + 1 ∧ |k| = 2 ^ p) ∧
      (k : ℝ) * 2 ^ e = m * 2 ^ d := by
  rcases hk.lt_or_eq with hlt | heq
  · exact ⟨k, e, hlt, Or.inl rfl, rfl⟩
  have hpow : (2 : ℤ) ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp]
  have hpos : (0 : ℤ) < 2 ^ (p - 1) := by positivity
  have hm : |(2 : ℤ) ^ (p - 1)| < 2 ^ p := by rw [abs_of_pos hpos, hpow]; omega
  rcases (abs_eq (by positivity)).mp heq with hk | hk
  · refine ⟨2 ^ (p - 1), e + 1, hm, Or.inr ⟨rfl, heq⟩, ?_⟩
    rw [hk, zpow_add_one₀ two_ne_zero]
    push_cast [hpow]
    ring
  · refine ⟨-(2 ^ (p - 1)), e + 1, by rwa [abs_neg], Or.inr ⟨rfl, heq⟩, ?_⟩
    rw [hk, zpow_add_one₀ two_ne_zero]
    push_cast [hpow]
    ring

private theorem grid_spacing_le (hx : x ≠ 0) :
    (2 : ℝ) ^ ulpExp p x ≤ (2 * 2 ^ (-(p : ℤ))) * |x| := by
  have hlog : (2 : ℝ) ^ Int.log 2 |x| ≤ |x| := by
    simpa using Int.zpow_log_le_self (b := 2) (by norm_num) (abs_pos.mpr hx)
  calc
    (2 : ℝ) ^ ulpExp p x = (2 * 2 ^ (-(p : ℤ))) * 2 ^ Int.log 2 |x| := by
      rw [show 2 * 2 ^ (-(p : ℤ)) = (2 : ℝ) ^ (1 - (p : ℤ)) by
        rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one]]
      rw [← zpow_add₀ two_ne_zero, ulpExp]
      congr 1
      omega
    _ ≤ (2 * 2 ^ (-(p : ℤ))) * |x| := mul_le_mul_of_nonneg_left hlog (by positivity)

-- Any representable witnesses at the neighboring grid points trap the actual endpoints.
private theorem abs_sub_le_spacing {F : Set ℝ} (b : Neighbors F x) {t : ℝ} (ht : 0 < t)
    (hf : (⌊x / t⌋ : ℝ) * t ∈ F) (hc : (⌈x / t⌉ : ℝ) * t ∈ F) :
    |b.lower - x| ≤ t ∧ |b.upper - x| ≤ t := by
  have hl := mul_le_mul_of_nonneg_right (Int.floor_le (x / t)) ht.le
  have hu := mul_le_mul_of_nonneg_right (Int.le_ceil (x / t)) ht.le
  rw [div_mul_cancel₀ _ ht.ne'] at hl hu
  have hl' := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor (x / t)) ht
  have hu' := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (x / t)) ht
  rw [sub_mul, div_mul_cancel₀ _ ht.ne', one_mul] at hl'
  rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at hu'
  have hb₁ := b.lower_spec.2 ⟨hf, hl⟩
  have hb₂ := b.upper_spec.2 ⟨hc, hu⟩
  rw [abs_of_nonpos (sub_nonpos.mpr b.lower_spec.1.2),
    abs_of_nonneg (sub_nonneg.mpr b.upper_spec.1.2)]
  exact ⟨by linarith, by linarith⟩

/-- In binary precision $p \ge 1$ with unbounded exponents, each representable neighbor of
$x$ differs from $x$ by at most $2 \cdot 2^{-p}|x|$. This includes exact inputs and zero. -/
public theorem abs_sub_le (hp : 1 ≤ p) (b : Neighbors {y : ℝ | IsFloat p y} x) :
    |b.lower - x| ≤ (2 * 2 ^ (-(p : ℤ))) * |x| ∧
      |b.upper - x| ≤ (2 * 2 ^ (-(p : ℤ))) * |x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hmem : (0 : ℝ) ∈ {y : ℝ | IsFloat p y} := ⟨0, 0, by positivity, by simp⟩
    have hl := le_antisymm b.lower_spec.1.2 (b.lower_spec.2 ⟨hmem, le_rfl⟩)
    have hu := le_antisymm (b.upper_spec.2 ⟨hmem, le_rfl⟩) b.upper_spec.1.2
    simp [hl, hu]
  have hs := (scaled_bounds hp hx).2.le
  obtain ⟨hf, hc⟩ := abs_floor_ceil_le (s := x / (2 : ℝ) ^ ulpExp p x) (2 ^ p)
    (by simpa using hs)
  have hgrid (k : ℤ) (hk : |k| ≤ 2 ^ p) : IsFloat p ((k : ℝ) * 2 ^ ulpExp p x) := by
    obtain ⟨m, d, hm, -, h⟩ := normalize_grid_point hp (ulpExp p x) k hk
    exact ⟨m, d, hm, h⟩
  obtain ⟨hl, hu⟩ := abs_sub_le_spacing b (two_zpow_pos _) (hgrid _ hf) (hgrid _ hc)
  exact ⟨hl.trans (grid_spacing_le hx), hu.trans (grid_spacing_le hx)⟩

/-- The same endpoint bound holds in a bounded binary format of precision $p \ge 1$ when
$2^{q_{\min}+p-1} \le |x| \le (2^p-1)2^{q_{\max}}$. These are the smallest positive normal
and largest finite values, respectively. -/
public theorem abs_sub_le_of_normal (hp : 1 ≤ p)
    (hlo : (2 : ℝ) ^ (qmin + ((p : ℤ) - 1)) ≤ |x|)
    (hhi : |x| ≤ (2 ^ p - 1) * 2 ^ qmax)
    (b : Neighbors {y : ℝ | IsFloatIn p qmin qmax y} x) :
    |b.lower - x| ≤ (2 * 2 ^ (-(p : ℤ))) * |x| ∧
      |b.upper - x| ≤ (2 * 2 ^ (-(p : ℤ))) * |x| := by
  have hax : 0 < |x| := (two_zpow_pos _).trans_le hlo
  have hx := abs_pos.mp hax
  have hlog₁ : qmin + ((p : ℤ) - 1) ≤ Int.log 2 |x| := by
    apply (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hax).mp
    simpa using hlo
  have hlt : |x| < (2 : ℝ) ^ (qmax + p) := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
    exact hhi.trans_lt (mul_lt_mul_of_pos_right (sub_lt_self _ zero_lt_one) (two_zpow_pos _))
  have hlog₂ : Int.log 2 |x| < qmax + p := by
    apply (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hax).mp
    simpa using hlt
  let e := ulpExp p x
  have he₁ : qmin ≤ e := by dsimp [e, ulpExp]; omega
  have he₂ : e ≤ qmax := by dsimp [e, ulpExp]; omega
  have hs := (scaled_bounds hp hx).2.le
  -- In the top binade the bounded significand excludes the carry in either direction.
  have htop (he : e = qmax) :
      |⌊x / (2 : ℝ) ^ e⌋| ≤ (2 : ℤ) ^ p - 1 ∧ |⌈x / (2 : ℝ) ^ e⌉| ≤ (2 : ℤ) ^ p - 1 := by
    apply abs_floor_ceil_le
    have ht : (0 : ℝ) < (2 : ℝ) ^ e := two_zpow_pos e
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, he]
    simpa using hhi
  have hgrid (k : ℤ) (hk : |k| ≤ 2 ^ p) (hkTop : e = qmax → |k| ≤ 2 ^ p - 1) :
      IsFloatIn p qmin qmax ((k : ℝ) * 2 ^ e) := by
    obtain ⟨m, d, hm, hd, h⟩ := normalize_grid_point hp e k hk
    rcases hd with rfl | ⟨rfl, hcarry⟩
    · exact ⟨m, e, hm, he₁, he₂, h⟩
    · have hnext : e + 1 ≤ qmax := by
        by_contra hn
        have hk' := hkTop (by omega)
        omega
      exact ⟨m, e + 1, hm, by omega, hnext, h⟩
  obtain ⟨hf, hc⟩ := abs_floor_ceil_le (s := x / (2 : ℝ) ^ e) (2 ^ p) (by simpa [e] using hs)
  obtain ⟨hl, hu⟩ := abs_sub_le_spacing b (two_zpow_pos e)
    (hgrid _ hf (fun he => (htop he).1)) (hgrid _ hc (fun he => (htop he).2))
  exact ⟨hl.trans (grid_spacing_le hx), hu.trans (grid_spacing_le hx)⟩

private theorem ae_law_of_endpoints {F : Set ℝ} (b : Neighbors F x) {P : ℝ → Prop}
    (hl : P b.lower) (hu : P b.upper) : ∀ᵐ y ∂b.law, P y := by
  rw [ae_iff, b.law_eq_bernoulli]
  refine measure_mono_null (t := ({b.upper, b.lower} : Set ℝ)ᶜ) ?_ ?_
  · intro y hy
    change ¬ P y at hy
    change y ∉ ({b.upper, b.lower} : Set ℝ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact hy hu
    · exact hy hl
  · exact bernoulliMeasure_apply_of_notMem_of_notMem _
      ((measurableSet_singleton b.lower).insert b.upper).compl (by simp) (by simp)

private theorem exists_relative_error {y : ℝ} (h : |y - x| ≤ (2 * 2 ^ (-(p : ℤ))) * |x|) :
    ∃ δ : ℝ, |δ| ≤ 2 * 2 ^ (-(p : ℤ)) ∧ y = x * (1 + δ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hy : y = 0 := by simpa using h
    exact ⟨0, abs_zero.trans_le (by positivity), by simp [hy]⟩
  refine ⟨(y - x) / x, ?_, ?_⟩
  · rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hx)).mpr h
  · field_simp
    ring

/-- **One-step stochastic rounding in an unbounded binary format.** At precision $p \ge 1$,
proportional stochastic rounding returns $x(1+\delta)$ with $|\delta| \le 2 \cdot 2^{-p}$
almost surely; for $x=0$ one can take $\delta=0$. -/
public theorem ae_exists_eq_mul_one_add (hp : 1 ≤ p) (b : Neighbors {y : ℝ | IsFloat p y} x) :
    ∀ᵐ y ∂b.law, ∃ δ : ℝ, |δ| ≤ 2 * 2 ^ (-(p : ℤ)) ∧ y = x * (1 + δ) := by
  obtain ⟨hl, hu⟩ := abs_sub_le hp b
  exact ae_law_of_endpoints b (exists_relative_error hl) (exists_relative_error hu)

/-- **One-step stochastic rounding in the normal range.** At precision $p \ge 1$, in a bounded
binary format with $2^{q_{\min}+p-1} \le |x| \le (2^p-1)2^{q_{\max}}$, proportional stochastic
rounding returns $x(1+\delta)$ with $|\delta| \le 2 \cdot 2^{-p}$ almost surely. -/
public theorem ae_exists_eq_mul_one_add_of_normal (hp : 1 ≤ p)
    (hlo : (2 : ℝ) ^ (qmin + ((p : ℤ) - 1)) ≤ |x|)
    (hhi : |x| ≤ (2 ^ p - 1) * 2 ^ qmax)
    (b : Neighbors {y : ℝ | IsFloatIn p qmin qmax y} x) :
    ∀ᵐ y ∂b.law, ∃ δ : ℝ, |δ| ≤ 2 * 2 ^ (-(p : ℤ)) ∧ y = x * (1 + δ) := by
  obtain ⟨hl, hu⟩ := abs_sub_le_of_normal hp hlo hhi b
  exact ae_law_of_endpoints b (exists_relative_error hl) (exists_relative_error hu)

private theorem min_spacing_le_of_pos {y : ℝ} (hy : 0 < y) (hf : IsFloatIn p qmin qmax y) :
    (2 : ℝ) ^ qmin ≤ y := by
  obtain ⟨m, e, -, he, -, rfl⟩ := hf
  have hm : (0 : ℤ) < m := by
    exact_mod_cast (pos_of_mul_pos_left hy (two_zpow_pos e).le : (0 : ℝ) < (m : ℝ))
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  calc
    (2 : ℝ) ^ qmin ≤ (2 : ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ ≤ (m : ℝ) * 2 ^ e := le_mul_of_one_le_left (two_zpow_pos e).le hm'

/-- **Relative error at a subnormal midpoint.** In a nonempty bounded binary format with
precision $p \ge 2$, the smallest positive representable value $\eta = 2^{q_{\min}}$ is
subnormal. At input $x = \eta/2$ the neighbors are $0$ and $\eta$, the upper-endpoint weight
is $1/2$, and $|(y-x)/x| = 1$ for either rounded value $y$. -/
public theorem exists_subnormal_midpoint_neighbors (hp : 2 ≤ p) (hq : qmin ≤ qmax) :
    let η : ℝ := 2 ^ qmin
    let x := η / 2
    η < (2 : ℝ) ^ (qmin + ((p : ℤ) - 1)) ∧
      ∃ b : Neighbors {y : ℝ | IsFloatIn p qmin qmax y} x,
        b.lower = 0 ∧ b.upper = η ∧ (b.probabilityUp : ℝ) = 1 / 2 ∧
          |(b.lower - x) / x| = 1 ∧ |(b.upper - x) / x| = 1 := by
  dsimp only
  let η : ℝ := 2 ^ qmin
  have hη : 0 < η := two_zpow_pos qmin
  have hx : 0 < η / 2 := half_pos hη
  have hsmall : η / 2 < η := half_lt_self hη
  have hnormal : η < (2 : ℝ) ^ (qmin + ((p : ℤ) - 1)) :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  let b : Neighbors {y : ℝ | IsFloatIn p qmin qmax y} (η / 2) :=
    { lower := 0
      upper := η
      lower_spec := ⟨⟨⟨0, qmin, by positivity, le_rfl, hq, by simp⟩, hx.le⟩, fun y hy => by
        by_contra! hypos
        exact (not_le_of_gt hsmall) ((min_spacing_le_of_pos hypos hy.1).trans hy.2)⟩
      upper_spec := ⟨⟨⟨1, qmin, by
          have hp' : (1 : ℤ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
          simpa using hp', le_rfl, hq, by simp [η]⟩, hsmall.le⟩, fun y hy =>
            min_spacing_le_of_pos (hx.trans_le hy.2) hy.1⟩ }
  refine ⟨hnormal, b, rfl, rfl, ?_, ?_, ?_⟩
  · rw [b.probabilityUp_eq hη]
    change (η / 2 - 0) / (η - 0) = 1 / 2
    simp only [sub_zero]
    field_simp
  · change |(0 - η / 2) / (η / 2)| = 1
    rw [zero_sub, neg_div, div_self hx.ne', abs_neg, abs_one]
  · change |(η - η / 2) / (η / 2)| = 1
    rw [show η - η / 2 = η / 2 by ring, div_self hx.ne', abs_one]

end Cslib.Algorithms.Lean.Numerical.StochasticRounding
