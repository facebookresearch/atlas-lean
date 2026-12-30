/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.PlanarLinearization
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equilibria of two competitors with fear

For nonnegative fear, the three axial equilibria and the polynomial description of all
positive equilibria hold even when the polynomial drops in degree. In the two-root regime
the equilibrium with smaller second coordinate and the one with only the second species
are both locally exponentially stable relative to forward solutions.
-/

public noncomputable section

open Set MathlibExt.Analysis.ODE MathlibExt.Biology.Dynamics.PlanarStability

namespace Domains.Biology.Dynamics.LotkaVolterraWithFear

/-- Positive real growth rates `a₁, a₂`, self-competition coefficients `b₁, b₂` and
cross-competition coefficients `c₁, c₂`, indexed by the species whose growth they affect. -/
structure Rates where
  a₁ : ℝ
  a₂ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  ha₁ : 0 < a₁
  ha₂ : 0 < a₂
  hb₁ : 0 < b₁
  hb₂ : 0 < b₂
  hc₁ : 0 < c₁
  hc₂ : 0 < c₂

variable (p : Rates)

/-- At real fear level `k` and state `(u,v)`, the reaction rates are
`u(a₁ − b₁u − c₁v)` and `v(a₂/(1 + ku) − b₂v − c₂u)`. The six coefficients are positive.
The ecological model uses `k,u,v ≥ 0`; outside it, division by zero gives zero.

Source: [V. Srivastava, E. M. Takyi and R. D. Parshad, *The effect of “fear” on two species
competition* (Theorem 2.1)][srivastava2022fear] (not read; unverified). -/
abbrev field (k : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (p.a₁ - p.b₁ * z.1 - p.c₁ * z.2),
   z.2 * (p.a₂ / (1 + k * z.1) - p.b₂ * z.2 - p.c₂ * z.1))

private theorem field_sink_of_slopes {k u v : ℝ} (hd : 0 < 1 + k * u) (hv : 0 < v)
    (hf : field p k (u, v) = 0)
    (ha : p.a₁ - p.b₁ * u - p.c₁ * v - p.b₁ * u < 0)
    (hdet : 0 < -(p.a₁ - p.b₁ * u - p.c₁ * v - p.b₁ * u) * p.b₂ -
      p.c₁ * u * (p.c₂ + k * p.a₂ / (1 + k * u) ^ 2)) :
    IsLocallyExponentiallyStable (field p k) (u, v) := by
  have hr := (mul_eq_zero.mp (show v * (p.a₂ / (1 + k * u) - p.b₂ * v - p.c₂ * u) = 0
    from congrArg Prod.snd hf)).resolve_left hv.ne'
  have du := hasFDerivAt_fst (𝕜 := ℝ) (p := (u, v))
  have dv := hasFDerivAt_snd (𝕜 := ℝ) (p := (u, v))
  have di := (hasDerivAt_inv hd.ne').comp_hasFDerivAt (u, v) ((du.const_mul k).const_add 1)
  have df := (du.mul (((du.const_mul p.b₁).const_sub p.a₁).sub (dv.const_mul p.c₁))).prodMk
    (dv.mul (((di.const_mul p.a₂).sub (dv.const_mul p.b₂)).sub (du.const_mul p.c₂)))
  simp only [field, div_eq_mul_inv] at hf ⊢
  refine PlanarLinearization.isLocallyExponentiallyStable_of_hasFDerivAt
    (a := p.a₁ - p.b₁ * u - p.c₁ * v - p.b₁ * u) (b := -p.c₁ * u)
    (c := -v * (p.c₂ + k * p.a₂ / (1 + k * u) ^ 2)) (d := -p.b₂ * v) hf df ?_ ?_
  · intro x y
    apply Prod.ext
    · simp; ring
    · simp [div_eq_mul_inv, mul_assoc] at hr ⊢
      linear_combination y * hr
  · rw [isHurwitz_iff_trace_neg_and_det_pos, Matrix.trace_fin_two, Matrix.det_fin_two]
    constructor
    · exact add_neg ha (mul_neg_of_neg_of_pos (neg_neg_of_pos p.hb₂) hv)
    · change 0 < (p.a₁ - p.b₁ * u - p.c₁ * v - p.b₁ * u) * (-p.b₂ * v) -
        -p.c₁ * u * (-v * (p.c₂ + k * p.a₂ / (1 + k * u) ^ 2))
      linarith only [mul_pos hdet hv]

private theorem axial_zeros (k u v : ℝ) :
    (u = 0 ∨ v = 0) ∧ field p k (u, v) = 0 ↔
      (u, v) = (0, 0) ∨ (u, v) = (p.a₁ / p.b₁, 0) ∨ (u, v) = (0, p.a₂ / p.b₂) := by
  constructor
  · rintro ⟨hu | hv, h⟩
    · subst u
      have h' : v = 0 ∨ p.a₂ - p.b₂ * v = 0 := by simpa [field] using congrArg Prod.snd h
      rcases h' with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Prod.ext rfl ((eq_div_iff p.hb₂.ne').2 (by dsimp; linarith))))
    · subst v
      have h' : u = 0 ∨ p.a₁ - p.b₁ * u = 0 := by simpa [field] using congrArg Prod.fst h
      rcases h' with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Prod.ext ((eq_div_iff p.hb₁.ne').2 (by dsimp; linarith)) rfl))
  · simp only [Prod.mk.injEq]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [field, mul_div_cancel₀ _ p.hb₁.ne', mul_div_cancel₀ _ p.hb₂.ne']

/-- Equilibrium and stability assertions for the reaction field with positive rates and real `k`.
Write `g = b₁b₂ − c₁c₂`, `U(v) = (a₁ − c₁v)/b₁` and `Q(v) = Av² + Bv + C`, where
`A = kc₁g`, `B = kc₁c₂a₁ − (b₁ + ka₁)g`, `C = b₁²a₂ − (b₁ + ka₁)c₂a₁`.
The axial zeros are precisely the origin and the two single-species carrying capacities.
Positive zeros are precisely `(U(v),v)` for roots of `Q` in `(0,a₁/c₁)`, even if `A = 0`.
If `b₁b₂ > 2c₁c₂`, `k < (b₁²a₂ − a₁c₂b₁)/(a₁²c₂)`, `D = B² − 4AC > 0` and both
`x = (−B − √D)/(2A)` and `y = (−B + √D)/(2A)` lie in that interval, then `k > 0`, `x < y`,
these give exactly two positive zeros, and `(U(x),x)` and `(0,a₂/b₂)` are locally exponentially
stable relative to forward solutions. A zero denominator gives zero; a negative radicand gives
zero. Stability is a uniform exponential decay estimate for solutions defined for all
nonnegative times, not a claim of existence. -/
abbrev EquilibriumLaw (k : ℝ) : Prop :=
  let g := p.b₁ * p.b₂ - p.c₁ * p.c₂
  let U := fun v => (p.a₁ - p.c₁ * v) / p.b₁
  let A := k * p.c₁ * g
  let B := k * p.c₁ * p.c₂ * p.a₁ - (p.b₁ + k * p.a₁) * g
  let C := p.b₁ ^ 2 * p.a₂ - (p.b₁ + k * p.a₁) * p.c₂ * p.a₁
  let D := discrim A B C
  let x := (-B - Real.sqrt D) / (2 * A)
  let y := (-B + Real.sqrt D) / (2 * A)
  let interior := fun u v => 0 < u ∧ 0 < v ∧ field p k (u, v) = 0
  (∀ u v, (u = 0 ∨ v = 0) ∧ field p k (u, v) = 0 ↔
    (u, v) = (0, 0) ∨ (u, v) = (p.a₁ / p.b₁, 0) ∨ (u, v) = (0, p.a₂ / p.b₂)) ∧
  (∀ u v, interior u v ↔ v ∈ Ioo 0 (p.a₁ / p.c₁) ∧ u = U v ∧ A * (v * v) + B * v + C = 0) ∧
  (2 * p.c₁ * p.c₂ < p.b₁ * p.b₂ →
    k < (p.b₁ ^ 2 * p.a₂ - p.a₁ * p.c₂ * p.b₁) / (p.a₁ ^ 2 * p.c₂) →
    0 < D → x ∈ Ioo 0 (p.a₁ / p.c₁) → y ∈ Ioo 0 (p.a₁ / p.c₁) →
    0 < k ∧ x < y ∧ (∀ u v, interior u v ↔ (u, v) = (U x, x) ∨ (u, v) = (U y, y)) ∧
    IsLocallyExponentiallyStable (field p k) (U x, x) ∧
    IsLocallyExponentiallyStable (field p k) (0, p.a₂ / p.b₂))

-- The derivative at the smaller root gives the determinant sign. The constant coefficient
-- and the two positive roots fix the orientation even without an assumed leading sign.
private theorem roots_and_slopes {A B C : ℝ} (hC : 0 < C) (hD : 0 < discrim A B C) :
    let x := (-B - Real.sqrt (discrim A B C)) / (2 * A)
    let y := (-B + Real.sqrt (discrim A B C)) / (2 * A)
    0 < x → 0 < y → 0 < A ∧ x < y ∧ 2 * A * x + B < 0 ∧
      ∀ v, A * (v * v) + B * v + C = A * (v - x) * (v - y) := by
  intro x y hx hy
  have ha : A ≠ 0 := by
    rintro rfl
    simp [x] at hx
  have hs := Real.sqrt_pos.2 hD
  have hx' : x * (2 * A) = -B - Real.sqrt (discrim A B C) :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ha)
  have hy' : y * (2 * A) = -B + Real.sqrt (discrim A B C) :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ha)
  have hsum : B = -A * (x + y) := by linarith only [hx', hy']
  have hq := (quadratic_eq_zero_iff ha (Real.mul_self_sqrt hD.le).symm x).2 (Or.inr rfl)
  have hprod : C = A * (x * y) := by linear_combination hq - x * hsum
  have hA := pos_of_mul_pos_left (hprod ▸ hC : 0 < A * (x * y)) (mul_pos hx hy).le
  refine ⟨hA, (mul_lt_mul_iff_left₀ (show 0 < 2 * A by positivity)).mp ?_,
    by linarith only [hx', hs], fun v => ?_⟩
  · linarith only [hx', hy', hs]
  · linear_combination v * hsum + hprod

private theorem coexistence_sink {k u v : ℝ} (hk : 0 ≤ k) (hu : 0 < u) (hv : 0 < v)
    (hf : field p k (u, v) = 0)
    (hs : k * p.c₁ * (p.c₂ * u + p.b₂ * v) <
      (p.b₁ * p.b₂ - p.c₁ * p.c₂) * (1 + k * u)) :
    IsLocallyExponentiallyStable (field p k) (u, v) := by
  have hd : 0 < 1 + k * u := by positivity
  have h₁ := (mul_eq_zero.mp (show u * (p.a₁ - p.b₁ * u - p.c₁ * v) = 0
    from congrArg Prod.fst hf)).resolve_left hu.ne'
  have h₂ := (mul_eq_zero.mp (show v * (p.a₂ / (1 + k * u) - p.b₂ * v - p.c₂ * u) = 0
    from congrArg Prod.snd hf)).resolve_left hv.ne'
  have he : p.a₂ = (p.c₂ * u + p.b₂ * v) * (1 + k * u) :=
    (div_eq_iff hd.ne').mp (by linarith only [h₂])
  apply field_sink_of_slopes p hd hv hf
  · linarith only [h₁, mul_pos p.hb₁ hu]
  · rw [h₁, he]
    field_simp
    linarith only [mul_lt_mul_of_pos_left hs hu]

/-- **Equilibria and mixed bistability for competition with fear.** With six positive rates and
`k ≥ 0`, the axial zeros are `(0,0)`, `(a₁/b₁,0)` and `(0,a₂/b₂)`. The positive zeros are
`((a₁ − c₁v)/b₁,v)` for roots in `(0,a₁/c₁)` of
`b₁²a₂ − (b₁ + k(a₁ − c₁v))(c₂a₁ + (b₁b₂ − c₁c₂)v)`, including drops in degree.
If `b₁b₂ > 2c₁c₂`, `k < (b₁²a₂ − a₁c₂b₁)/(a₁²c₂)`, the discriminant is positive and the two
quadratic-formula values are in that interval, then `k > 0` and these values in increasing
order give exactly two positive zeros. The smaller one in `v` and the `v`-only equilibrium
are locally exponentially stable relative to forward solutions. Both the explicit root
restrictions and the exponential estimates in `EquilibriumLaw` are derived here.

Source: [V. Srivastava, E. M. Takyi and R. D. Parshad, *The effect of “fear” on two species
competition* (Theorems 2.1 and 2.18)][srivastava2022fear] (not read; unverified). -/
theorem equilibria_and_bistability {k : ℝ} (hk : 0 ≤ k) : EquilibriumLaw p k := by
  unfold EquilibriumLaw
  intro g U A B C D x y interior
  have hc := p.hc₁
  have hb := p.hb₁
  have poly (u v : ℝ) (he : p.a₁ = p.b₁ * u + p.c₁ * v) :
      A * (v * v) + B * v + C = p.b₁ ^ 2 * (p.a₂ - (p.b₂ * v + p.c₂ * u) * (1 + k * u)) := by
    dsimp only [A, B, C, g]
    rw [he]
    ring
  have roots (u v : ℝ) : interior u v ↔
      v ∈ Ioo 0 (p.a₁ / p.c₁) ∧ u = U v ∧ A * (v * v) + B * v + C = 0 := by
    have hvEq (hu : 0 < u) (he : p.a₁ = p.b₁ * u + p.c₁ * v) :
        A * (v * v) + B * v + C = 0 ↔ p.a₂ / (1 + k * u) - p.b₂ * v - p.c₂ * u = 0 := by
      rw [poly u v he, mul_eq_zero, or_iff_right (pow_ne_zero 2 hb.ne'), sub_eq_zero,
        ← div_eq_iff (show 1 + k * u ≠ 0 by positivity)]
      constructor <;> intro h <;> linarith only [h]
    constructor
    · rintro ⟨hu, hv, hf⟩
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hf
      have e := (mul_eq_zero.mp h₁).resolve_left hu.ne'
      have he : p.a₁ = p.b₁ * u + p.c₁ * v := by linarith only [e]
      exact ⟨⟨hv, (lt_div_iff₀ hc).2 (by linarith only [he, mul_pos hb hu])⟩,
        (eq_div_iff hb.ne').2 (by linarith only [he]),
        (hvEq hu he).mpr ((mul_eq_zero.mp h₂).resolve_left hv.ne')⟩
    · rintro ⟨⟨hv, hv'⟩, he, hq⟩
      have hu : 0 < u := he.symm ▸ div_pos (sub_pos.mpr
        (by linarith only [(lt_div_iff₀ hc).mp hv'])) hb
      have he' : p.a₁ = p.b₁ * u + p.c₁ * v := by linarith only [(eq_div_iff hb.ne').mp he]
      exact ⟨hu, hv, Prod.ext (mul_eq_zero.mpr (Or.inr (by dsimp; linarith only [he'])))
        (mul_eq_zero.mpr (Or.inr ((hvEq hu he').mp hq)))⟩
  refine ⟨axial_zeros p k, roots, ?_⟩
  intro hgap hmax hD hx hy
  have hC : 0 < C := by
    dsimp only [C]
    linarith only [(lt_div_iff₀ (mul_pos (sq_pos_of_pos p.ha₁) p.hc₂)).mp hmax]
  obtain ⟨hA, hxy, hs, hfactor⟩ := roots_and_slopes hC hD hx.1 hy.1
  have hg : 0 < g := by dsimp only [g]; linarith only [hgap, mul_pos hc p.hc₂]
  have hk' : 0 < k := pos_of_mul_pos_left (pos_of_mul_pos_left hA hg.le) hc.le
  have both (u v : ℝ) : interior u v ↔ (u, v) = (U x, x) ∨ (u, v) = (U y, y) := by
    rw [roots, hfactor, mul_eq_zero, mul_eq_zero, or_iff_right hA.ne', sub_eq_zero, sub_eq_zero]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨_, hu, hv | hv⟩
      · exact Or.inl ⟨hu.trans (congrArg U hv), hv⟩
      · exact Or.inr ⟨hu.trans (congrArg U hv), hv⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hx, rfl, Or.inl rfl⟩
      · exact ⟨hy, rfl, Or.inr rfl⟩
  refine ⟨hk', hxy, both, ?_, ?_⟩
  · obtain ⟨hu, hv, hf⟩ := (both (U x) x).mpr (Or.inl rfl)
    apply coexistence_sink p hk hu hv hf
    have eq : p.a₁ = p.b₁ * U x + p.c₁ * x := by
      dsimp only [U]
      rw [mul_div_cancel₀ _ hb.ne']
      ring
    have h : 2 * A * x + B < 0 := hs
    dsimp only [A, B, g] at h
    rw [eq] at h
    apply (mul_lt_mul_iff_right₀ hb).mp
    linarith only [h]
  · have h0 := (axial_zeros p k 0 (p.a₂ / p.b₂)).mpr (Or.inr (Or.inr rfl))
    have hm := hfactor (p.a₁ / p.c₁)
    rw [poly 0 _ (by rw [mul_zero, zero_add, mul_div_cancel₀ _ hc.ne'])] at hm
    have hpos : 0 < p.a₂ - p.b₂ * (p.a₁ / p.c₁) := by
      simp only [mul_zero, add_zero, mul_one] at hm
      apply pos_of_mul_pos_right _ (sq_nonneg p.b₁)
      rw [hm]
      exact mul_pos (mul_pos hA (sub_pos.mpr hx.2)) (sub_pos.mpr hy.2)
    have hneg : p.a₁ - p.c₁ * (p.a₂ / p.b₂) < 0 := by
      have hb' := p.hb₂
      field_simp at hpos ⊢
      linarith only [hpos]
    apply field_sink_of_slopes p (by simp) (div_pos p.ha₂ p.hb₂) h0.2
    · simpa using hneg
    · simpa using mul_pos (neg_pos.mpr hneg) p.hb₂

open Filter Topology

/-- For positive rates and a real fear level `k`, there is both a strictly positive zero and
a zero on the boundary of the nonnegative quadrant, each locally asymptotically stable for
the reaction field. Each is Lyapunov stable and attracts all forward solutions starting
sufficiently close. Forward solutions solve the equation at every nonnegative time with
two-sided derivatives; the condition does not assert their existence. -/
abbrev MixedBistability (k : ℝ) : Prop :=
  let stable := fun z => IsLyapunovStable (field p k) z ∧
    ∃ r > 0, ∀ w : ℝ → ℝ × ℝ, IsForwardSolution (field p k) w →
      ‖w 0 - z‖ < r → Tendsto w atTop (𝓝 z)
  (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ field p k (u, v) = 0 ∧ stable (u, v)) ∧
  ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ (u = 0 ∨ v = 0) ∧ field p k (u, v) = 0 ∧ stable (u, v)

/-- Some positive rates and a strictly positive fear level give simultaneous local asymptotic
stability at a positive equilibrium and a boundary equilibrium, relative to forward solutions.
Here stability means Lyapunov stability and attraction of all sufficiently close forward
solutions, without a solution existence claim.

Source: [V. Srivastava, E. M. Takyi and R. D. Parshad, *The effect of “fear” on two species
competition* (abstract)][srivastava2022fear]. -/
theorem exists_bistable_with_fear : ∃ q : Rates, ∃ k > 0, MixedBistability q k := by
  let q : Rates := ⟨3, 15, 1, 3, 1, 1, by norm_num, by norm_num, one_pos, by norm_num,
    one_pos, one_pos⟩
  -- Here Q(v) = 2v² - 5v + 3. Its two roots are 1 and 3/2.
  have h := (equilibria_and_bistability q (k := 1) zero_le_one).2.2
  norm_num [q, discrim, mem_Ioo] at h
  have stable (z : ℝ × ℝ) (h : IsLocallyExponentiallyStable (field q 1) z) :
      IsLyapunovStable (field q 1) z ∧ ∃ r > 0, ∀ w : ℝ → ℝ × ℝ,
        IsForwardSolution (field q 1) w → ‖w 0 - z‖ < r → Tendsto w atTop (𝓝 z) := by
    refine ⟨h.isLyapunovStable, ?_⟩
    obtain ⟨r, M, a, hr, _, ha, hdec⟩ := h
    refine ⟨r, hr, fun w hw hw₀ => ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ => M * Real.exp (-(a * t)) * ‖w 0 - z‖) atTop (𝓝 0) := by
      have he := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
      simpa [Function.comp_def, neg_mul] using (he.const_mul M).mul_const ‖w 0 - z‖
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ((eventually_ge_atTop 0).mono
      fun t ht => hdec w hw hw₀ t ht) hlim
  refine ⟨q, 1, one_pos, ⟨2, 1, by norm_num, one_pos, ?_, stable _ h.2.1⟩,
    0, 5, le_rfl, by norm_num, Or.inl rfl, ?_, stable _ h.2.2⟩ <;>
    norm_num [field, q, Prod.ext_iff]

end Domains.Biology.Dynamics.LotkaVolterraWithFear
