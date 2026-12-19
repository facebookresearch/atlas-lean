/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Set.Card

/-!
# Quadratic endemic-equilibrium condition for backward bifurcation

This module classifies the endemic equilibria of compartmental models in which
every endemic equilibrium is determined by its strictly positive force of
infection, and the equilibrium condition reduces to a quadratic
`b₀ * x ^ 2 + b₁ * x + b₂ = 0` with `b₀ > 0` and `b₂` of the sign of `1 - R₀`.
The main result is `endemic_equilibrium_classification`: one endemic equilibrium
when `R₀ > 1`, or when `b₁ < 0` and either `b₂ = 0` or the discriminant
vanishes; two when `R₀ < 1`, `b₁ < 0` and the discriminant is positive;
otherwise none. It also records the double-root factorization at the boundary
and the discriminant identity. The proof counts positive roots of the quadratic
in each case and transfers the count along the assumed bijection between
endemic equilibria and positive roots.

## References

* M. A. Khan, A. Atangana, E. Alzahrani and Fatmawati, "The dynamics of COVID-19
  with quarantined and isolation", Advances in Difference Equations (2020) 425,
  Theorem 2, https://doi.org/10.1186/s13662-020-02882-9;
* M. A. Aba Oud et al., "A fractional order mathematical model for COVID-19
  dynamics with quarantine, isolation, and environmental viral load", Advances
  in Difference Equations (2021) 106, Theorem 3,
  https://doi.org/10.1186/s13662-021-03265-4;
* Z.-H. Shen et al., "Mathematical modeling and optimal control of the COVID-19
  dynamics", Results in Physics 31 (2021) 105028, Theorems 3–5,
  https://doi.org/10.1016/j.rinp.2021.105028.
-/

@[expose] public section

namespace Domains.Biology.QuadraticEndemicEquilibrium

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- The discriminant vanishes exactly when `b₁ ^ 2 = 4 * b₀ * b₂`. -/
private theorem discrim_eq_zero_iff_sq (b₀ b₁ b₂ : ℝ) :
    discrim b₀ b₁ b₂ = 0 ↔ b₁ ^ 2 = 4 * b₀ * b₂ := by
  unfold discrim
  constructor <;> intro h <;> linarith

/-- A quadratic with negative discriminant has no roots at all. -/
private theorem no_root_of_discrim_neg (b₀ b₁ b₂ : ℝ)
    (hΔ : discrim b₀ b₁ b₂ < 0) (x : ℝ)
    (hx : b₀ * x ^ 2 + b₁ * x + b₂ = 0) : False := by
  have hne : ∀ s : ℝ, discrim b₀ b₁ b₂ ≠ s ^ 2 :=
    fun s => ne_of_lt (lt_of_lt_of_le hΔ (sq_nonneg s))
  exact quadratic_ne_zero_of_discrim_ne_sq hne x (by simpa [pow_two] using hx)

/-- With `b₀ > 0`, `b₁ ≥ 0` and `b₂ ≥ 0`, the quadratic has no root with `0 < x`. -/
private theorem no_pos_root_of_nonneg (b₀ b₁ b₂ : ℝ) (hb₀ : 0 < b₀)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (x : ℝ) (hx0 : 0 < x)
    (hx : b₀ * x ^ 2 + b₁ * x + b₂ = 0) : False := by
  have h1 : 0 < b₀ * x ^ 2 := mul_pos hb₀ (pow_pos hx0 2)
  have h2 : 0 ≤ b₁ * x := mul_nonneg hb₁ hx0.le
  have hpos : 0 < b₀ * x ^ 2 + b₁ * x + b₂ := by linarith
  linarith

/-- With `b₀ ≠ 0` and positive discriminant, there is `s > 0` with
`s ^ 2 = discrim b₀ b₁ b₂`, and the roots of `b₀ * x ^ 2 + b₁ * x + b₂` are exactly
`(-b₁ + s) / (2 * b₀)` and `(-b₁ - s) / (2 * b₀)`. -/
private theorem roots_of_discrim_pos (b₀ b₁ b₂ : ℝ) (hb₀ : b₀ ≠ 0)
    (hΔ : 0 < discrim b₀ b₁ b₂) :
    ∃ s : ℝ, 0 < s ∧ s ^ 2 = discrim b₀ b₁ b₂ ∧ ∀ x : ℝ, b₀ * x ^ 2 + b₁ * x + b₂ = 0 ↔
      x = (-b₁ + s) / (2 * b₀) ∨ x = (-b₁ - s) / (2 * b₀) := by
  refine ⟨√(discrim b₀ b₁ b₂), Real.sqrt_pos.mpr hΔ, Real.sq_sqrt hΔ.le, fun x => ?_⟩
  rw [pow_two]
  exact quadratic_eq_zero_iff hb₀ (Real.mul_self_sqrt hΔ.le).symm x

/-- With `b₀ > 0` and `b₂ < 0`, there is exactly one positive root. -/
private theorem unique_pos_root_of_neg (b₀ b₁ b₂ : ℝ) (hb₀ : 0 < b₀)
    (hb₂ : b₂ < 0) :
    ∃ x0 : ℝ, 0 < x0 ∧ b₀ * x0 ^ 2 + b₁ * x0 + b₂ = 0 ∧
      ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 → x = x0 := by
  have hb₀' : b₀ ≠ 0 := ne_of_gt hb₀
  have h4 : 4 * b₀ * b₂ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) hb₀) hb₂
  have hΔgt : b₁ ^ 2 < discrim b₀ b₁ b₂ := by unfold discrim; linarith
  have hΔ : 0 < discrim b₀ b₁ b₂ := lt_of_le_of_lt (sq_nonneg b₁) hΔgt
  obtain ⟨s, hs_pos, hs2, hsol⟩ := roots_of_discrim_pos b₀ b₁ b₂ hb₀' hΔ
  have hsq : b₁ ^ 2 < s ^ 2 := hs2 ▸ hΔgt
  have habs : |b₁| < s := abs_lt_of_sq_lt_sq hsq hs_pos.le
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hpos_num : 0 < -b₁ + s := by linarith
  have hneg_num : -b₁ - s < 0 := by linarith
  have hden : 0 < 2 * b₀ := by positivity
  refine ⟨(-b₁ + s) / (2 * b₀), div_pos hpos_num hden, (hsol _).mpr (Or.inl rfl), ?_⟩
  · intro x hx0 hx
    rcases (hsol x).mp hx with hpos_root | hneg_root
    · exact hpos_root
    · exfalso
      have hlt : (-b₁ - s) / (2 * b₀) < 0 :=
        div_neg_of_neg_of_pos hneg_num hden
      rw [hneg_root] at hx0
      linarith

/-- With `b₀ > 0`, `b₂ = 0` and `b₁ < 0`, the unique positive root is `-b₁ / b₀`. -/
private theorem unique_pos_root_of_zero (b₀ b₁ b₂ : ℝ) (hb₀ : 0 < b₀)
    (hb₁ : b₁ < 0) (hb₂ : b₂ = 0) :
    ∃ x0 : ℝ, 0 < x0 ∧ b₀ * x0 ^ 2 + b₁ * x0 + b₂ = 0 ∧
      ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 → x = x0 := by
  have hb₀' : b₀ ≠ 0 := ne_of_gt hb₀
  have hr_pos : 0 < -b₁ / b₀ := div_pos (neg_pos.mpr hb₁) hb₀
  refine ⟨-b₁ / b₀, hr_pos, ?_, ?_⟩
  · rw [hb₂]
    field_simp
    ring
  · intro x hx0 hx
    have hx0' : x ≠ 0 := ne_of_gt hx0
    have hfac : x * (b₀ * x + b₁) = 0 := by rw [hb₂] at hx; linear_combination hx
    rcases mul_eq_zero.mp hfac with hx00 | h2
    · exact absurd hx00 hx0'
    · rw [eq_div_iff hb₀']
      linear_combination h2

/-- With `b₀ > 0`, `b₁ < 0` and vanishing discriminant, the unique positive root is
`-b₁ / (2 * b₀)`. -/
private theorem unique_pos_root_of_disc_zero (b₀ b₁ b₂ : ℝ) (hb₀ : 0 < b₀)
    (hb₁ : b₁ < 0) (hΔ : discrim b₀ b₁ b₂ = 0) :
    0 < -b₁ / (2 * b₀) ∧
      b₀ * (-b₁ / (2 * b₀)) ^ 2 + b₁ * (-b₁ / (2 * b₀)) + b₂ = 0 ∧
      ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 → x = -b₁ / (2 * b₀) := by
  have hb₀' : b₀ ≠ 0 := ne_of_gt hb₀
  have hden : 0 < 2 * b₀ := by positivity
  have hsol : ∀ x : ℝ, b₀ * (x * x) + b₁ * x + b₂ = 0 ↔ x = -b₁ / (2 * b₀) :=
    fun x => quadratic_eq_zero_iff_of_discrim_eq_zero hb₀' hΔ x
  refine ⟨div_pos (neg_pos.mpr hb₁) hden, ?_, ?_⟩
  · have h := (hsol _).mpr rfl
    simpa [pow_two] using h
  · intro x _ hx
    have hx' : b₀ * (x * x) + b₁ * x + b₂ = 0 := by simpa [pow_two] using hx
    exact (hsol x).mp hx'

/-- With `b₀ > 0`, `b₂ > 0`, `b₁ < 0` and positive discriminant,
there are two positive roots. -/
private theorem two_pos_roots (b₀ b₁ b₂ : ℝ) (hb₀ : 0 < b₀) (hb₂ : 0 < b₂)
    (hb₁ : b₁ < 0) (hΔ : 0 < discrim b₀ b₁ b₂) :
    ∃ x1 x2 : ℝ, x1 ≠ x2 ∧ 0 < x1 ∧ b₀ * x1 ^ 2 + b₁ * x1 + b₂ = 0 ∧ 0 < x2 ∧
      b₀ * x2 ^ 2 + b₁ * x2 + b₂ = 0 ∧
      ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 → x = x1 ∨ x = x2 := by
  have hb₀' : b₀ ≠ 0 := ne_of_gt hb₀
  have h4 : 0 < 4 * b₀ * b₂ := by positivity
  obtain ⟨s, hs_pos, hs2, hsol⟩ := roots_of_discrim_pos b₀ b₁ b₂ hb₀' hΔ
  have hsq : s ^ 2 < (-b₁) ^ 2 := by
    rw [hs2]
    have hnb : (-b₁) ^ 2 = b₁ ^ 2 := by ring
    rw [hnb]
    unfold discrim
    linarith
  have hlt : s < -b₁ := (abs_lt_of_sq_lt_sq' hsq (neg_pos.mpr hb₁).le).2
  have hden : 0 < 2 * b₀ := by positivity
  have hnum1 : 0 < -b₁ + s := add_pos (neg_pos.mpr hb₁) hs_pos
  have hnum2 : 0 < -b₁ - s := by linarith
  have hx1 : 0 < (-b₁ + s) / (2 * b₀) := div_pos hnum1 hden
  have hx2 : 0 < (-b₁ - s) / (2 * b₀) := div_pos hnum2 hden
  have hne : (-b₁ + s) / (2 * b₀) ≠ (-b₁ - s) / (2 * b₀) := by
    intro hcon
    have h2b : (2 : ℝ) * b₀ ≠ 0 := ne_of_gt hden
    rw [div_eq_div_iff h2b h2b] at hcon
    have hcon2 : s * (2 * b₀) = 0 := by linear_combination hcon / 2
    rcases mul_eq_zero.mp hcon2 with hs0 | h2b0
    · exact absurd hs0 hs_pos.ne'
    · exact absurd h2b0 h2b
  refine ⟨(-b₁ + s) / (2 * b₀), (-b₁ - s) / (2 * b₀), hne, hx1, (hsol _).mpr (Or.inl rfl),
    hx2, (hsol _).mpr (Or.inr rfl), fun x _ hx => (hsol x).mp hx⟩

/-- Outside the one- and two-equilibrium cases, there is no positive root. -/
private theorem no_pos_root_of_neg_class (b₀ b₁ b₂ : ℝ) (hb₀ : 0 < b₀)
    (hN : ¬ (b₂ < 0 ∨ (b₁ < 0 ∧ (b₂ = 0 ∨ discrim b₀ b₁ b₂ = 0)) ∨
      (0 < b₂ ∧ b₁ < 0 ∧ 0 < discrim b₀ b₁ b₂))) (x : ℝ) (hx0 : 0 < x)
    (hx : b₀ * x ^ 2 + b₁ * x + b₂ = 0) : False := by
  simp only [not_or] at hN
  obtain ⟨hnA, hnB, hnC⟩ := hN
  rcases lt_trichotomy b₂ 0 with hb | hb | hb
  · exact absurd hb hnA
  · rcases lt_trichotomy b₁ 0 with hb1 | hb1 | hb1
    · exact absurd ⟨hb1, Or.inl hb⟩ hnB
    · exact no_pos_root_of_nonneg b₀ b₁ b₂ hb₀ (le_of_eq hb1.symm)
        (le_of_eq hb.symm) x hx0 hx
    · exact no_pos_root_of_nonneg b₀ b₁ b₂ hb₀ hb1.le (le_of_eq hb.symm) x hx0 hx
  · rcases lt_trichotomy b₁ 0 with hb1 | hb1 | hb1
    · rcases lt_trichotomy (discrim b₀ b₁ b₂) 0 with hd | hd | hd
      · exact no_root_of_discrim_neg b₀ b₁ b₂ hd x hx
      · exact absurd ⟨hb1, Or.inr hd⟩ hnB
      · exact absurd ⟨hb, hb1, hd⟩ hnC
    · exact no_pos_root_of_nonneg b₀ b₁ b₂ hb₀ (le_of_eq hb1.symm) hb.le x hx0 hx
    · exact no_pos_root_of_nonneg b₀ b₁ b₂ hb₀ hb1.le hb.le x hx0 hx

/-- With no positive root, the endemic set is empty. -/
private theorem encard_zero_of_no_pos_root {E : Type*} {equilibrium : E → Prop}
    {force : E → ℝ} {b₀ b₁ b₂ : ℝ}
    (hquadratic : ∀ e, equilibrium e → 0 < force e →
      b₀ * (force e) ^ 2 + b₁ * force e + b₂ = 0)
    (hN : ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 → False) :
    {e | equilibrium e ∧ 0 < force e}.encard = 0 := by
  rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨heq, hpos⟩ := he
  exact hN _ hpos (hquadratic e heq hpos)

/-- If `force` maps the endemic equilibria bijectively onto the positive roots of
`b₀ * x ^ 2 + b₁ * x + b₂`, both sets have the same cardinality. -/
private theorem encard_endemic_eq_encard_pos_roots {E : Type*} {equilibrium : E → Prop}
    {force : E → ℝ} {b₀ b₁ b₂ : ℝ}
    (hquadratic : ∀ e, equilibrium e → 0 < force e →
      b₀ * (force e) ^ 2 + b₁ * force e + b₂ = 0)
    (hinjective : ∀ e e', equilibrium e → 0 < force e → equilibrium e' → 0 < force e' →
      force e = force e' → e = e')
    (hsurjective : ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 →
      ∃ e, equilibrium e ∧ force e = x) :
    {e | equilibrium e ∧ 0 < force e}.encard =
      {x : ℝ | 0 < x ∧ b₀ * x ^ 2 + b₁ * x + b₂ = 0}.encard := by
  have hinj : Set.InjOn force {e | equilibrium e ∧ 0 < force e} :=
    fun e he e' he' => hinjective e e' he.1 he.2 he'.1 he'.2
  rw [← hinj.encard_image]
  congr 1
  ext x
  constructor
  · rintro ⟨e, ⟨heq, hpos⟩, rfl⟩
    exact ⟨hpos, hquadratic e heq hpos⟩
  · rintro ⟨hx, hqx⟩
    obtain ⟨e, heq, rfl⟩ := hsurjective x hx hqx
    exact ⟨e, ⟨heq, hx⟩, rfl⟩

/-- With a unique positive root, there is exactly one endemic equilibrium. -/
private theorem encard_one_of_unique_pos_root {E : Type*} {equilibrium : E → Prop}
    {force : E → ℝ} {b₀ b₁ b₂ : ℝ}
    (hquadratic : ∀ e, equilibrium e → 0 < force e →
      b₀ * (force e) ^ 2 + b₁ * force e + b₂ = 0)
    (hinjective : ∀ e e', equilibrium e → 0 < force e → equilibrium e' → 0 < force e' →
      force e = force e' → e = e')
    (hsurjective : ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 →
      ∃ e, equilibrium e ∧ force e = x)
    (h1 : ∃ x0 : ℝ, 0 < x0 ∧ b₀ * x0 ^ 2 + b₁ * x0 + b₂ = 0 ∧
      ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 → x = x0) :
    {e | equilibrium e ∧ 0 < force e}.encard = 1 := by
  obtain ⟨x0, hx0, hqx0, huniq⟩ := h1
  have hroots : {x : ℝ | 0 < x ∧ b₀ * x ^ 2 + b₁ * x + b₂ = 0} = {x0} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hx0, hqx0⟩, fun x hx => huniq x hx.1 hx.2⟩
  rw [encard_endemic_eq_encard_pos_roots hquadratic hinjective hsurjective, hroots,
    Set.encard_singleton]

/-- With two positive roots, there are exactly two endemic equilibria. -/
private theorem encard_two_of_two_pos_roots {E : Type*} {equilibrium : E → Prop}
    {force : E → ℝ} {b₀ b₁ b₂ : ℝ}
    (hquadratic : ∀ e, equilibrium e → 0 < force e →
      b₀ * (force e) ^ 2 + b₁ * force e + b₂ = 0)
    (hinjective : ∀ e e', equilibrium e → 0 < force e → equilibrium e' → 0 < force e' →
      force e = force e' → e = e')
    (hsurjective : ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 →
      ∃ e, equilibrium e ∧ force e = x)
    (h2 : ∃ x1 x2 : ℝ, x1 ≠ x2 ∧ 0 < x1 ∧ b₀ * x1 ^ 2 + b₁ * x1 + b₂ = 0 ∧
      0 < x2 ∧ b₀ * x2 ^ 2 + b₁ * x2 + b₂ = 0 ∧
      ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 → x = x1 ∨ x = x2) :
    {e | equilibrium e ∧ 0 < force e}.encard = 2 := by
  obtain ⟨x1, x2, hne, hx1, hqx1, hx2, hqx2, hcls⟩ := h2
  have hroots : {x : ℝ | 0 < x ∧ b₀ * x ^ 2 + b₁ * x + b₂ = 0} = {x1, x2} := by
    ext x
    refine ⟨fun hx => hcls x hx.1 hx.2, ?_⟩
    rintro (rfl | rfl)
    exacts [⟨hx1, hqx1⟩, ⟨hx2, hqx2⟩]
  rw [encard_endemic_eq_encard_pos_roots hquadratic hinjective hsurjective, hroots,
    Set.encard_pair hne]

/-- At a double root `r`, the quadratic factors as `b₀ * (x - r) ^ 2`. -/
private theorem factor_of_disc_zero (b₀ b₁ b₂ r : ℝ)
    (h2br : (2 * b₀) * r = -b₁) (hqr : b₀ * r ^ 2 + b₁ * r + b₂ = 0) (x : ℝ) :
    b₀ * x ^ 2 + b₁ * x + b₂ = b₀ * (x - r) ^ 2 := by
  linear_combination x * h2br + hqr - r * h2br

/-- Suppose endemic equilibria correspond bijectively, through their strictly positive
force of infection, to the positive roots of `b₀ λ² + b₁ λ + b₂`, where `b₀ > 0` and
`b₂` has the sign of `1 - R0 F V`, including equality. There is one endemic equilibrium
when `R₀ > 1`, or when `b₁ < 0` and either `b₂ = 0` or the discriminant is zero; there
are two when `R₀ < 1`, `b₁ < 0` and the discriminant is positive; otherwise there are
none. In particular, `b₁ ≥ 0` excludes endemic equilibria for `R₀ ≤ 1`.

The assumed disease-free equilibrium has zero force of infection. In the two-equilibrium
case it coexists with both endemic equilibria below `R₀ = 1`. When `b₂ > 0`, `b₁ < 0`
and the discriminant vanishes, the sole endemic equilibrium has force `-b₁ / (2 b₀)`,
a positive double root. The equation `b₁² = 4 b₀ b₂` describes this boundary below
`R₀ = 1`; in the source models it determines the critical value `R₀ᶜ`. Existence of
a critical value for an arbitrary parameter family is not assumed or asserted.
Counts are of distinct equilibria, and a zero root is excluded from the endemic set.

Sources: M. A. Khan, A. Atangana, E. Alzahrani and Fatmawati, "The dynamics of COVID-19
with quarantined and isolation", Advances in Difference Equations (2020) 425, Theorem 2,
https://doi.org/10.1186/s13662-020-02882-9;
M. A. Aba Oud et al., "A fractional order mathematical model for COVID-19 dynamics with
quarantine, isolation, and environmental viral load", Advances in Difference Equations
(2021) 106, Theorem 3, https://doi.org/10.1186/s13662-021-03265-4;
Z.-H. Shen et al., "Mathematical modeling and optimal control of the COVID-19 dynamics",
Results in Physics 31 (2021) 105028, Theorems 3–5,
https://doi.org/10.1016/j.rinp.2021.105028. -/
public theorem endemic_equilibrium_classification
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (F V : Matrix ι ι ℝ) (equilibrium : E → Prop) (force : E → ℝ)
    (dfe : E) (hdfe : equilibrium dfe ∧ force dfe = 0)
    (b₀ b₁ b₂ : ℝ) (hb₀ : 0 < b₀)
    (hb₂_neg : b₂ < 0 ↔ 1 < R0 F V)
    (hb₂_zero : b₂ = 0 ↔ R0 F V = 1)
    (hb₂_pos : 0 < b₂ ↔ R0 F V < 1)
    (hquadratic : ∀ e, equilibrium e → 0 < force e →
      b₀ * (force e) ^ 2 + b₁ * force e + b₂ = 0)
    (hinjective : ∀ e e', equilibrium e → 0 < force e →
      equilibrium e' → 0 < force e' → force e = force e' → e = e')
    (hsurjective : ∀ x : ℝ, 0 < x → b₀ * x ^ 2 + b₁ * x + b₂ = 0 →
      ∃ e, equilibrium e ∧ force e = x) :
    let endemic : Set E := {e | equilibrium e ∧ 0 < force e}
    let r₀ := R0 F V
    let Δ := discrim b₀ b₁ b₂
    (1 < r₀ → endemic.encard = 1) ∧
    (b₁ < 0 ∧ (b₂ = 0 ∨ Δ = 0) → endemic.encard = 1) ∧
    (r₀ < 1 ∧ b₁ < 0 ∧ 0 < Δ → endemic.encard = 2 ∧ dfe ∉ endemic) ∧
    (¬ (1 < r₀ ∨ (b₁ < 0 ∧ (b₂ = 0 ∨ Δ = 0)) ∨
      (r₀ < 1 ∧ b₁ < 0 ∧ 0 < Δ)) → endemic.encard = 0) ∧
    (0 ≤ b₁ ∧ r₀ ≤ 1 → endemic.encard = 0) ∧
    (0 < b₂ ∧ b₁ < 0 ∧ Δ = 0 →
      r₀ < 1 ∧ 0 < -b₁ / (2 * b₀) ∧ endemic.encard = 1 ∧
      (∀ e ∈ endemic, force e = -b₁ / (2 * b₀)) ∧
      (∀ x : ℝ, b₀ * x ^ 2 + b₁ * x + b₂ =
        b₀ * (x - (-b₁ / (2 * b₀))) ^ 2)) ∧
    (Δ = 0 ↔ b₁ ^ 2 = 4 * b₀ * b₂)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hR
    have hb : b₂ < 0 := hb₂_neg.mpr hR
    exact encard_one_of_unique_pos_root hquadratic hinjective hsurjective
      (unique_pos_root_of_neg b₀ b₁ b₂ hb₀ hb)
  · intro hC
    obtain ⟨hb₁, hor⟩ := hC
    rcases hor with hb₂0 | hΔ
    · exact encard_one_of_unique_pos_root hquadratic hinjective hsurjective
        (unique_pos_root_of_zero b₀ b₁ b₂ hb₀ hb₁ hb₂0)
    · obtain ⟨hpos, hq, huniq⟩ :=
        unique_pos_root_of_disc_zero b₀ b₁ b₂ hb₀ hb₁ hΔ
      exact encard_one_of_unique_pos_root hquadratic hinjective hsurjective ⟨_, hpos, hq, huniq⟩
  · intro hC
    obtain ⟨hR, hb₁, hΔ⟩ := hC
    have hb : 0 < b₂ := hb₂_pos.mpr hR
    refine ⟨encard_two_of_two_pos_roots hquadratic hinjective hsurjective
      (two_pos_roots b₀ b₁ b₂ hb₀ hb hb₁ hΔ), ?_⟩
    simp only [Set.mem_ofPred_eq, not_and]
    intro _ hcon
    rw [hdfe.2] at hcon
    exact absurd hcon (lt_irrefl 0)
  · intro hN
    have hN' : ¬ (b₂ < 0 ∨ (b₁ < 0 ∧ (b₂ = 0 ∨ discrim b₀ b₁ b₂ = 0)) ∨
        (0 < b₂ ∧ b₁ < 0 ∧ 0 < discrim b₀ b₁ b₂)) := by
      intro h
      apply hN
      rcases h with h | h | h
      · exact Or.inl (hb₂_neg.mp h)
      · exact Or.inr (Or.inl h)
      · obtain ⟨hb, hb₁, hΔ⟩ := h
        exact Or.inr (Or.inr ⟨hb₂_pos.mp hb, hb₁, hΔ⟩)
    exact encard_zero_of_no_pos_root hquadratic
      (no_pos_root_of_neg_class b₀ b₁ b₂ hb₀ hN')
  · intro hC
    obtain ⟨hb₁, hR⟩ := hC
    have hb2 : 0 ≤ b₂ := by
      rcases lt_or_eq_of_le hR with h | h
      · exact (hb₂_pos.mpr h).le
      · exact le_of_eq (hb₂_zero.mpr h).symm
    exact encard_zero_of_no_pos_root hquadratic
      (no_pos_root_of_nonneg b₀ b₁ b₂ hb₀ hb₁ hb2)
  · intro hC
    obtain ⟨hb₂, hb₁, hΔ⟩ := hC
    obtain ⟨hpos, hq, huniq⟩ :=
      unique_pos_root_of_disc_zero b₀ b₁ b₂ hb₀ hb₁ hΔ
    have h2br : (2 * b₀) * (-b₁ / (2 * b₀)) = -b₁ := by
      have h2b : (2 : ℝ) * b₀ ≠ 0 := ne_of_gt (by positivity)
      field_simp
    refine ⟨hb₂_pos.mp hb₂, hpos,
      encard_one_of_unique_pos_root hquadratic hinjective hsurjective ⟨_, hpos, hq, huniq⟩,
      ?_, ?_⟩
    · intro e he
      obtain ⟨heq, hpos_e⟩ := he
      exact huniq _ hpos_e (hquadratic e heq hpos_e)
    · intro x
      exact factor_of_disc_zero b₀ b₁ b₂ _ h2br hq x
  · exact discrim_eq_zero_iff_sq b₀ b₁ b₂

end Domains.Biology.QuadraticEndemicEquilibrium
