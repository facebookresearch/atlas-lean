/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.EtaProductComparison
import MathlibExt.NumberTheory.ModularForms.Gamma0Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The level-60 theta product

We use the eta-square transformation and packed coefficient method of
`MathlibExt.NumberTheory.ModularForms.JacobiTheta.EtaProductComparison`.
There is a sign issue: the five weight-two eta products have odd exponents.
For each such product `f`, we find a nonvanishing weight-four form `h` and a
weight-six form `g`, both built from even eta powers, and compare `(f h)²`
with `g²` by Sturm's theorem. We check the sign in the same comparison.
Clearing the denominators of the theta product then gives a single weight-twelve
comparison. All six comparisons are on `Γ₀(60)`.
-/

open scoped MatrixGroups ModularForm UpperHalfPlane Manifold
open ModularForm UpperHalfPlane

namespace MetaMathlibExt

open EtaProducts
open phi_sq_mul_phi_sq_ten_eisenstein (phi_eq_products raw_ne_zero)

local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
local notation "φ" x:max => ramanujanThetaRaw x x
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))
local notation "𝕢" => Function.Periodic.qParam 1

namespace LevelSixty

local notation "Γ" => CongruenceSubgroup.Gamma0 60

private def Form (k : ℤ) (f : ℍ → ℂ) : Prop := ∃ F : ModularForm Γ k, ⇑F = f

variable {k l : ℤ} {f g h : ℍ → ℂ}

private lemma Form.add (hf : Form k f) (hg : Form k g) : Form k (f + g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  exact ⟨F + G, rfl⟩

private lemma Form.sub (hf : Form k f) (hg : Form k g) : Form k (f - g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  exact ⟨F - G, rfl⟩

private lemma Form.mul (hf : Form k f) (hg : Form l g) : Form (k + l) (f * g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  exact ⟨F.mul G, rfl⟩

private lemma Form.scale (c : ℤ) (hf : Form k f) : Form k ((c : ℂ) • f) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨(c : ℂ) • F, rfl⟩

-- Division proves holomorphy and the transformation law, but does not by itself
-- give boundedness at the cusps. For that use the square of f.
private lemma form_of_factor (hs : Form 4 (f * f)) (hh : Form 4 h) (hn : ∀ z, h z ≠ 0)
    (hp : Form 6 (f * h)) : Form 2 f := by
  obtain ⟨H, rfl⟩ := hh
  obtain ⟨P, hP⟩ := hp
  obtain ⟨S, hS⟩ := hs
  have he : f = ⇑P / ⇑H := by
    ext z
    rw [hP, Pi.div_apply, Pi.mul_apply, mul_div_cancel_right₀ _ (hn z)]
  refine ⟨{ toFun := f, slash_action_eq' := ?_, holo' := ?_, bdd_at_cusps' := ?_ }, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    change f ∣[(6 : ℤ) - 4] γ = f
    rw [he, div_slash_SL2]
    have hγ' : (Matrix.SpecialLinearGroup.mapGL ℝ γ) ∈
        (Γ : Subgroup (GL (Fin 2) ℝ)) := ⟨γ, hγ, rfl⟩
    exact congrArg₂ (· / ·) (P.slash_action_eq' _ hγ') (H.slash_action_eq' _ hγ')
  · change MDiff f
    rw [he]
    exact P.holo'.div H.holo' hn
  · intro c hc
    have hc' : IsCusp c 𝒮ℒ := hc.mono (by rintro _ ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩)
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
    intro γ hγ
    have hb := (OnePoint.isBoundedAt_iff_forall_SL2Z hc').mp (S.bdd_at_cusps' hc) γ hγ
    change IsBoundedAtImInfty (⇑S ∣[(2 : ℤ) + 2] γ) at hb
    rw [hS, mul_slash_SL2] at hb
    obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp hb
    refine isBoundedAtImInfty_iff.mpr ⟨M + 1, A, fun z hz => ?_⟩
    have hm := hM z hz
    rw [Pi.mul_apply, norm_mul] at hm
    change ‖(f ∣[(2 : ℤ)] γ) z‖ ≤ M + 1
    nlinarith [sq_nonneg (‖(f ∣[(2 : ℤ)] γ) z‖ - 1 / 2)]

private lemma sturm_cutoff : (12 * ((Γ).index : ℤ)).toNat < 12 * 193 := by
  rw [ModularCurve.Gamma0_index, show 60 = 2 ^ 2 * (3 * 5) by decide,
    ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime (by decide),
    ArithmeticFunction.dedekindPsi_prime_pow (by decide) (by decide)]
  rw [ArithmeticFunction.dedekindPsi_prime (by decide),
    ArithmeticFunction.dedekindPsi_prime (by decide)]
  norm_num

private lemma form_of_witness {v b u a : ℤ} (hs : Form 4 (f * f)) (hh : Form 4 h)
    (hn : ∀ z, h z ≠ 0) (hg : Form 6 g) (hp : HasPack (f * h) v b) (hq : HasPack g u a)
    (hb : b + a < 2 ^ 768)
    (hv : (v - u) % (2 ^ 768) ^ 193 = 0 ∧ (v + u) % (2 ^ 768) ^ 193 ≠ 0) : Form 2 f := by
  have hm : Form 12 ((f * h) * (f * h) - g * g) := by
    rw [show (f * h) * (f * h) = (f * f) * (h * h) by ring]
    exact (hs.mul (hh.mul hh)).sub (hg.mul hg)
  apply form_of_factor hs hh hn
  rwa [hp.eq_of_square hq hm sturm_cutoff hb hv]

private def levels : Scales 12 60 where
  level i := ![1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60] i
  level_pos i := by fin_cases i <;> decide
  level_dvd i := by fin_cases i <;> decide
  four_dvd := by decide

private abbrev Powers := Fin 12 → ℕ

local notation "E" => etaPowers levels
local notation "D" r:max => (fun i => 2 * (r : Powers) i)

-- Exponents in the order of `levels`. The first three products are successive
-- doublings of η(z)η(3z)η(5z)η(15z), and the last two start at η(3z)η(5z)η(6z)η(10z).
private def a₁ : Powers := ![1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0]
private def a₂ : Powers := ![0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0]
private def a₃ : Powers := ![0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]
private def a₄ : Powers := ![0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0]
private def a₅ : Powers := ![0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0]

private def b₁ : Powers := ![1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0]
private def b₂ : Powers := ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1]
private def x₁ : Powers := ![2, 0, 0, 0, 0, 1, 1, 0, 2, 0, 0, 0]
private def x₂ : Powers := ![0, 1, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0]
private def x₃ : Powers := ![1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1]
private def x₄ : Powers := ![0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0]
private def x₅ : Powers := ![0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0]
private def x₆ : Powers := ![0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 2]
private def x₇ : Powers := ![1, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0]
private def x₈ : Powers := ![0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0]
private def x₉ : Powers := ![0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0]

private lemma evenForm (r : Powers) (w : ℤ)
    (hv : ((∑ i, r i : ℕ) : ℤ) = w ∧ (12 ∣ ∑ i, levels.level i * r i) ∧
      (12 ∣ ∑ i, 60 / levels.level i * r i) ∧ 2 ∣ ∑ i, r i) : Form w (E (D r)) :=
  etaPowers_modular levels r w hv.1 hv.2.1 hv.2.2.1 hv.2.2.2

-- The weight-six witnesses are sparse linear combinations of products of eta squares.
-- For a₁,a₂,a₃ the auxiliary form is a multiple of the square of E a₂.
set_option maxRecDepth 8000 in
private lemma form₁ : Form 2 (E a₁) := by
  refine form_of_witness (by rw [etaPowers_mul_self]; exact evenForm a₁ 4 (by decide))
    ((evenForm a₂ 4 (by decide)).scale 4) (fun z => ?_)
    ((evenForm x₂ 6 (by decide)).sub (evenForm x₁ 6 (by decide)))
    ((hasPack_eta levels a₁ (by decide)).mul ((hasPack_eta levels (D a₂) (by decide)).scale 4))
    ((hasPack_eta levels (D x₂) (by decide)).sub (hasPack_eta levels (D x₁) (by decide))) ?_ ?_
  · exact mul_ne_zero (by norm_num : ((4 : ℤ) : ℂ) ≠ 0) (etaPowers_ne_zero levels _ z)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
private lemma form₂ : Form 2 (E a₂) := by
  refine form_of_witness (by rw [etaPowers_mul_self]; exact evenForm a₂ 4 (by decide))
    (evenForm a₂ 4 (by decide)) (etaPowers_ne_zero levels _)
    ((evenForm x₄ 6 (by decide)).sub (evenForm x₃ 6 (by decide)))
    ((hasPack_eta levels a₂ (by decide)).mul (hasPack_eta levels (D a₂) (by decide)))
    ((hasPack_eta levels (D x₄) (by decide)).sub (hasPack_eta levels (D x₃) (by decide))) ?_ ?_
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
private lemma form₃ : Form 2 (E a₃) := by
  refine form_of_witness (by rw [etaPowers_mul_self]; exact evenForm a₃ 4 (by decide))
    (evenForm a₂ 4 (by decide)) (etaPowers_ne_zero levels _)
    ((evenForm x₅ 6 (by decide)).sub (evenForm x₆ 6 (by decide)))
    ((hasPack_eta levels a₃ (by decide)).mul (hasPack_eta levels (D a₂) (by decide)))
    ((hasPack_eta levels (D x₅) (by decide)).sub (hasPack_eta levels (D x₆) (by decide))) ?_ ?_
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
private lemma form₄ : Form 2 (E a₄) := by
  refine form_of_witness (by rw [etaPowers_mul_self]; exact evenForm a₄ 4 (by decide))
    ((evenForm b₁ 4 (by decide)).scale 2) (fun z => ?_)
    (((evenForm x₇ 6 (by decide)).sub (evenForm x₁ 6 (by decide))).sub (evenForm x₈ 6 (by decide)))
    ((hasPack_eta levels a₄ (by decide)).mul ((hasPack_eta levels (D b₁) (by decide)).scale 2))
    (((hasPack_eta levels (D x₇) (by decide)).sub (hasPack_eta levels (D x₁) (by decide))).sub
      (hasPack_eta levels (D x₈) (by decide))) ?_ ?_
  · exact mul_ne_zero (by norm_num : ((2 : ℤ) : ℂ) ≠ 0) (etaPowers_ne_zero levels _ z)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
private lemma form₅ : Form 2 (E a₅) := by
  refine form_of_witness (by rw [etaPowers_mul_self]; exact evenForm a₅ 4 (by decide))
    ((evenForm b₂ 4 (by decide)).scale 2) (fun z => ?_)
    (((evenForm x₅ 6 (by decide)).sub (evenForm x₉ 6 (by decide))).sub (evenForm x₆ 6 (by decide)))
    ((hasPack_eta levels a₅ (by decide)).mul ((hasPack_eta levels (D b₂) (by decide)).scale 2))
    (((hasPack_eta levels (D x₅) (by decide)).sub (hasPack_eta levels (D x₉) (by decide))).sub
      (hasPack_eta levels (D x₆) (by decide))) ?_ ?_
  · exact mul_ne_zero (by norm_num : ((2 : ℤ) : ℂ) ≠ 0) (etaPowers_ne_zero levels _ z)
  · decide +kernel
  · decide +kernel

-- The clearing factor has weight ten and leading power q^16. The cleared theta
-- product has just two factors: η(2z)^12 η(30z)^12.
private def den : Powers := ![2, 1, 0, 2, 0, 0, 0, 0, 2, 0, 1, 2]
private def num : Powers := ![0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0]
private def weights : Fin 12 → ℤ := ![1, -2, -3, 4, 5, 6, -10, -12, -15, 20, 30, -60]

private lemma balanced : ∑ i, (weights i : ℂ) / (levels.level i : ℂ) = 0 := by
  norm_num [Fin.sum_univ_succ, weights, levels]

private noncomputable def eisenstein := eisensteinForm levels weights balanced

set_option maxRecDepth 8000 in
private lemma cleared (z : ℍ) :
    36 * E (D num) z + E (D den) z * (eisenstein z -
      24 * (E a₁ z - 2 * E a₂ z + 4 * E a₃ z + 4 * E a₄ z + 8 * E a₅ z)) = 0 := by
  have hM := (form₁.sub (form₂.scale 2) |>.add (form₃.scale 4) |>.add (form₄.scale 4)
    |>.add (form₅.scale 8)).scale 24
  have hE : Form 2 ⇑eisenstein := ⟨eisenstein, rfl⟩
  have hF : Form 12 _ := ((evenForm num 12 (by decide)).scale 36).add
    ((evenForm den 10 (by decide)).mul (hE.sub hM))
  have hP := ((hasPack_eta levels a₁ (by decide)).sub ((hasPack_eta levels a₂ (by decide)).scale 2)
    |>.add ((hasPack_eta levels a₃ (by decide)).scale 4)
    |>.add ((hasPack_eta levels a₄ (by decide)).scale 4)
    |>.add ((hasPack_eta levels a₅ (by decide)).scale 8)).scale 24
  have hQ := hasPack_eisenstein levels weights balanced (by decide)
    (by intro i; fin_cases i <;> decide)
  have hc := ((hasPack_eta levels (D num) (by decide)).scale 36).add
    ((hasPack_eta levels (D den) (by decide)).mul (hQ.sub hP))
  have hz := hc.zero hF sturm_cutoff (by decide +kernel) (by decide +kernel)
  simpa only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_ofNat, Pi.zero_apply, eisenstein] using congrFun hz z

private lemma eisenstein_value (z : ℍ) {q : ℂ} (hz : 𝕢 (z : ℂ) = q) :
    eisenstein z = 𝐏 q - 2 * 𝐏 (q ^ 2) - 3 * 𝐏 (q ^ 3) + 4 * 𝐏 (q ^ 4) + 5 * 𝐏 (q ^ 5)
      + 6 * 𝐏 (q ^ 6) - 10 * 𝐏 (q ^ 10) - 12 * 𝐏 (q ^ 12) - 15 * 𝐏 (q ^ 15)
      + 20 * 𝐏 (q ^ 20) + 30 * 𝐏 (q ^ 30) - 60 * 𝐏 (q ^ 60) := by
  rw [eisenstein, eisensteinForm_apply, hz]
  norm_num only [Fin.sum_univ_succ, weights, levels, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Int.cast_one, Int.cast_neg, Int.cast_ofNat, Finset.univ_eq_empty, Finset.sum_empty, pow_one]
  ring

private lemma theta_value (z : ℍ) {q : ℂ} (hz : 𝕢 (z : ℂ) = q) (hq : ‖q‖ < 1) :
    E (D num) z = E (D den) z * ((φ q) ^ 2 * (φ (q ^ 15)) ^ 2) := by
  have h15 : ‖q ^ 15‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hφ := phi_eq_products _ h15
  norm_num only [← pow_mul, Nat.reduceMul] at hφ
  rw [etaPowers_at levels (D num) (by decide) z hz hq,
    etaPowers_at levels (D den) (by decide) z hz hq, phi_eq_products q hq, hφ]
  norm_num [Fin.prod_univ_succ, Fin.sum_univ_succ, num, den, levels]
  have h4 : 𝔣 (q ^ 4) ≠ 0 := raw_ne_zero _ (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide))
  have h60 : 𝔣 (q ^ 60) ≠ 0 := raw_ne_zero _ (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide))
  field_simp [raw_ne_zero q hq, raw_ne_zero _ h15, h4, h60]

private lemma cusp_value (z : ℍ) {q : ℂ} (hz : 𝕢 (z : ℂ) = q) (hq : ‖q‖ < 1) :
    E a₁ z - 2 * E a₂ z + 4 * E a₃ z + 4 * E a₄ z + 8 * E a₅ z =
      q * 𝔣 q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 15)
        - 2 * q ^ 2 * 𝔣 (q ^ 2) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 30)
        + 4 * q ^ 4 * 𝔣 (q ^ 4) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) * 𝔣 (q ^ 60)
        + 4 * q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10)
        + 8 * q ^ 2 * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) := by
  rw [etaPowers_at levels a₁ (by decide) z hz hq, etaPowers_at levels a₂ (by decide) z hz hq,
    etaPowers_at levels a₃ (by decide) z hz hq, etaPowers_at levels a₄ (by decide) z hz hq,
    etaPowers_at levels a₅ (by decide) z hz hq]
  norm_num [Fin.prod_univ_succ, Fin.sum_univ_succ, levels, a₁, a₂, a₃, a₄, a₅, mul_assoc]

end LevelSixty

open LevelSixty in
/-- **Eisenstein-series formula for $\varphi(q)^2\varphi(q^{15})^2$.** Let $q$ be
a complex number with $|q| < 1$. Write $\varphi(x) = \sum_{n \in \mathbb{Z}} x^{n^2}$ for
Ramanujan's theta function, $f_k = \prod_{m \ge 1} (1 - q^{km})$, and $P_k = P(q^k)$, where
$P(x) = 1 - 24 \sum_{m \ge 1} m x^m / (1 - x^m)$ is the weight-two Eisenstein series. Then
$$
\varphi(q)^2\varphi(q^{15})^2 = -\tfrac{1}{36}(P_1 - 2P_2 - 3P_3 + 4P_4 + 5P_5 + 6P_6 - 10P_{10} -
12P_{12} - 15P_{15} + 20P_{20} + 30P_{30} - 60P_{60}) + \tfrac{2}{3}(q f_1 f_3 f_5 f_{15} -
2q^2 f_2 f_6 f_{10} f_{30} + 4q^4 f_4 f_{12} f_{20} f_{60} + 4q f_3 f_5 f_6 f_{10} +
8q^2 f_6 f_{10} f_{12} f_{20}).
$$

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*, INTEGERS 25
(2025), Article A24, Lemma 4.2. -/
public theorem phi_sq_mul_phi_sq_fifteen_eisenstein (q : ℂ) (hq : ‖q‖ < 1) :
    (φ q) ^ 2 * (φ (q ^ 15)) ^ 2 =
      -(1 / 36) * (𝐏 q - 2 * 𝐏 (q ^ 2) - 3 * 𝐏 (q ^ 3) + 4 * 𝐏 (q ^ 4) + 5 * 𝐏 (q ^ 5)
          + 6 * 𝐏 (q ^ 6) - 10 * 𝐏 (q ^ 10) - 12 * 𝐏 (q ^ 12) - 15 * 𝐏 (q ^ 15)
          + 20 * 𝐏 (q ^ 20) + 30 * 𝐏 (q ^ 30) - 60 * 𝐏 (q ^ 60))
        + 2 / 3 * (q * 𝔣 q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 15)
          - 2 * q ^ 2 * 𝔣 (q ^ 2) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 30)
          + 4 * q ^ 4 * 𝔣 (q ^ 4) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) * 𝔣 (q ^ 60)
          + 4 * q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10)
          + 8 * q ^ 2 * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20)) := by
  by_cases h : q = 0
  · subst q
    have h₀ : φ (0 : ℂ) = 1 := by simp [phi_eq_products 0 hq, QPochhammer.qPochhammerInfRaw]
    norm_num [h₀, zero_pow (Nat.succ_ne_zero _)]
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq h⟩
  have hz : 𝕢 (z : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero h
  have hc := cleared z
  rw [theta_value z hz hq, eisenstein_value z hz, cusp_value z hz hq] at hc
  apply mul_left_cancel₀ (etaPowers_ne_zero levels (fun i => 2 * den i) z)
  linear_combination hc / 36

end MetaMathlibExt
