/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.QuadraticCharacterProduct
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.LSeries.DirichletCharacterAbelBounds

/-!
# A conductor-uniform lower bound at one

There is one `c > 0` such that `c * q^(-1/4) ≤ ‖L(1, χ)‖` for every positive conductor `q` and
every primitive nonprincipal quadratic Dirichlet character `χ` of that conductor.

## References

* [T. Estermann, *On Dirichlet's L Functions*
  (pp. 275–279)][estermann1948dirichlet] (not read; unverified).
-/

namespace MathlibExt.NumberTheory.QuadraticLValues

section

open Complex DirichletCharacter Filter Set
open scoped Topology ComplexOrder

variable {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q.lcm r)]
variable {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}

omit [NeZero r] in
private theorem cross_nonprincipal (hc : χ ^ 2 = 1) (hp : ψ.IsPrimitive) (hqr : q < r) :
    χ.mul ψ ≠ 1 := by
  intro he
  let a := changeLevel (Nat.dvd_lcm_left q r) χ
  let b := changeLevel (Nat.dvd_lcm_right q r) ψ
  change a * b = 1 at he
  have ha : a * a = 1 := by
    rw [← sq]; dsimp [a]; rw [← map_pow, hc, map_one]
  have hab : b = a := calc
    b = (a * a) * b := by rw [ha, one_mul]
    _ = a := by rw [mul_assoc, he, mul_one]
  have eqc := congrArg conductor hab
  change (changeLevel _ ψ).conductor = (changeLevel _ χ).conductor at eqc
  change ψ.conductor = r at hp
  rw [conductor_changeLevel, conductor_changeLevel, hp] at eqc
  have hle := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  omega

omit [NeZero q] [NeZero r] [NeZero (q.lcm r)] in
private theorem cross_quadratic (hc : χ ^ 2 = 1) (hd : ψ ^ 2 = 1) : (χ.mul ψ) ^ 2 = 1 := by
  rw [DirichletCharacter.mul, mul_pow, ← map_pow, ← map_pow, hc, hd, map_one, map_one, mul_one]

private theorem log_zeta_negative_point :
    ∃ β : ℝ, 99 / 100 < β ∧ β < 1 ∧ (riemannZeta β).re < 0 := by
  let g := fun x : ℝ => (LFunctionTrivChar₁ 1 (x : ℂ)).re
  have hcont : Continuous g := continuous_re.comp
    ((differentiable_LFunctionTrivChar₁ 1).continuous.comp continuous_ofReal)
  have h1 : 0 < g 1 := by simp [g, LFunctionTrivChar₁]
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < g x :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const hcont).mem_nhds h1)
  have hleft : ∀ᶠ x in 𝓝[<] (1 : ℝ), 99 / 100 < x :=
    (lt_mem_nhds (by norm_num : (99 / 100 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hright : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < 1 := self_mem_nhdsWithin
  obtain ⟨β, hb, hb', hg⟩ := (hleft.and (hright.and hpos)).exists
  change β < 1 at hb'
  refine ⟨β, hb, hb', ?_⟩
  have hβ : (β : ℂ) ≠ 1 := by exact_mod_cast hb'.ne
  have he : g β = (β - 1) * (riemannZeta β).re := by
    simp [g, LFunctionTrivChar₁, Function.update_of_ne hβ, LFunctionTrivChar,
      LFunction_modOne_eq, Complex.mul_re]
  rw [he] at hg
  exact (mul_pos_iff.mp hg).resolve_left (fun h => (by linarith [h.1] : False)) |>.2

private def HasRealZero : Prop := ∃ (q : ℕ) (_hq : NeZero q) (χ : DirichletCharacter ℂ q) (s : ℝ),
  χ ≠ 1 ∧ χ ^ 2 = 1 ∧ 99 / 100 < s ∧ s < 1 ∧ (χ.LFunction (s : ℂ)) = 0

private theorem sign_of_no_zero (hfree : ¬ HasRealZero) (hnχ : χ ≠ 1) (hnψ : ψ ≠ 1)
    (hnξ : χ.mul ψ ≠ 1) (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) {β : ℝ}
    (hb : 99 / 100 < β) (hb' : β < 1) (hz : (riemannZeta β).re < 0) :
    (riemannZeta β * tripleL χ ψ β).re ≤ 0 := by
  have hξ := cross_quadratic hχ hψ
  let g := fun x : ℝ => (tripleL χ ψ x).re
  have hg : Continuous g := continuous_re.comp <|
    ((differentiable_LFunction hnχ).continuous.mul
      ((differentiable_LFunction hnψ).continuous.mul
        (differentiable_LFunction hnξ).continuous)).comp
      continuous_ofReal
  have him (x : ℝ) (hx : 0 < x) : (tripleL χ ψ x).im = 0 := by
    simp [tripleL, Complex.mul_im, LFunction_im_eq_zero_of_quadratic hnχ hχ hx,
      LFunction_im_eq_zero_of_quadratic hnψ hψ hx,
      LFunction_im_eq_zero_of_quadratic hnξ hξ hx]
  have hpos : 0 < g 2 := by
    have H := one_le_re_zeta_mul_tripleL_two χ ψ hχ hψ
    have Hz := riemannZeta_re_pos_of_one_lt (x := 2) (by norm_num)
    have Hi := riemannZeta_im_eq_zero_of_one_lt (x := 2) (by norm_num)
    norm_num only [Complex.ofReal_ofNat] at Hz Hi ⊢
    rw [Complex.mul_re, Hi, zero_mul, sub_zero] at H
    change 0 < (tripleL χ ψ (↑(2 : ℝ) : ℂ)).re
    norm_num only [Complex.ofReal_ofNat]
    exact pos_of_mul_pos_right (by linarith only [H]) Hz.le
  have hn {k : ℕ} [NeZero k] (η : DirichletCharacter ℂ k) (hnη : η ≠ 1) (hsη : η ^ 2 = 1)
      (x : ℝ) (hx : β ≤ x) : η.LFunction x ≠ 0 := by
    by_cases h : x < 1
    · exact fun he => hfree ⟨k, inferInstance, η, x, hnη, hsη, hb.trans_le hx, h, he⟩
    · exact η.LFunction_ne_zero_of_one_le_re (.inl hnη) (by simpa using le_of_not_gt h)
  have hnon : 0 ≤ g β := by
    by_contra! h
    obtain ⟨x, hx, h0⟩ := intermediate_value_Icc (a := β) (b := 2) (by linarith)
      hg.continuousOn (show (0 : ℝ) ∈ Icc (g β) (g 2) from ⟨h.le, hpos.le⟩)
    have he : tripleL χ ψ x = 0 := Complex.ext h0 (him _ (by linarith [hx.1]))
    exact (mul_ne_zero (hn χ hnχ hχ _ hx.1)
      (mul_ne_zero (hn ψ hnψ hψ _ hx.1) (hn _ hnξ hξ _ hx.1))) he
  rw [Complex.mul_re, him β (by linarith), mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg hz.le hnon

private theorem comparison_point {k : ℕ} [NeZero k] (η : DirichletCharacter ℂ k)
    (hne : η ≠ 1) (hη : η ^ 2 = 1) :
    ∃ (Q : ℕ) (_hQ : NeZero Q) (φ : DirichletCharacter ℂ Q) (β : ℝ),
      φ ≠ 1 ∧ φ ^ 2 = 1 ∧ 99 / 100 < β ∧ β < 1 ∧
      ∀ (r : ℕ) [NeZero r] [NeZero (Q.lcm r)] (ψ : DirichletCharacter ℂ r),
        Q < r → ψ.IsPrimitive → ψ ≠ 1 → ψ ^ 2 = 1 →
        (riemannZeta β * tripleL φ ψ β).re ≤ 0 := by
  classical
  by_cases he : HasRealZero
  · obtain ⟨Q, hQ, φ, β, hnφ, hφ, hβ, hβ', hz⟩ := he
    refine ⟨Q, hQ, φ, β, hnφ, hφ, hβ, hβ', ?_⟩
    intro r _ _ ψ _ _ _ _
    simp [tripleL, hz]
  · obtain ⟨β, hβ, hβ', hz⟩ := log_zeta_negative_point
    refine ⟨k, inferInstance, η, β, hne, hη, hβ, hβ', ?_⟩
    intro r _ _ ψ hk hp hnψ hψ
    exact sign_of_no_zero he hne hnψ (cross_nonprincipal hη hp hk) hη hψ hβ hβ' hz

end

section

open DirichletCharacter

private theorem upper_pow {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) :
    ‖χ.LFunction 1‖ ^ 32 ≤ (32 : ℝ) ^ 32 * q := by
  have H := norm_LFunction_one_le_rpow_div (δ := 1 / 32) hn (by norm_num) (by norm_num)
  have hroot : (((q : ℝ) ^ (1 / 32 : ℝ)) ^ (32 : ℕ)) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  calc
    _ ≤ ((q : ℝ) ^ (1 / 32 : ℝ) / (1 / 32)) ^ 32 := pow_le_pow_left₀ (norm_nonneg _) H 32
    _ = _ := by rw [div_pow, hroot]; ring

private theorem large_power_bound : ∃ Q : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), Q < r → ψ.IsPrimitive → ψ ≠ 1 →
      ψ ^ 2 = 1 → c ≤ (r : ℝ) ^ 8 * ‖ψ.LFunction 1‖ ^ 32 := by
  classical
  by_cases hex : ∃ k : ℕ, ∃ η : DirichletCharacter ℂ k, k ≠ 0 ∧ η ≠ 1 ∧ η ^ 2 = 1
  · obtain ⟨k, η, hk, hnη, hη⟩ := hex
    let hk' : NeZero k := ⟨hk⟩
    obtain ⟨Q, hQ, φ, β, hnφ, hφ, hβ, hβ', hsign⟩ := comparison_point η hnη hη
    obtain ⟨C, hC, hcompare⟩ := exists_four_factor_residue_bound
    let A := ((1 - β) / (2 * (2 - β))) ^ 32 * (1 - (2 - β) / (3 / 2))
    have ha : 0 < A := mul_pos (pow_pos (div_pos (by linarith) (by linarith)) _) (by linarith)
    let B := 2 * C * (Q : ℝ) ^ 3 * ‖φ.LFunction 1‖ ^ 32 * 32 ^ 32
    have hc : 0 < C := by linarith
    have hl := norm_pos_iff.mpr (LFunction_apply_one_ne_zero hnφ)
    have hQ' : 0 < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
    have hB : 0 < B := by dsimp [B]; positivity
    refine ⟨Q, A / B, div_pos ha hB, ?_⟩
    intro r _ ψ hrQ hp hnψ hψ
    let hqr : NeZero (Q.lcm r) := ⟨Nat.lcm_ne_zero (NeZero.ne Q) (NeZero.ne r)⟩
    have hnξ := cross_nonprincipal hφ hp hrQ
    have H := hcompare Q r φ ψ hnφ hnψ hnξ hφ hψ β hβ.le hβ' (hsign r ψ hrQ hp hnψ hψ)
    have hql : (Q.lcm r : ℝ) ≤ Q * r := by
      exact_mod_cast Nat.lcm_le_mul (NeZero.pos Q) (NeZero.pos r)
    have hcross : ‖(φ.mul ψ).LFunction 1‖ ^ 32 ≤ (32 : ℝ) ^ 32 * (Q * r) :=
      (upper_pow hnξ).trans (mul_le_mul_of_nonneg_left hql (by positivity))
    have hR : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r from NeZero.one_le)
    apply (div_le_iff₀ hB).2
    calc
      A ≤ _ := H
      _ = (2 * (C * ((Q : ℝ) * r) ^ 2) * ‖φ.LFunction 1‖ ^ 32 * ‖ψ.LFunction 1‖ ^ 32) *
          ‖(φ.mul ψ).LFunction 1‖ ^ 32 := by
        rw [tripleL, norm_mul, norm_mul, mul_pow, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (r : ℝ) ^ 3 * ‖ψ.LFunction 1‖ ^ 32 * B := by dsimp [B]; ring
      _ ≤ _ := by gcongr; norm_num
  · exact ⟨0, 1, one_pos, fun r _ ψ _ _ hn h => False.elim (hex ⟨r, ψ, NeZero.ne r, hn, h⟩)⟩

private theorem siegel_quarter_eventual : ∃ Q : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), Q < r → ψ.IsPrimitive → ψ ≠ 1 →
      ψ ^ 2 = 1 → c * (r : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ‖ψ.LFunction 1‖ := by
  obtain ⟨Q, A, hA, hb⟩ := large_power_bound
  refine ⟨Q, A ^ (1 / 32 : ℝ), Real.rpow_pos_of_pos hA _, ?_⟩
  intro r _ ψ hr hp hn hχ
  have hl := Real.rpow_le_rpow hA.le (hb r ψ hr hp hn hχ) (by norm_num : 0 ≤ (1 / 32 : ℝ))
  have h₀ : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hpow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
      (x ^ n) ^ (1 / 32 : ℝ) = x ^ ((n : ℝ) / 32) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; ring
  rw [Real.mul_rpow (by positivity) (by positivity), hpow _ h₀.le, hpow _ (norm_nonneg _)] at hl
  norm_num only [Nat.cast_ofNat, show (8 / 32 : ℝ) = 1 / 4 by norm_num,
    div_self (by norm_num : (32 : ℝ) ≠ 0), Real.rpow_one] at hl
  rw [Real.rpow_neg h₀.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos h₀ _)]
  simpa only [mul_comm] using hl

end

section

open DirichletCharacter

private theorem bounded_levels (N : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q ≤ N → χ ≠ 1 → c ≤ ‖χ.LFunction 1‖ := by
  classical
  induction N with
  | zero =>
    exact ⟨1, one_pos, fun q _ χ h _ => False.elim ((NeZero.ne q) (Nat.eq_zero_of_le_zero h))⟩
  | succ n ih =>
    obtain ⟨c, hc, H⟩ := ih
    let f := fun χ : DirichletCharacter ℂ (n + 1) => if χ = 1 then (1 : ℝ) else ‖χ.LFunction 1‖
    have hpos (χ) : 0 < f χ := by
      dsimp [f]
      split_ifs with h
      · exact one_pos
      · exact norm_pos_iff.mpr (LFunction_apply_one_ne_zero h)
    obtain ⟨η, _, hη⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    refine ⟨min c (f η), lt_min hc (hpos _), ?_⟩
    intro q _ χ hq hne
    rcases Nat.lt_or_eq_of_le hq with h | rfl
    · exact (min_le_left ..).trans (H _ _ (by omega) hne)
    · exact (min_le_right ..).trans (by simpa [f, hne] using hη χ (Finset.mem_univ _))

/-- There is a positive constant `c` such that every primitive nonprincipal quadratic
Dirichlet character of positive conductor `q` satisfies `c * q ^ (-(1/4)) ≤ ‖L(1, χ)‖`.
The constant is independent of both the conductor and the character. -/
public theorem exists_uniform_quarter_lower_bound : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      χ ^ 2 = 1 → c * (q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨Q, a, ha, hbig⟩ := siegel_quarter_eventual
  obtain ⟨b, hb, hsmall⟩ := bounded_levels Q
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro q _ χ hp hn hχ
  rcases lt_or_ge Q q with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (hbig q χ h hp hn hχ)
  · have hq : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.one_le)
    calc
      _ ≤ b * 1 := mul_le_mul (min_le_right ..)
        (Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num)) (by positivity) hb.le
      _ ≤ _ := by simpa using hsmall q χ h hn

end

end MathlibExt.NumberTheory.QuadraticLValues
