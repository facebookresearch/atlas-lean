/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma vanished {n} (h : BoolCube n → ℝ) (J : Finset (Fin n))
    (depends : ∀ x y, (∀ i ∈ J, x i = y i) → h x = h y) (S : Finset (Fin n)) (no : ¬ S ⊆ J) :
    boolFourierCoeff n h S = 0 := by
  obtain ⟨i,hS,hi⟩ := not_subset.mp no
  have e : (fun x => h (flipCoord x i)) = h := funext fun x => depends _ _ fun j hj =>
    flipCoord_apply_of_ne _ (fun eq => hi (eq ▸ hj))
  have t := boolFourierCoeff_comp_flipCoord h i S
  rw [e] at t; simp only [hS,ite_true] at t; linarith

/-- **Covariance tests for Fourier regularity.** Let $\varepsilon\ge0$ and suppose the
nonconstant Fourier coefficients of $f$ through degree $k$ have magnitude at most
$\varepsilon$. Its absolute covariance with a
real test of degree at most $k$ is at most $\varepsilon$ times the test's Fourier one-norm;
for a sign-valued test depending on at most $k$ bits the bound is $\sqrt{2^k}\varepsilon$.
If regularity fails, some sign-valued test on at most $k$ bits has covariance greater than
$\varepsilon$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 6.13, pp. 146–147, gives one-sided covariance bounds for
low-degree tests and sign-valued juntas, and a junta witness when regularity fails. The
absolute-value form of the upper bounds is proved here. -/
theorem regularity_junta_covariance {n : ℕ} (f : BoolCube n → ℝ) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    let reg := ∀ S : Finset (Fin n), S ≠ ∅ → S.card ≤ k → |boolFourierCoeff n f S| ≤ ε
    let cov := fun (h : BoolCube n → ℝ) => (𝔼 x, f x * h x) - (𝔼 x, f x) * 𝔼 x, h x
    let junta := fun (h : BoolCube n → ℝ) => (∀ x, h x = 1 ∨ h x = -1) ∧
      ∃ J : Finset (Fin n), J.card ≤ k ∧ ∀ x y, (∀ i ∈ J, x i = y i) → h x = h y
    (reg → ∀ h, MultilinearDegreeLE n h k → |cov h| ≤ ε * ∑ S, |boolFourierCoeff n h S|) ∧
      (reg → ∀ h, junta h → |cov h| ≤ Real.sqrt (2^k) * ε) ∧
      (¬ reg → ∃ h, junta h ∧ ε < cov h) := by
  classical
  intro reg cov junta
  let a := boolFourierCoeff n f
  have bound (r : reg) h (deg : MultilinearDegreeLE n h k) :
      |cov h| ≤ ε * ∑ S, |boolFourierCoeff n h S| := by
    let b := boolFourierCoeff n h
    have e : cov h = ∑ S ∈ univ.erase ∅, a S * b S := by
      dsimp [cov]; rw [expect_mul_eq_sum_boolFourierCoeff_mul,expect_eq_boolFourierCoeff_empty,
        expect_eq_boolFourierCoeff_empty, ← sum_erase_add _ _ (mem_univ ∅)]; ring
    rw [e,mul_sum]; apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum_of_subset_of_nonneg (erase_subset ∅ univ)
      (fun _ _ _ => by positivity)).trans'
    apply sum_le_sum; intro S hs; rw [abs_mul]
    by_cases low : S.card ≤ k
    · exact mul_le_mul_of_nonneg_right (r S (mem_erase.mp hs).1 low) (abs_nonneg _)
    · simp [b,deg S (lt_of_not_ge low)]
  refine ⟨bound, ?_, ?_⟩
  · intro r h hj
    obtain ⟨sign,J,le,dep⟩ := hj
    have zero := vanished h J dep
    have deg : MultilinearDegreeLE n h k := fun S hs => zero S (fun sub =>
      hs.not_ge ((card_le_card sub).trans le))
    let b := boolFourierCoeff n h
    have norm : ∑ S, b S ^ 2 = 1 := by
      rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
      simpa using expect_congr (s := univ) rfl (fun x _ => show h x ^ 2 = 1 by
        rcases sign x with eq|eq <;> simp [eq])
    have cut : (∑ S ∈ J.powerset, |b S|) = ∑ S, |b S| :=
      sum_subset (subset_univ _) (fun S _ notin => by simp [b,zero S (by simpa using notin)])
    have cs := sum_mul_sq_le_sq_mul_sq J.powerset (fun _ => (1 : ℝ)) (fun S => |b S|)
    simp only [one_mul,one_pow,sum_const,card_powerset,nsmul_eq_mul,mul_one,sq_abs,cut] at cs
    have energy : (∑ S ∈ J.powerset, b S ^ 2) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans_eq norm
    have card : (2:ℝ)^J.card ≤ 2^k := pow_le_pow_right₀ (by norm_num) le
    have root : (∑ S, |b S|) ≤ Real.sqrt (2^k) := by
      apply Real.le_sqrt_of_sq_le
      push_cast at cs
      have nn : 0 ≤ (2 : ℝ)^J.card := by positivity
      nlinarith only [cs,card,mul_le_mul_of_nonneg_left energy nn]
    simpa [mul_comm] using (bound r h deg).trans (mul_le_mul_of_nonneg_left root hε)
  · intro notreg; change ¬ ∀ S, S ≠ ∅ → S.card ≤ k → |a S| ≤ ε at notreg
    push Not at notreg; obtain ⟨S,ne,le,big⟩ := notreg
    let c : ℝ := if a S < 0 then -1 else 1
    let h (x) := c * cubeChi n S x
    have sgn : c = 1 ∨ c = -1 := by dsimp [c]; split <;> simp
    have eh : (𝔼 x, cubeChi n S x) = 0 := by
      simp [expect_eq_boolFourierCoeff_empty,boolFourierCoeff_cubeChi,ne.ne_empty]
    refine ⟨h, ⟨fun x => ?_,S,le,fun x y agree => ?_⟩, ?_⟩
    · rcases sgn with u|u <;> rcases cubeChi_eq_one_or_neg_one S x with v|v <;> simp [h,u,v]
    · change c * _ = c * _; congr 1; exact prod_congr rfl fun i hi => congrArg cubeVal (agree i hi)
    · have corr : cov h = c * a S := by
        simp [cov,h,mul_left_comm (f _) c, ← mul_expect,eh,a,boolFourierCoeff_eq_expect]
      rw [corr]; by_cases neg : a S < 0
      · simpa [c,neg,abs_of_neg neg] using big
      · simpa [c,neg,abs_of_nonneg (le_of_not_gt neg)] using big

end BooleanCube
