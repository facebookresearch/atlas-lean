/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Rescaling the coefficients of a quartic

A dilation of the argument acts with four distinct weights on polynomials of
degree at most four with zero constant term. Normalize the sum of the absolute
coefficients by the intermediate value theorem. For nonzero vectors tending to zero
the scales diverge, and a subsequence of the normalized coefficients converges
to a nonzero vector.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- The coefficients of the powers four through one after dilating the
argument by `t`, in descending order. -/
def dilate (p : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![p 0 * t ^ 4, p 1 * t ^ 3, p 2 * t ^ 2, p 3 * t]

private def mass (p : Fin 4 → ℝ) := |p 0| + |p 1| + |p 2| + |p 3|

private theorem component_le (p : Fin 4 → ℝ) (i : Fin 4) : |p i| ≤ mass p := by
  fin_cases i <;> unfold mass <;> dsimp <;>
    linarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2), abs_nonneg (p 3)]

private theorem mass_pos {p : Fin 4 → ℝ} (hp : p ≠ 0) : 0 < mass p := by
  by_contra! he
  exact hp (funext fun i => abs_nonpos_iff.mp ((component_le p i).trans he))

private theorem mass_dilate (p : Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    mass (dilate p t) = |p 0| * t ^ 4 + |p 1| * t ^ 3 + |p 2| * t ^ 2 + |p 3| * t := by
  simp [mass, dilate, abs_mul, abs_pow, abs_of_nonneg ht]

private theorem normalize {p : Fin 4 → ℝ} (hp : p ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ mass (dilate p t) = 1 := by
  have hm := mass_pos hp
  let B := 1 + 1 / mass p
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hc : Continuous fun t => mass (dilate p t) := by
    dsimp [mass, dilate]
    fun_prop
  have he : 1 ≤ mass (dilate p B) := by
    rw [mass_dilate p (zero_le_one.trans hB)]
    calc
      _ ≤ mass p * B := by
        rw [show B = 1 + 1 / mass p from rfl, mul_add, mul_one, mul_one_div, div_self hm.ne']
        linarith
      _ ≤ _ := by
        unfold mass
        simp only [add_mul]
        gcongr <;> exact le_self_pow₀ hB (by decide)
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (zero_le_one.trans hB) hc.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (mass (dilate p 0)) (mass (dilate p B)) from
      ⟨by simp [mass, dilate], he⟩)
  exact ⟨t, lt_of_le_of_ne ht.1 (by rintro rfl; simp [mass, dilate] at ht'), ht'⟩

private theorem scale_tendsto {p : ℕ → Fin 4 → ℝ} {t : ℕ → ℝ}
    (hp : Filter.Tendsto p Filter.atTop (nhds 0))
    (ht : ∀ n, 0 < t n) (he : ∀ n, mass (dilate (p n) (t n)) = 1) :
    Filter.Tendsto t Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun b => ?_
  rcases le_total b 0 with hb | hb
  · exact Filter.Eventually.of_forall fun n => hb.trans (ht n).le
  have hc : Continuous fun q => mass (dilate q b) := by
    dsimp [mass, dilate]
    fun_prop
  have hl := (hc.tendsto 0).comp hp
  have h0 : mass (dilate 0 b) < 1 := by simp [mass, dilate]
  refine (hl.eventually_lt_const h0).mono fun n hn => ?_
  change mass (dilate (p n) b) < 1 at hn
  by_contra! h
  apply hn.not_ge
  rw [← he n, mass_dilate _ (ht n).le, mass_dilate _ hb]
  have := ht n
  gcongr

/-- If nonzero coefficient vectors converge to zero, a subsequence admits
positive dilations tending to infinity with dilated vectors converging to
a nonzero vector. -/
theorem rescale_quartic {p : ℕ → Fin 4 → ℝ}
    (hp : Filter.Tendsto p Filter.atTop (nhds 0)) (hne : ∀ n, p n ≠ 0) :
    ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ) (w : Fin 4 → ℝ), StrictMono φ ∧
      (∀ n, 0 < t n) ∧ Filter.Tendsto t Filter.atTop Filter.atTop ∧ w ≠ 0 ∧
      Filter.Tendsto (fun n => dilate (p (φ n)) (t n)) Filter.atTop (nhds w) := by
  choose t ht he using fun n => normalize (hne n)
  let S := {x : Fin 4 → ℝ | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
  have hc : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc
  have hb (n : ℕ) : dilate (p n) (t n) ∈ S := by
    let w := dilate (p n) (t n)
    have h : mass w = 1 := he n
    intro i
    change w i ∈ _
    apply abs_le.mp
    exact (component_le w i).trans h.le
  obtain ⟨w, _, φ, hφ, hw⟩ := hc.tendsto_subseq hb
  refine ⟨φ, t ∘ φ, w, hφ, fun n => ht _, (scale_tendsto hp ht he).comp hφ.tendsto_atTop,
    ?_, hw⟩
  have hm : Continuous mass := by unfold mass; fun_prop
  have he' : mass w = 1 := tendsto_nhds_unique ((hm.tendsto w).comp hw)
    (tendsto_const_nhds.congr fun n => (he (φ n)).symm)
  rintro rfl
  simp [mass] at he'

/-- The quartic contribution to the last diagonal entry under the ternary
shear, in terms of four scaled matrix entries. -/
def drift (w : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  w 0 * s ^ 4 / 4 + w 1 * s ^ 3 + w 2 * s ^ 2 + 2 * w 3 * s

private theorem drift_nonzero {w : Fin 4 → ℝ} (hw : w ≠ 0) :
    ∃ s, drift w s ≠ 0 := by
  by_contra! h
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  unfold drift at h1 h2 h3 h4
  apply hw
  funext i
  fin_cases i <;> simp <;> linarith

/-- For nonzero coefficients `w`, the range of `drift w` contains the whole
nonnegative or nonpositive ray, by the leading-coefficient limits of
`Polynomial` and the intermediate value theorem. -/
theorem drift_ray {w : Fin 4 → ℝ} (hw : w ≠ 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ b : ℝ, 0 ≤ σ * b → ∃ s, drift w s = b := by
  let X : Polynomial ℝ := Polynomial.X
  let C := Polynomial.C (R := ℝ)
  let P : Polynomial ℝ := C (w 0 / 4) * X ^ 4 + C (w 1) * X ^ 3 + C (w 2) * X ^ 2 + C (2 * w 3) * X
  have he (s : ℝ) : P.eval s = drift w s := by simp [P, X, C, drift]; ring
  have h0 : P.eval 0 = 0 := by simp [he, drift]
  have hd : 0 < P.degree := by
    by_contra! h
    have hp := Polynomial.eq_C_of_degree_le_zero h
    obtain ⟨s, hs⟩ := drift_nonzero hw
    apply hs
    rw [← he, ← h0, hp, Polynomial.eval_C, Polynomial.eval_C]
  rcases le_total 0 P.leadingCoeff with h | h
  · refine ⟨1, one_ne_zero, fun b hb => ?_⟩
    have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hd h
    obtain ⟨x, hx, hx'⟩ := ((Filter.eventually_ge_atTop (0 : ℝ)).and
      (ht.eventually_ge_atTop b)).exists
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hx P.continuous.continuousOn
      (show b ∈ Set.Icc (P.eval 0) (P.eval x) from ⟨by simpa [h0] using hb, hx'⟩)
    exact ⟨s, (he s).symm.trans hs⟩
  · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, fun b hb => ?_⟩
    have ht := Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hd h
    obtain ⟨x, hx, hx'⟩ := ((Filter.eventually_ge_atTop (0 : ℝ)).and
      (ht.eventually_le_atBot b)).exists
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hx P.continuous.continuousOn
      (show b ∈ Set.Icc (P.eval x) (P.eval 0) from ⟨hx', by simpa [h0] using hb⟩)
    exact ⟨s, (he s).symm.trans hs⟩

end MathlibExt.Dynamics.IndefiniteValues
