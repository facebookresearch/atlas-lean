/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhyslibExt.Chemistry.HoneycombDispersion

/-! # Tests for the honeycomb nearest-neighbour dispersion relation -/

open Complex WantedExt.Physics
open scoped InnerProductSpace ComplexConjugate

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

private lemma vec2_inner (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  simp [vec2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma vec2_dist_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (vec2 x₁ y₁) (vec2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [vec2, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private noncomputable def v₁₀ : EuclideanSpace ℝ (Fin 2) := vec2 (3 / 2) (√3 / 2)
private noncomputable def v₂₀ : EuclideanSpace ℝ (Fin 2) := vec2 (3 / 2) (-√3 / 2)
private noncomputable def k₁₀ : EuclideanSpace ℝ (Fin 2) :=
  vec2 (2 * Real.pi / 3) (2 * Real.pi / √3)
private noncomputable def k₂₀ : EuclideanSpace ℝ (Fin 2) :=
  vec2 (2 * Real.pi / 3) (-2 * Real.pi / √3)

private lemma honeycomb_lattice_unit :
    (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) '' triangularLattice v₁₀ v₂₀ =
      honeycombBravais 1 := by
  ext p
  constructor
  · rintro ⟨x, ⟨m, n, rfl⟩, rfl⟩
    refine ⟨m, n, ?_⟩
    ext <;> simp [v₁₀, v₂₀, vec2, smul_eq_mul] <;> ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨m • v₁₀ + n • v₂₀, ⟨m, n, rfl⟩, ?_⟩
    ext <;> simp [v₁₀, v₂₀, vec2, smul_eq_mul] <;> ring

private lemma honeycomb_dual_unit :
    ⟪k₁₀, v₁₀⟫_ℝ = 2 * Real.pi ∧ ⟪k₁₀, v₂₀⟫_ℝ = 0 ∧
      ⟪k₂₀, v₁₀⟫_ℝ = 0 ∧ ⟪k₂₀, v₂₀⟫_ℝ = 2 * Real.pi := by
  have hsq3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [k₁₀, v₁₀, vec2_inner]; field_simp; ring
  · rw [k₁₀, v₂₀, vec2_inner]; field_simp; ring
  · rw [k₂₀, v₁₀, vec2_inner]; field_simp; ring
  · rw [k₂₀, v₂₀, vec2_inner]; field_simp; ring

private lemma lattice_mem_coords {G : EuclideanSpace ℝ (Fin 2)}
    (hG : G ∈ triangularLattice k₁₀ k₂₀) :
    ∃ n m : ℤ,
      G = vec2 ((n + m : ℝ) * (2 * Real.pi / 3)) ((n - m : ℝ) * (2 * Real.pi / √3)) := by
  obtain ⟨n, m, rfl⟩ := hG
  refine ⟨n, m, ?_⟩
  ext i
  fin_cases i <;> simp [k₁₀, k₂₀, vec2] <;> ring

private lemma dist_lt_of_sq_lt {x y : EuclideanSpace ℝ (Fin 2)} {z : EuclideanSpace ℝ (Fin 2)}
    (h : dist x y ^ 2 < dist x z ^ 2) : dist x y < dist x z := by
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := z)]

private lemma zero_in_bz :
    ∀ G ∈ triangularLattice k₁₀ k₂₀, G ≠ 0 →
      dist (vec2 0 0) 0 < dist (vec2 0 0) G := by
  intro G hG hG0
  obtain ⟨n, m, rfl⟩ := lattice_mem_coords hG
  have h0 : vec2 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) := by ext i; fin_cases i <;> simp [vec2]
  have hnm : n ≠ 0 ∨ m ≠ 0 := by
    by_contra h
    push Not at h
    apply hG0
    ext i
    fin_cases i <;> simp [vec2, h.1, h.2]
  rw [h0, dist_self, dist_zero_left]
  exact norm_pos_iff.mpr hG0

-- 1. Γ-point (k = 0), hopping t = 2: q = 3, allowed energies are ±6; E = 6 has α = ![1, 1],
-- while E = 0 has no nonzero solution.
example :
    let q := 1 + exp (I * ⟪vec2 0 0, v₁₀⟫_ℝ) + exp (I * ⟪vec2 0 0, v₂₀⟫_ℝ)
    let C : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℝ) : ℂ) • !![0, conj q; q, 0]
    q = 3 ∧
      Module.End.HasEigenvector C.toLin' ((6 : ℝ) : ℂ) ![1, 1] ∧
      ¬ (∃ α : Fin 2 → ℂ, α ≠ 0 ∧
        Module.End.HasEigenvector C.toLin' ((0 : ℝ) : ℂ) α) := by
  dsimp only
  have hq :
      1 + exp (I * ⟪vec2 0 0, v₁₀⟫_ℝ) + exp (I * ⟪vec2 0 0, v₂₀⟫_ℝ) = 3 := by
    simp [v₁₀, v₂₀, vec2_inner]
    norm_num
  refine ⟨hq, ?_, ?_⟩
  · rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, fun h => by have := congrFun h 0; norm_num at this⟩
    ext i
    fin_cases i <;>
      simp [hq, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat] <;>
      norm_num
  · rintro ⟨α, hα, heig⟩
    have hdisp := honeycomb_nearestNeighbourDispersion (a := 1) (by norm_num)
      v₁₀ v₂₀ k₁₀ k₂₀ (vec2 0 0) honeycomb_lattice_unit honeycomb_dual_unit
      zero_in_bz 2 (by norm_num) 0
    have hmem := hdisp.2.mp ⟨α, hα, (hdisp.1 α hα).mpr heig⟩
    simp [hq] at hmem

-- 2. Half-Dirac point k = (0, 2π / (3√3)) strictly inside the first Brillouin zone,
-- with negative hopping t = -3: q = 2 (phases π/3 and -π/3), so E ∈ {-6, 6}
-- admits a nonzero Bloch wave while E = 3 does not.
example :
    let k := vec2 0 (2 * Real.pi / (3 * √3))
    let q := 1 + exp (I * ⟪k, v₁₀⟫_ℝ) + exp (I * ⟪k, v₂₀⟫_ℝ)
    q = 2 ∧
      (∀ G ∈ triangularLattice k₁₀ k₂₀, G ≠ 0 → dist k 0 < dist k G) ∧
      ((∃ α : Fin 2 → ℂ, α ≠ 0 ∧
          Module.End.HasEigenvector ((((-3 : ℝ) : ℂ) • !![0, conj q; q, 0]).toLin')
            ((-6 : ℝ) : ℂ) α) ∧
        ¬ (∃ α : Fin 2 → ℂ, α ≠ 0 ∧
          Module.End.HasEigenvector ((((-3 : ℝ) : ℂ) • !![0, conj q; q, 0]).toLin')
            ((3 : ℝ) : ℂ) α)) := by
  dsimp only
  set k := vec2 0 (2 * Real.pi / (3 * √3))
  have hsq3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hip1 : ⟪k, v₁₀⟫_ℝ = Real.pi / 3 := by
    rw [show k = vec2 0 (2 * Real.pi / (3 * √3)) from rfl, v₁₀, vec2_inner]
    field_simp
    ring
  have hip2 : ⟪k, v₂₀⟫_ℝ = -(Real.pi / 3) := by
    rw [show k = vec2 0 (2 * Real.pi / (3 * √3)) from rfl, v₂₀, vec2_inner]
    field_simp
    ring
  have hq :
      1 + exp (I * (⟪k, v₁₀⟫_ℝ : ℂ)) + exp (I * (⟪k, v₂₀⟫_ℝ : ℂ)) = 2 := by
    rw [hip1, hip2, Complex.ofReal_neg, mul_neg]
    have hsum : exp (I * ((Real.pi / 3 : ℝ) : ℂ)) + exp (-(I * ((Real.pi / 3 : ℝ) : ℂ))) =
        2 * (Real.cos (Real.pi / 3) : ℂ) := by
      have h := Complex.two_cos ((Real.pi / 3 : ℝ) : ℂ)
      rw [← Complex.ofReal_cos] at h
      simpa [mul_comm] using h.symm
    have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    rw [add_assoc, hsum, hcos]
    norm_num
  have hbz : ∀ G ∈ triangularLattice k₁₀ k₂₀, G ≠ 0 → dist k 0 < dist k G := by
    intro G hG hG0
    obtain ⟨n, m, rfl⟩ := lattice_mem_coords hG
    have hnm : n ≠ 0 ∨ m ≠ 0 := by
      by_contra h
      push Not at h
      apply hG0
      ext i
      fin_cases i <;> simp [vec2, h.1, h.2]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = vec2 0 0 := by ext i; fin_cases i <;> simp [vec2]
    apply dist_lt_of_sq_lt
    rw [h0, show k = vec2 0 (2 * Real.pi / (3 * √3)) from rfl, vec2_dist_sq, vec2_dist_sq]
    have hpi : 0 < (2 * Real.pi / 3) ^ 2 := by positivity
    have hdiff :
        (0 - (n + m : ℝ) * (2 * Real.pi / 3)) ^ 2 +
          (2 * Real.pi / (3 * √3) - (n - m : ℝ) * (2 * Real.pi / √3)) ^ 2 -
          ((0 - 0) ^ 2 + (2 * Real.pi / (3 * √3) - 0) ^ 2) =
        2 * (2 * Real.pi / 3) ^ 2 * (2 * ((n : ℝ) ^ 2 - n * m + m ^ 2) - (n - m)) := by
      field_simp
      rw [hsq3_sq]
      ring
    suffices hpos : (0 : ℝ) < 2 * ((n : ℝ) ^ 2 - n * m + m ^ 2) - (n - m) by
      linarith [mul_pos hpi hpos]
    have hposZ : (0 : ℤ) < 2 * (n ^ 2 - n * m + m ^ 2) - (n - m) := by
      have hid : 2 * (n ^ 2 - n * m + m ^ 2) - (n - m) =
          (n - m) ^ 2 + n * (n - 1) + m * (m + 1) := by ring
      rw [hid]
      have hn1 : 0 ≤ n * (n - 1) := by
        by_cases h : n ≤ 0
        · nlinarith
        · nlinarith
      have hm1 : 0 ≤ m * (m + 1) := by
        by_cases h : m ≤ -1
        · nlinarith
        · nlinarith
      by_cases heq : n = m
      · subst heq
        have hn0 : n ≠ 0 := by rcases hnm with h | h <;> exact h
        have hpos_val : 0 < n * (n - 1) + n * (n + 1) := by
          have : n * (n - 1) + n * (n + 1) = 2 * n ^ 2 := by ring
          rw [this]
          positivity
        linarith [sq_nonneg (n - n)]
      · have hsq : 0 < (n - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr heq)
        linarith
    exact_mod_cast hposZ
  refine ⟨hq, hbz, ?_, ?_⟩
  · have hdisp := honeycomb_nearestNeighbourDispersion (a := 1) (by norm_num)
      v₁₀ v₂₀ k₁₀ k₂₀ k honeycomb_lattice_unit honeycomb_dual_unit hbz
      (-3) (by norm_num) (-6)
    have hmem : (-6 : ℝ) ∈ ({-(|-3| * ‖(2 : ℂ)‖), |-3| * ‖(2 : ℂ)‖} : Set ℝ) := by
      norm_num
    obtain ⟨α, hα, hsol⟩ := hdisp.2.mpr (by simpa [hq] using hmem)
    exact ⟨α, hα, (hdisp.1 α hα).mp hsol⟩
  · rintro ⟨α, hα, heig⟩
    have hdisp := honeycomb_nearestNeighbourDispersion (a := 1) (by norm_num)
      v₁₀ v₂₀ k₁₀ k₂₀ k honeycomb_lattice_unit honeycomb_dual_unit hbz
      (-3) (by norm_num) 3
    have hmem := hdisp.2.mp ⟨α, hα, (hdisp.1 α hα).mpr heig⟩
    rw [hq] at hmem
    norm_num at hmem

-- 3. Asymmetric point k = k₁₀ / 4 strictly inside the first Brillouin zone with nonreal
-- structure factor q = 2 + i (so conj q = 2 - i ≠ q) and hopping t = 1: apply
-- `honeycomb_nearestNeighbourDispersion` directly to confirm that α = ![conj q, ‖q‖] solves
-- the cell Bloch equations while the conjugate-swapped amplitude α' = ![q, ‖q‖] does not.
example :
    let k := vec2 (Real.pi / 6) (Real.pi / (2 * √3))
    let q := 1 + exp (I * ⟪k, v₁₀⟫_ℝ) + exp (I * ⟪k, v₂₀⟫_ℝ)
    let E : ℝ := ‖q‖
    let ψ (α : Fin 2 → ℂ) (s : Fin 2) (n m : ℤ) (T : ℝ) :=
      α s * exp (-I * E * T) * exp (I * ⟪k, n • v₁₀ + m • v₂₀⟫_ℝ)
    let solves (α : Fin 2 → ℂ) : Prop := ∀ (n m : ℤ) (T : ℝ),
      HasDerivAt (ψ α 0 n m)
        (-I * ((1 : ℝ) : ℂ) *
          (ψ α 1 n m T + ψ α 1 (n - 1) m T + ψ α 1 n (m - 1) T)) T ∧
      HasDerivAt (ψ α 1 n m)
        (-I * ((1 : ℝ) : ℂ) *
          (ψ α 0 n m T + ψ α 0 (n + 1) m T + ψ α 0 n (m + 1) T)) T
    q = 2 + I ∧
      conj q ≠ q ∧
      solves ![conj q, (E : ℂ)] ∧
      ¬ solves ![q, (E : ℂ)] := by
  dsimp only
  set k := vec2 (Real.pi / 6) (Real.pi / (2 * √3))
  have hsq3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hip1 : ⟪k, v₁₀⟫_ℝ = Real.pi / 2 := by
    rw [show k = vec2 (Real.pi / 6) (Real.pi / (2 * √3)) from rfl, v₁₀, vec2_inner]
    field_simp
    ring
  have hip2 : ⟪k, v₂₀⟫_ℝ = 0 := by
    rw [show k = vec2 (Real.pi / 6) (Real.pi / (2 * √3)) from rfl, v₂₀, vec2_inner]
    field_simp
    ring
  have hq :
      1 + exp (I * (⟪k, v₁₀⟫_ℝ : ℂ)) +
        exp (I * (⟪k, v₂₀⟫_ℝ : ℂ)) = 2 + I := by
    rw [hip1, hip2, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [mul_comm I ((Real.pi / 2 : ℝ) : ℂ), Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have hbz : ∀ G ∈ triangularLattice k₁₀ k₂₀, G ≠ 0 → dist k 0 < dist k G := by
    intro G hG hG0
    obtain ⟨n, m, rfl⟩ := lattice_mem_coords hG
    have hnm : n ≠ 0 ∨ m ≠ 0 := by
      by_contra h
      push Not at h
      apply hG0
      ext i
      fin_cases i <;> simp [vec2, h.1, h.2]
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = vec2 0 0 := by ext i; fin_cases i <;> simp [vec2]
    apply dist_lt_of_sq_lt
    rw [h0, show k = vec2 (Real.pi / 6) (Real.pi / (2 * √3)) from rfl,
      vec2_dist_sq, vec2_dist_sq]
    have hpi : 0 < (2 * Real.pi / 3) ^ 2 := by positivity
    have hdiff :
        (Real.pi / 6 - (n + m : ℝ) * (2 * Real.pi / 3)) ^ 2 +
          (Real.pi / (2 * √3) - (n - m : ℝ) * (2 * Real.pi / √3)) ^ 2 -
          ((Real.pi / 6 - 0) ^ 2 + (Real.pi / (2 * √3) - 0) ^ 2) =
        (2 * Real.pi / 3) ^ 2 * (4 * ((n : ℝ) ^ 2 - n * m + m ^ 2) - (2 * n - m)) := by
      field_simp
      rw [hsq3_sq]
      ring
    suffices hpos : (0 : ℝ) < 4 * ((n : ℝ) ^ 2 - n * m + m ^ 2) - (2 * n - m) by
      linarith [mul_pos hpi hpos]
    have hposZ : (0 : ℤ) < 4 * (n ^ 2 - n * m + m ^ 2) - (2 * n - m) := by
      have hid : 4 * (n ^ 2 - n * m + m ^ 2) - (2 * n - m) =
          2 * (n - m) ^ 2 + 2 * (n * (n - 1)) + m * (2 * m + 1) := by ring
      rw [hid]
      have hn1 : 0 ≤ n * (n - 1) := by
        by_cases h : n ≤ 0 <;> nlinarith
      have hm1 : 0 ≤ m * (2 * m + 1) := by
        by_cases h : m ≤ -1 <;> nlinarith
      by_cases heq : n = m
      · subst heq
        have hn0 : n ≠ 0 := by rcases hnm with h | h <;> exact h
        have hpos_val : 0 < 2 * (n * (n - 1)) + n * (2 * n + 1) := by
          have : 2 * (n * (n - 1)) + n * (2 * n + 1) = n * (4 * n - 1) := by ring
          rw [this]
          by_cases h : n ≤ -1
          · nlinarith
          · have h1 : 1 ≤ n := by omega
            nlinarith
        linarith [sq_nonneg (n - n)]
      · have hsq : 0 < (n - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr heq)
        linarith
    exact_mod_cast hposZ
  have hconj_ne : conj (2 + I) ≠ 2 + I := by
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  have hconj_val : conj (2 + I) * (2 + I) = 5 := by
    have h : conj (2 + I) = 2 - I := by
      simp [map_add, map_ofNat]
      ring
    rw [h]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  have hnorm_sq : ((‖(2 + I : ℂ)‖ : ℂ) ^ 2) = 5 := by
    have h1 : conj (2 + I) * (2 + I) = ((‖(2 + I : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' (2 + I : ℂ)
    rw [← Complex.ofReal_pow, ← h1, hconj_val]
  have hnorm_ne : (‖(2 + I : ℂ)‖ : ℂ) ≠ 0 := by
    intro hz
    have := hnorm_sq
    simp [hz] at this
  have hdisp := honeycomb_nearestNeighbourDispersion (a := 1) (by norm_num)
    v₁₀ v₂₀ k₁₀ k₂₀ k honeycomb_lattice_unit honeycomb_dual_unit hbz 1 (by norm_num)
    ‖1 + exp (I * (⟪k, v₁₀⟫_ℝ : ℂ)) + exp (I * (⟪k, v₂₀⟫_ℝ : ℂ))‖
  have hα_ne : ![conj (2 + I), (‖(2 + I : ℂ)‖ : ℂ)] ≠ 0 := fun h => by
    have := congrFun h 1
    exact hnorm_ne this
  have hα'_ne : ![(2 + I : ℂ), (‖(2 + I : ℂ)‖ : ℂ)] ≠ 0 := fun h => by
    have := congrFun h 1
    exact hnorm_ne this
  refine ⟨hq, ?_, ?_, ?_⟩
  · simpa [hq] using hconj_ne
  · have heig : Module.End.HasEigenvector
        ((((1 : ℝ) : ℂ) • !![0, conj (2 + I); (2 + I), 0]).toLin')
        (‖(2 + I : ℂ)‖ : ℂ) ![conj (2 + I), (‖(2 + I : ℂ)‖ : ℂ)] := by
      rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
      refine ⟨?_, hα_ne⟩
      ext i
      fin_cases i
      · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
      · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]
        calc (2 + I) * (2 + -I) = 5 := by ring_nf; simp [Complex.I_sq]; norm_num
          _ = (‖(2 + I : ℂ)‖ : ℂ) * (‖(2 + I : ℂ)‖ : ℂ) := by rw [← sq, hnorm_sq]
    have hsol := (hdisp.1 ![conj (2 + I), (‖(2 + I : ℂ)‖ : ℂ)] hα_ne).mpr
      (by rw [hq]; exact heig)
    simpa [hq] using hsol
  · intro hsol
    have heig := (hdisp.1 ![(2 + I : ℂ), (‖(2 + I : ℂ)‖ : ℂ)] hα'_ne).mp
      (by simpa only [hq] using hsol)
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at heig
    have h0 := congrFun heig.1 0
    simp only [hq, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      one_smul, Complex.ofReal_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, zero_mul, zero_add] at h0
    rw [mul_comm (‖(2 + I : ℂ)‖ : ℂ) (2 + I)] at h0
    exact hconj_ne (mul_right_cancel₀ hnorm_ne h0)
