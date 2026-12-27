/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PhyslibExt.Chemistry.HoneycombTightBinding
public import PhyslibExt.Chemistry.KagomeTightBinding
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Honeycomb nearest-neighbour dispersion relation

## 1. Overview

For the nearest-neighbour tight-binding model on the planar honeycomb lattice, a Bloch ansatz
on Bravais lattice cells with nonzero amplitude solves the time-dependent Schrödinger equations
if and only if its two-component cell amplitude is an eigenvector of the $2 \times 2$ Bloch
Hamiltonian $C(k) = t \begin{pmatrix} 0 & \overline{q} \\ q & 0 \end{pmatrix}$, where
$q = 1 + e^{i k \cdot v_1} + e^{i k \cdot v_2}$.

## 2. Main results

- `WantedExt.Physics.honeycomb_nearestNeighbourDispersion`: equivalence (for nonzero cell
  amplitude) between solving the nearest-neighbour cell equations and the eigenvector problem
  for `C(k)`, together with the dispersion relation `E ∈ {-|t| ‖q‖, |t| ‖q‖}`.

The Bloch ansatz is a wave on cells, not an element of the infinite lattice's `ℓ²` space.
The two components of a cell carry the same spatial phase, with no shift for the B site.

## 3. References

- [C. L. Fefferman, J. P. Lee-Thorp and M. I. Weinstein, *Honeycomb Schrödinger operators
  in the strong binding regime* (arXiv:1610.04930v2, §1.2, Eqs. (1.1)–(1.4))
  (not read; unverified)][fefferman2018honeycomb]
-/

@[expose] public section

namespace WantedExt.Physics

open Complex
open scoped InnerProductSpace ComplexConjugate

/-! ## 1. Auxiliary lemmas -/

private lemma hasDerivAt_blochWave (a : ℂ) (E : ℝ) (φ : ℂ) (T : ℝ) :
    HasDerivAt (fun s : ℝ => a * exp (-I * E * s) * φ)
      (-I * E * (a * exp (-I * E * T) * φ)) T := by
  have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) T :=
    (hasDerivAt_id T).ofReal_comp
  have hlin : HasDerivAt (fun s : ℝ => -I * (E : ℂ) * (s : ℂ)) (-I * (E : ℂ)) T := by
    simpa [mul_one] using hof.const_mul (-I * (E : ℂ))
  have hexp : HasDerivAt (fun s : ℝ => exp (-I * (E : ℂ) * (s : ℂ)))
      (exp (-I * (E : ℂ) * (T : ℂ)) * (-I * (E : ℂ))) T := by
    have hc := (Complex.hasDerivAt_exp (-I * (E : ℂ) * (T : ℂ))).scomp T hlin
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
  simpa [mul_comm, mul_left_comm, mul_assoc] using (hexp.const_mul a).mul_const φ

private lemma conj_exp_I_real (r : ℝ) :
    conj (exp (I * (r : ℂ))) = exp (-I * (r : ℂ)) := by
  rw [← Complex.exp_conj]
  simp [map_mul]

private lemma phase_shift_pos (k v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (n m : ℤ) :
    exp (I * (⟪k, (n + 1) • v₁ + m • v₂⟫_ℝ : ℂ)) =
      exp (I * (⟪k, n • v₁ + m • v₂⟫_ℝ : ℂ)) *
        exp (I * (⟪k, v₁⟫_ℝ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  simp [add_smul, inner_add_right, mul_add]
  ring

private lemma phase_shift_pos_snd (k v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (n m : ℤ) :
    exp (I * (⟪k, n • v₁ + (m + 1) • v₂⟫_ℝ : ℂ)) =
      exp (I * (⟪k, n • v₁ + m • v₂⟫_ℝ : ℂ)) *
        exp (I * (⟪k, v₂⟫_ℝ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  simp [add_smul, inner_add_right, mul_add]
  ring

private lemma phase_shift_neg (k v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (n m : ℤ) :
    exp (I * (⟪k, (n - 1) • v₁ + m • v₂⟫_ℝ : ℂ)) =
      exp (I * (⟪k, n • v₁ + m • v₂⟫_ℝ : ℂ)) *
        exp (-I * (⟪k, v₁⟫_ℝ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  simp [sub_smul, inner_add_right, inner_sub_right, mul_add, mul_sub]
  ring

private lemma phase_shift_neg_snd (k v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (n m : ℤ) :
    exp (I * (⟪k, n • v₁ + (m - 1) • v₂⟫_ℝ : ℂ)) =
      exp (I * (⟪k, n • v₁ + m • v₂⟫_ℝ : ℂ)) *
        exp (-I * (⟪k, v₂⟫_ℝ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  simp [sub_smul, inner_add_right, inner_sub_right, mul_add, mul_sub]
  ring

private lemma bloch_eigenvector_iff (t E : ℝ) (q : ℂ) (α : Fin 2 → ℂ) :
    (((t : ℂ) • (!![0, conj q; q, 0] : Matrix (Fin 2) (Fin 2) ℂ)).toLin' α =
        (E : ℂ) • α) ↔
      ((t : ℂ) * conj q * α 1 = (E : ℂ) * α 0 ∧
        (t : ℂ) * q * α 0 = (E : ℂ) * α 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := congrFun h 0
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc] using h0
    · have h1 := congrFun h 1
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc] using h1
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc] using h0
    · simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc] using h1

/-! ## 2. Dispersion relation -/

/-- **Honeycomb nearest-neighbour dispersion relation.** Let `v₁, v₂` generate the honeycomb
Bravais lattice of bond length `a > 0`, and let `k₁, k₂` be their reciprocal basis with
`kᵢ · vⱼ = 2π δᵢⱼ`. Take `k` strictly closer to zero than to any nonzero reciprocal
lattice point. Use real hopping `t ≠ 0` with prefactor `+t` and A-to-B cell offsets
`0, -v₁, -v₂`.
For example, the bonds at an A site in `honeycombSites` have these offsets when `v₁, v₂`
are the negatives of the generators displayed in `honeycombBravais`.

For real energy `E` and a nonzero constant complex amplitude `α` (A at index `0`, B at `1`),
the wave `α exp(-i E T) exp(i k · (n v₁ + m v₂))` solves `i ∂ψ/∂T = t ∑ ψ` over the
three neighbours at every cell and time if and only if `α` is an eigenvector of
`t !![0, conj q; q, 0]` for `E`, where `q = 1 + exp(i k · v₁) + exp(i k · v₂)`.
Such an amplitude exists if and only if `E` is one of `±|t| ‖q‖`.

The underscored hypotheses specify the physical lattice, zone and nonzero hopping, even
though substituting the wave into the cell equations does not require these restrictions.

Source: [C. L. Fefferman, J. P. Lee-Thorp and M. I. Weinstein, *Honeycomb Schrödinger operators
in the strong binding regime*
(arXiv:1610.04930v2, §1.2, Eqs. (1.1)–(1.4)) (not read; unverified)][fefferman2018honeycomb]. -/
@[nolint unusedArguments]
theorem honeycomb_nearestNeighbourDispersion {a : ℝ} (_ha : 0 < a)
    (v₁ v₂ k₁ k₂ k : EuclideanSpace ℝ (Fin 2))
    (_hΛ : (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) '' triangularLattice v₁ v₂ =
      honeycombBravais a)
    (_hdual : ⟪k₁, v₁⟫_ℝ = 2 * Real.pi ∧ ⟪k₁, v₂⟫_ℝ = 0 ∧
      ⟪k₂, v₁⟫_ℝ = 0 ∧ ⟪k₂, v₂⟫_ℝ = 2 * Real.pi)
    (_hk : ∀ G ∈ triangularLattice k₁ k₂, G ≠ 0 → dist k 0 < dist k G)
    (t : ℝ) (_ht : t ≠ 0) (E : ℝ) :
    let q := 1 + exp (I * ⟪k, v₁⟫_ℝ) + exp (I * ⟪k, v₂⟫_ℝ)
    let C : Matrix (Fin 2) (Fin 2) ℂ := (t : ℂ) • !![0, conj q; q, 0]
    let ψ (α : Fin 2 → ℂ) (s : Fin 2) (n m : ℤ) (T : ℝ) :=
      α s * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ)
    let solves (α : Fin 2 → ℂ) : Prop := ∀ (n m : ℤ) (T : ℝ),
      HasDerivAt (ψ α 0 n m)
        (-I * t * (ψ α 1 n m T + ψ α 1 (n - 1) m T + ψ α 1 n (m - 1) T)) T ∧
      HasDerivAt (ψ α 1 n m)
        (-I * t * (ψ α 0 n m T + ψ α 0 (n + 1) m T + ψ α 0 n (m + 1) T)) T
    (∀ α : Fin 2 → ℂ, α ≠ 0 →
      (solves α ↔ Module.End.HasEigenvector C.toLin' (E : ℂ) α)) ∧
      ((∃ α : Fin 2 → ℂ, α ≠ 0 ∧ solves α) ↔
        E ∈ ({-(|t| * ‖q‖), |t| * ‖q‖} : Set ℝ)) := by
  dsimp only
  set q : ℂ := 1 + exp (I * ⟪k, v₁⟫_ℝ) + exp (I * ⟪k, v₂⟫_ℝ)
  set C : Matrix (Fin 2) (Fin 2) ℂ := (t : ℂ) • !![0, conj q; q, 0]
  have hconj_q : conj q = 1 + exp (-I * ⟪k, v₁⟫_ℝ) + exp (-I * ⟪k, v₂⟫_ℝ) := by
    simp only [q, map_add, map_one, conj_exp_I_real]
  have heq : ∀ α : Fin 2 → ℂ,
      (∀ (n m : ℤ) (T : ℝ),
        HasDerivAt (fun s : ℝ =>
          α 0 * exp (-I * E * s) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ))
          (-I * t * (α 1 * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) +
            α 1 * exp (-I * E * T) * exp (I * ⟪k, (n - 1) • v₁ + m • v₂⟫_ℝ) +
            α 1 * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + (m - 1) • v₂⟫_ℝ))) T ∧
        HasDerivAt (fun s : ℝ =>
          α 1 * exp (-I * E * s) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ))
          (-I * t * (α 0 * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) +
            α 0 * exp (-I * E * T) * exp (I * ⟪k, (n + 1) • v₁ + m • v₂⟫_ℝ) +
            α 0 * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + (m + 1) • v₂⟫_ℝ))) T) ↔
      ((t : ℂ) * conj q * α 1 = (E : ℂ) * α 0 ∧
        (t : ℂ) * q * α 0 = (E : ℂ) * α 1) := by
    intro α
    constructor
    · intro h
      obtain ⟨h0, h1⟩ := h 0 0 0
      have hd0 := hasDerivAt_blochWave (α 0) E
        (exp (I * ⟪k, (0 : ℤ) • v₁ + (0 : ℤ) • v₂⟫_ℝ)) 0
      have hd1 := hasDerivAt_blochWave (α 1) E
        (exp (I * ⟪k, (0 : ℤ) • v₁ + (0 : ℤ) • v₂⟫_ℝ)) 0
      have he0 := hd0.unique h0
      have he1 := hd1.unique h1
      rw [phase_shift_neg k v₁ v₂ 0 0, phase_shift_neg_snd k v₁ v₂ 0 0] at he0
      rw [phase_shift_pos k v₁ v₂ 0 0, phase_shift_pos_snd k v₁ v₂ 0 0] at he1
      simp only [zero_smul, add_zero, inner_zero_right, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, one_mul] at he0 he1
      have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
      refine ⟨?_, ?_⟩
      · have he0' : -I * ((E : ℂ) * α 0) = -I * ((t : ℂ) * conj q * α 1) := by
          rw [hconj_q]; linear_combination he0
        exact (mul_left_cancel₀ hI he0').symm
      · have he1' : -I * ((E : ℂ) * α 1) = -I * ((t : ℂ) * q * α 0) := by
          simp only [q]; linear_combination he1
        exact (mul_left_cancel₀ hI he1').symm
    · rintro ⟨hc0, hc1⟩ n m T
      constructor
      · have hd := hasDerivAt_blochWave (α 0) E (exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ)) T
        convert hd using 1
        rw [phase_shift_neg k v₁ v₂ n m, phase_shift_neg_snd k v₁ v₂ n m]
        have hsum :
            -I * (t : ℂ) *
              (α 1 * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) +
                α 1 * exp (-I * E * T) *
                  (exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) * exp (-I * ⟪k, v₁⟫_ℝ)) +
                α 1 * exp (-I * E * T) *
                  (exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) * exp (-I * ⟪k, v₂⟫_ℝ))) =
            -I * ((t : ℂ) * conj q * α 1) *
              exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) := by
          rw [hconj_q]; ring
        rw [hsum, hc0]
        ring
      · have hd := hasDerivAt_blochWave (α 1) E (exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ)) T
        convert hd using 1
        rw [phase_shift_pos k v₁ v₂ n m, phase_shift_pos_snd k v₁ v₂ n m]
        have hsum :
            -I * (t : ℂ) *
              (α 0 * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) +
                α 0 * exp (-I * E * T) *
                  (exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) * exp (I * ⟪k, v₁⟫_ℝ)) +
                α 0 * exp (-I * E * T) *
                  (exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) * exp (I * ⟪k, v₂⟫_ℝ))) =
            -I * ((t : ℂ) * q * α 0) *
              exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) := by
          simp only [q]; ring
        rw [hsum, hc1]
        ring
  have hpart1 : ∀ α : Fin 2 → ℂ, α ≠ 0 →
      ((∀ (n m : ℤ) (T : ℝ),
        HasDerivAt (fun s : ℝ =>
          α 0 * exp (-I * E * s) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ))
          (-I * t * (α 1 * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) +
            α 1 * exp (-I * E * T) * exp (I * ⟪k, (n - 1) • v₁ + m • v₂⟫_ℝ) +
            α 1 * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + (m - 1) • v₂⟫_ℝ))) T ∧
        HasDerivAt (fun s : ℝ =>
          α 1 * exp (-I * E * s) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ))
          (-I * t * (α 0 * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ) +
            α 0 * exp (-I * E * T) * exp (I * ⟪k, (n + 1) • v₁ + m • v₂⟫_ℝ) +
            α 0 * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + (m + 1) • v₂⟫_ℝ))) T) ↔
      Module.End.HasEigenvector C.toLin' (E : ℂ) α) := by
    intro α hα
    rw [heq α, ← bloch_eigenvector_iff t E q α, Module.End.hasEigenvector_iff,
      Module.End.mem_eigenspace_iff]
    exact ⟨fun h => ⟨h, hα⟩, fun h => h.1⟩
  refine ⟨hpart1, ?_⟩
  have hnorm_sq : conj q * q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' q
  have hsq_cast :
      (t : ℂ) ^ 2 * ((‖q‖ ^ 2 : ℝ) : ℂ) = ((|t| * ‖q‖ : ℝ) : ℂ) ^ 2 := by
    have : t ^ 2 * ‖q‖ ^ 2 = (|t| * ‖q‖) ^ 2 := by rw [mul_pow, sq_abs]
    exact_mod_cast this
  constructor
  · rintro ⟨α, hα, hsol⟩
    obtain ⟨hc0, hc1⟩ := (heq α).mp hsol
    have hsq : (E : ℂ) ^ 2 = ((|t| * ‖q‖ : ℝ) : ℂ) ^ 2 := by
      have h0sq : ((E : ℂ) ^ 2 - (t : ℂ) ^ 2 * (conj q * q)) * α 0 = 0 := by
        linear_combination -(E : ℂ) * hc0 - (t : ℂ) * conj q * hc1
      have h1sq : ((E : ℂ) ^ 2 - (t : ℂ) ^ 2 * (conj q * q)) * α 1 = 0 := by
        linear_combination -(E : ℂ) * hc1 - (t : ℂ) * q * hc0
      have hcoeff : (E : ℂ) ^ 2 - (t : ℂ) ^ 2 * (conj q * q) = 0 := by
        by_contra hne
        apply hα
        ext i
        fin_cases i
        · exact (mul_eq_zero.mp h0sq).resolve_left hne
        · exact (mul_eq_zero.mp h1sq).resolve_left hne
      have hsub := sub_eq_zero.mp hcoeff
      rw [hnorm_sq, hsq_cast] at hsub
      exact hsub
    have hsqR : E ^ 2 = (|t| * ‖q‖) ^ 2 := by
      exact_mod_cast hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqR with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro hE
    have hsqR : E ^ 2 = (|t| * ‖q‖) ^ 2 := by
      rcases hE with rfl | rfl <;> ring
    have hsq : (E : ℂ) ^ 2 = (t : ℂ) ^ 2 * (conj q * q) := by
      rw [hnorm_sq, hsq_cast]
      exact_mod_cast hsqR
    by_cases hq : q = 0
    · have hE0 : E = 0 := by
        have h := hsqR
        rw [hq, norm_zero, mul_zero, zero_pow two_ne_zero] at h
        exact sq_eq_zero_iff.mp h
      refine ⟨![1, 0], ?_, (heq ![1, 0]).mpr ?_⟩
      · intro h0
        have := congrFun h0 0
        norm_num at this
      · simp [hq, hE0]
    · refine ⟨![(t : ℂ) * conj q, (E : ℂ)], ?_,
        (heq ![(t : ℂ) * conj q, (E : ℂ)]).mpr ?_⟩
      · intro h0
        have h00 := congrFun h0 0
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr _ht
        have hcq : conj q ≠ 0 := by simpa using hq
        exact mul_ne_zero htC hcq h00
      · constructor
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -hsq

end WantedExt.Physics
