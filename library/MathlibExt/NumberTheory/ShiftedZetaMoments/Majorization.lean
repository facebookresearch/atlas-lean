/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.ShiftPhase
public import MathlibExt.NumberTheory.ShiftedZetaMoments.FourthRoots

/-!
# Coefficient majorization for Dirichlet polynomials

Pair a Dirichlet polynomial with a polynomial on fourth roots of unity. At each index
the second coefficient dominates the norm of the first. Keeping a finite family of terms
with possible repetitions makes the condition stable under multiplication, with additive
bounds on the logarithms of the indices.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset

/-- The functions have finite expansions over the same positive integer indices, each at
most `exp D`. The coefficients of the second expansion are real majorants of the norms of
the first coefficients. Repeated indices are allowed. -/
def Majorizes {P : Finset ℕ} (D : ℝ) (F : ℝ → ℂ) (G : (P → Fin 4) → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (c : ι → ℂ) (d : ι → ℝ),
    (∀ i, 0 < n i ∧ Real.log (n i) ≤ D ∧ ‖c i‖ ≤ d i) ∧
    (∀ t, F t = ∑ i, c i * wave (n i) t) ∧
    (∀ w, G w = ∑ i, (d i : ℂ) * rootPhase (n i) w)

namespace Majorizes

variable {P : Finset ℕ} {D E : ℝ} {F F' : ℝ → ℂ} {G G' : (P → Fin 4) → ℂ}

/-- Increasing the bound on the logarithms of the indices preserves majorization. -/
theorem mono (h : Majorizes D F G) (he : D ≤ E) : Majorizes E F G := by
  obtain ⟨ι, f, n, c, d, h, hf, hg⟩ := h
  exact ⟨ι, f, n, c, d, fun i => ⟨(h i).1, (h i).2.1.trans he, (h i).2.2⟩, hf, hg⟩

/-- A single term at a positive index is majorized by the corresponding term with
coefficient the norm, at logarithmic bound `log n`. -/
theorem term (P : Finset ℕ) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    Majorizes (Real.log n) (fun t => c * wave n t)
      (fun w : P → Fin 4 => (‖c‖ : ℂ) * rootPhase n w) :=
  ⟨Unit, inferInstance, fun _ => n, fun _ => c, fun _ => ‖c‖, fun _ => ⟨hn, le_rfl, le_rfl⟩,
    fun _ => by simp, fun _ => by simp⟩

/-- A nonnegative constant majorizes itself with logarithmic bound zero. -/
theorem const (P : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Majorizes 0 (fun _ => (x : ℂ)) (fun _ : P → Fin 4 => (x : ℂ)) := by
  simpa [wave, rootPhase, abs_of_nonneg hx] using term P (n := 1) one_pos (x : ℂ)

/-- Majorized polynomials on the real line are continuous. -/
theorem continuous (h : Majorizes D F G) : Continuous F := by
  obtain ⟨ι, f, n, c, d, _, hf, _⟩ := h
  rw [funext hf]
  unfold wave
  fun_prop

/-- Majorization is closed under addition at the same logarithmic bound. -/
theorem add (h : Majorizes D F G) (h' : Majorizes D F' G') :
    Majorizes D (fun t => F t + F' t) (fun w => G w + G' w) := by
  obtain ⟨ι, f, n, c, d, a, b, e⟩ := h
  obtain ⟨κ, g, m, u, v, a', b', e'⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim n m, Sum.elim c u, Sum.elim d v,
    fun i => ?_, fun t => ?_, fun w => ?_⟩
  · cases i with
    | inl i => exact a i
    | inr i => exact a' i
  · simp [Fintype.sum_sum_type, b, b']
  · simp [Fintype.sum_sum_type, e, e']

/-- Multiplication adds the logarithmic bounds and preserves majorization. -/
theorem mul (h : Majorizes D F G) (h' : Majorizes E F' G') :
    Majorizes (D + E) (fun t => F t * F' t) (fun w => G w * G' w) := by
  obtain ⟨ι, f, n, c, d, a, b, e⟩ := h
  obtain ⟨κ, g, m, u, v, a', b', e'⟩ := h'
  refine ⟨ι × κ, inferInstance, fun i => n i.1 * m i.2, fun i => c i.1 * u i.2,
    fun i => d i.1 * v i.2, ?_, fun t => ?_, fun w => ?_⟩
  · rintro ⟨i, j⟩
    obtain ⟨hi, hi', hc⟩ := a i
    obtain ⟨hj, hj', hu⟩ := a' j
    refine ⟨mul_pos hi hj, ?_, ?_⟩
    · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      exact add_le_add hi' hj'
    · rw [norm_mul]
      exact mul_le_mul hc hu (norm_nonneg _) ((norm_nonneg _).trans hc)
  · simp only [b, b', sum_mul_sum, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
    rw [wave_mul (a i).1 (a' j).1]
    ring
  · simp only [e, e', sum_mul_sum, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
    rw [rootPhase_mul (a i).1 (a' j).1, Complex.ofReal_mul]
    ring

/-- A common nonnegative logarithmic bound suffices for any finite sum of majorized
polynomials. -/
theorem sum {ι : Type*} {F : ι → ℝ → ℂ} {G : ι → (P → Fin 4) → ℂ}
    (s : Finset ι) (hD : 0 ≤ D) (h : ∀ i ∈ s, Majorizes D (F i) (G i)) :
    Majorizes D (fun t => ∑ i ∈ s, F i t) (fun w => ∑ i ∈ s, G i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const P (le_refl (0 : ℝ))).mono hD
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The sum of the individual logarithmic bounds suffices for a finite product. -/
theorem prod {ι : Type*} {F : ι → ℝ → ℂ} {G : ι → (P → Fin 4) → ℂ}
    (s : Finset ι) (L : ι → ℝ) (h : ∀ i ∈ s, Majorizes (L i) (F i) (G i)) :
    Majorizes (∑ i ∈ s, L i) (fun t => ∏ i ∈ s, F i t) (fun w => ∏ i ∈ s, G i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const P (zero_le_one' ℝ)
  | @insert a s ha ih =>
    simp only [prod_insert ha, sum_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Raising both polynomials to a natural power multiplies the logarithmic bound
by the exponent. -/
theorem pow (h : Majorizes D F G) (r : ℕ) :
    Majorizes (r * D) (fun t => F t ^ r) (fun w => G w ^ r) := by
  induction r with
  | zero => simpa using const P (zero_le_one' ℝ)
  | succ r ih => simpa [pow_succ, add_mul] using ih.mul h

end Majorizes

end MathlibExt.NumberTheory.ShiftedZetaMoments
