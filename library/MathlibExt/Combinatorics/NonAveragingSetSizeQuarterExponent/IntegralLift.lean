/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Group.AddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Integral lifts of non-averaging configurations

The indices stay fixed when changing coordinates. Appending a coordinate of one records the
cardinality in each subset sum. A character gives a new first coordinate, whose contribution
to a scaled determinant is integral by the alternating relation on the old columns.
-/

open Finset Matrix

noncomputable section

namespace NonAveraging

variable {d : ℕ} {A B : Finset ℕ} {x : ℕ → Fin d → ℝ} {s D : ℝ}

/-- Append a final coordinate of one to a point of real affine space. -/
@[expose] public def hom (v : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.snoc v 1

/-- The matrix of homogeneous columns of the points indexed by the ordered tuple `t`. -/
@[expose] public def frame (x : ℕ → Fin d → ℝ) (t : Fin (d + 1) → ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := of fun i j ↦ hom (x (t j)) i

/-- No point indexed by `A` averages a nonempty subset of the other indexed points. -/
@[expose] public def Free (A : Finset ℕ) (x : ℕ → Fin d → ℝ) : Prop :=
  ∀ a ∈ A, ∀ S ⊆ A.erase a, S.Nonempty → ∑ b ∈ S, (x b - x a) ≠ 0

/-- A non-averaging configuration with a nonsingular frame, positive scale `s`, and all
homogeneous frame determinants integral and bounded in absolute value by `D` after scaling. -/
public structure Regular (A : Finset ℕ) (x : ℕ → Fin d → ℝ) (s D : ℝ) : Prop where
  free : Free A x
  pos : 0 < s
  full : ∃ t, (∀ i, t i ∈ A) ∧ (frame x t).det ≠ 0
  integral : ∀ t, (∀ i, t i ∈ A) → ∃ z : ℤ, s * (frame x t).det = z
  bound : ∀ t, (∀ i, t i ∈ A) → |s * (frame x t).det| ≤ D

/-- The bound on integral scaled determinants of a regular configuration is at least one. -/
public lemma Regular.one_le (h : Regular A x s D) : 1 ≤ D := by
  obtain ⟨t, ht, hd⟩ := h.full
  obtain ⟨z, hz⟩ := h.integral t ht
  have hn : z ≠ 0 := fun he ↦ (mul_ne_zero h.pos.ne' hd) (by simp [hz, he])
  refine le_trans ?_ (h.bound t ht)
  rw [hz]
  exact_mod_cast Int.one_le_abs hn

/-- The unit complex number associated to a height measured in turns. -/
public abbrev phase (u : ℝ) : ℂ := Real.fourierChar u

private lemma phase_eq (u : ℝ) : phase u = Complex.exp (u * (2 * Real.pi * Complex.I)) := by
  rw [phase, Real.fourierChar_apply]
  push_cast
  congr 1
  ring

private lemma phase_integral {n : ℕ} {G : Type} [AddCommGroup G] (χ : AddChar G ℂ)
    (c : Fin n → ℤ) (g : Fin n → G) (u : Fin n → ℝ)
    (hu : ∀ i, phase (u i) = χ (g i)) (h : ∑ i, c i • g i = 0) :
    ∃ z : ℤ, ∑ i, (c i : ℝ) * u i = z := by
  have hf (S : Finset (Fin n)) : phase (∑ i ∈ S, (c i : ℝ) * u i) = χ (∑ i ∈ S, c i • g i) := by
    induction S using Finset.induction_on with
    | empty => simp [phase_eq, AddChar.map_zero_eq_one]
    | @insert a T ha ih =>
      rw [sum_insert ha, sum_insert ha, AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow,
        ← ih, ← hu]
      simp only [phase_eq, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
        add_mul, mul_assoc, Complex.exp_add, Complex.exp_int_mul]
  have he := hf univ
  rw [h, AddChar.map_zero_eq_one, phase_eq, Complex.exp_eq_one_iff] at he
  obtain ⟨z, hz⟩ := he
  refine ⟨z, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hz

/-- Prepend the real height `u a` to each point `x a`. -/
@[expose] public def lift (x : ℕ → Fin d → ℝ) (u : ℕ → ℝ) (a : ℕ) : Fin (d + 1) → ℝ :=
  Fin.cons (u a) (x a)

private lemma expand (x : ℕ → Fin d → ℝ) (u : ℕ → ℝ) (s : ℝ) (t : Fin (d + 2) → ℕ) :
    s * (frame (lift x u) t).det =
      ∑ i : Fin (d + 2), ((-1 : ℝ) ^ i.val * (s * (frame x (t ∘ i.succAbove)).det)) * u (t i) := by
  rw [Matrix.det_succ_row_zero, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have he (j : Fin (d + 2)) : hom (lift x u (t j)) = Fin.cons (u (t j)) (hom (x (t j))) :=
    (Fin.cons_snoc_eq_snoc_cons _ _ _).symm
  have hs : (frame (lift x u) t).submatrix Fin.succ i.succAbove =
      frame x (t ∘ i.succAbove) := by
    ext j k
    simp only [frame, submatrix_apply, of_apply, he, Fin.cons_succ, Function.comp_apply]
  have hz : frame (lift x u) t 0 i = u (t i) := by
    simp only [frame, of_apply, he, Fin.cons_zero]
  rw [hs, hz]
  ring

private lemma along_frame (x : ℕ → Fin d → ℝ) {u : ℕ → ℝ} (a : ℕ)
    (t : Fin (d + 1) → ℕ) (ht : ∀ i, u (t i) = 0) :
    (frame (lift x u) (Fin.cons a t)).det = (frame x t).det * u a := by
  have he : (Fin.cons a t : Fin (d + 2) → ℕ) ∘ (0 : Fin (d + 2)).succAbove = t := by
    funext i
    simp
  simpa only [one_mul, Fin.sum_univ_succ, Fin.val_zero, pow_zero, he, Fin.cons_zero,
    Fin.cons_succ, ht, mul_zero, sum_const_zero, add_zero] using expand x u 1 (Fin.cons a t)

private lemma cofactor_relation (x : ℕ → Fin d → ℝ) (t : Fin (d + 2) → ℕ)
    (s : ℝ) (c : Fin (d + 2) → ℤ)
    (hc : ∀ i, (-1 : ℝ) ^ i.val * (s * (frame x (t ∘ i.succAbove)).det) = c i) :
    ∑ i, c i • x (t i) = 0 := by
  funext j
  let v (a : ℕ) := x a j
  have he (a : ℕ) : hom (lift x v a) = Fin.cons (v a) (hom (x a)) :=
    (Fin.cons_snoc_eq_snoc_cons _ _ _).symm
  have hd : (frame (lift x v) t).det = 0 := by
    refine det_zero_of_row_eq (Fin.succ_ne_zero j.castSucc).symm ?_
    funext i
    simp only [frame, of_apply, he, Fin.cons_zero, Fin.cons_succ]
    exact (Fin.snoc_castSucc (α := fun _ ↦ ℝ) 1 (x (t i)) j).symm
  have e := expand x v s t
  rw [hd, mul_zero] at e
  rw [Finset.sum_apply]
  simpa only [Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, hc, v] using e.symm

variable {u : ℕ → ℝ} {G : Type} [AddCommGroup G]

private lemma lift_integral (h : Regular A x s D) (χ : AddChar G ℂ) (g : ℕ → G)
    (hu : ∀ a ∈ A, phase (u a) = χ (g a))
    (hg : ∀ (t : Fin (d + 2) → ℕ), (∀ i, t i ∈ A) → ∀ c : Fin (d + 2) → ℤ,
      ∑ i, c i • x (t i) = 0 → ∑ i, c i • g (t i) = 0)
    (t : Fin (d + 2) → ℕ) (ht : ∀ i, t i ∈ A) :
    ∃ z : ℤ, s * (frame (lift x u) t).det = z := by
  have hc (i : Fin (d + 2)) : ∃ z : ℤ,
      (-1 : ℝ) ^ i.val * (s * (frame x (t ∘ i.succAbove)).det) = z := by
    obtain ⟨z, hz⟩ := h.integral (t ∘ i.succAbove) fun k ↦ ht _
    exact ⟨(-1) ^ i.val * z, by rw [hz]; push_cast; rfl⟩
  choose c hc using hc
  rw [expand]
  simp_rw [hc]
  exact phase_integral χ c (g ∘ t) (u ∘ t) (fun i ↦ hu _ (ht i))
    (hg t ht c (cofactor_relation x t s c hc))

private lemma zero_height (h : Regular A x s D) (hB : B ⊆ A)
    (hf : ∃ t, (∀ i, t i ∈ B) ∧ (frame x t).det ≠ 0)
    (hz : ∀ b ∈ B, u b = 0) (ha : ∃ a ∈ A, phase (u a) ≠ 1)
    (hi : ∀ t, (∀ i, t i ∈ A) → ∃ z : ℤ, s * (frame (lift x u) t).det = z) :
    ∃ r : ℕ, 2 ≤ r ∧ Regular B x (s / r) (D / 2) := by
  obtain ⟨a, ha, hn⟩ := ha
  let v : AddCircle (1 : ℝ) := u a
  let r := addOrderOf v
  have hne : v ≠ 0 := by
    intro he
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
    apply hn
    rw [phase_eq, Complex.exp_eq_one_iff]
    exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_one, Complex.ofReal_intCast]⟩
  have hdvd (t : Fin (d + 1) → ℕ) (ht : ∀ i, t i ∈ B) :
      ∃ z : ℤ, s * (frame x t).det = (r : ℝ) * z := by
    obtain ⟨z, he⟩ := h.integral t fun i ↦ hB (ht i)
    have ht' : ∀ i, (Fin.cons a t : Fin (d + 2) → ℕ) i ∈ A := by
      intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ j => simpa using hB (ht j)
    obtain ⟨k, hk⟩ := hi (Fin.cons a t) ht'
    rw [along_frame x a t (fun i ↦ hz _ (ht i)), ← mul_assoc, he] at hk
    have hr : (r : ℤ) ∣ z := by
      apply (addOrderOf_dvd_iff_zsmul_eq_zero (x := v)).mpr
      rw [show v = (↑(u a) : AddCircle (1 : ℝ)) from rfl, ← AddCircle.coe_zsmul,
        AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩
    obtain ⟨y, hy⟩ := hr
    exact ⟨y, by rw [he, hy]; push_cast; rfl⟩
  have hr : 2 ≤ r := by
    have h1 : r ≠ 1 := mt AddMonoid.addOrderOf_eq_one_iff.mp hne
    have h0 : r ≠ 0 := by
      obtain ⟨t, ht, hd⟩ := hf
      obtain ⟨z, hz'⟩ := hdvd t ht
      exact fun he ↦ (mul_ne_zero h.pos.ne' hd) (by simp [hz', he])
    omega
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r : ℝ) := by linarith
  refine ⟨r, hr, ?_, div_pos h.pos hp, hf, ?_, ?_⟩
  · exact fun b hb S hS ↦ h.free b (hB hb) S (hS.trans (erase_subset_erase _ hB))
  · intro t ht
    obtain ⟨z, he⟩ := hdvd t ht
    refine ⟨z, ?_⟩
    rw [div_mul_eq_mul_div, he, mul_div_cancel_left₀ _ hp.ne']
  · intro t ht
    rw [div_mul_eq_mul_div, abs_div, abs_of_pos hp]
    exact div_le_div₀ (by linarith [h.one_le]) (h.bound t fun i ↦ hB (ht i)) (by norm_num) hr'

private lemma nonzero_height (h : Regular A x s D) (hB : B ⊆ A)
    (hf : ∃ t, (∀ i, t i ∈ B) ∧ (frame x t).det ≠ 0 ∧ ∀ i, u (t i) = 0)
    (ha : ∃ a ∈ B, u a ≠ 0) {w : ℝ} (hw : ∀ b ∈ B, |u b| ≤ w)
    (hi : ∀ t, (∀ i, t i ∈ A) → ∃ z : ℤ, s * (frame (lift x u) t).det = z) :
    Regular B (lift x u) s (((d : ℝ) + 2) * D * w) := by
  obtain ⟨a, ha, hn⟩ := ha
  obtain ⟨t, ht, hd, hz⟩ := hf
  refine ⟨?_, h.pos, ?_, fun f h' ↦ hi f fun i ↦ hB (h' i), ?_⟩
  · intro b hb S hS hne he
    apply h.free b (hB hb) S (hS.trans (erase_subset_erase _ hB)) hne
    funext j
    simpa only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, lift, Fin.cons_succ] using
      congrFun he j.succ
  · refine ⟨Fin.cons a t, ?_, by rw [along_frame x a t hz]; exact mul_ne_zero hd hn⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using ha
    | succ j => simpa using ht j
  · intro f hf
    rw [expand]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (d + 2), D * w := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact mul_le_mul (h.bound _ fun j ↦ hB (hf _)) (hw _ (hf i)) (abs_nonneg _)
          (by linarith [h.one_le])
      _ = _ := by simp [mul_assoc]

/-- Let `x` be regular on `A` at scale `s` with bound `D`. Suppose `g` sends every integral
relation on `d + 2` points to a relation, and `u` gives real phases of a character on `g(A)`
which is nontrivial there. If `B ⊆ A` contains a nonsingular frame with zero heights and all
heights in `B` have absolute value at most `w`, either the lift on `B` is regular at the same
scale with bound `(d + 2) D w`, or division by an integer at least two gives a regular
configuration on `B` with bound `D / 2`. -/
public theorem character_step (h : Regular A x s D) (hB : B ⊆ A)
    (χ : AddChar G ℂ) (g : ℕ → G) (hu : ∀ a ∈ A, phase (u a) = χ (g a))
    (hg : ∀ (t : Fin (d + 2) → ℕ), (∀ i, t i ∈ A) → ∀ c : Fin (d + 2) → ℤ,
      ∑ i, c i • x (t i) = 0 → ∑ i, c i • g (t i) = 0)
    (ha : ∃ a ∈ A, χ (g a) ≠ 1)
    (hf : ∃ t, (∀ i, t i ∈ B) ∧ (frame x t).det ≠ 0 ∧ ∀ i, u (t i) = 0)
    {w : ℝ} (hw : ∀ b ∈ B, |u b| ≤ w) :
    Regular B (lift x u) s (((d : ℝ) + 2) * D * w) ∨
      ∃ r : ℕ, 2 ≤ r ∧ Regular B x (s / r) (D / 2) := by
  have hi := lift_integral h χ g hu hg
  by_cases hn : ∃ b ∈ B, u b ≠ 0
  · exact .inl (nonzero_height h hB hf hn hw hi)
  push Not at hn
  obtain ⟨a, ha, hχ⟩ := ha
  obtain ⟨t, ht, hd, -⟩ := hf
  exact .inr (zero_height h hB ⟨t, ht, hd⟩ hn ⟨a, ha, by rwa [hu a ha]⟩ hi)

end NonAveraging
