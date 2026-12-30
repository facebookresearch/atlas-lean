/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.ZModAddCharSum
public import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomial phases on a sample space

A polynomial is available if a permutation multiplies each summand by its phase,
up to one common scalar of norm one. The permutation need not be unique. We compose
witnesses without imposing a group action on the sample space.
-/

open Polynomial Finset

noncomputable section

namespace VinogradovMeanValue

variable {ι Ω : Type*} {p k n m : ℕ} [Fact p.Prime]

/-- The standard additive character of the integers modulo `p ^ m` for prime `p`. -/
@[expose] public def phase (p : ℕ) [Fact p.Prime] (m : ℕ) (z : ℤ) : ℂ :=
  ZMod.stdAddChar (z : ZMod (p ^ m))

/-- For prime `p`, the character at precision `m` has norm one by `AddChar.norm_apply`. -/
@[simp] public lemma norm_phase (m : ℕ) (z : ℤ) : ‖phase p m z‖ = 1 := by
  exact AddChar.norm_apply _ _

/-- At prime `p`, addition of arguments multiplies the phases of the same precision by
`Int.cast_add` and `AddChar.map_add_eq_mul`. -/
public lemma phase_add (m : ℕ) (x y : ℤ) : phase p m (x + y) = phase p m x * phase p m y := by
  simp only [phase, Int.cast_add, AddChar.map_add_eq_mul]

/-- For prime `p`, a factor of `p ^ a` cancels `a` digits of precision. -/
public lemma phase_scale (a m : ℕ) (x : ℤ) :
    phase p (a + m) ((p : ℤ) ^ a * x) = phase p m x := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [phase, phase, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

/-- Two phases at a prime `p` agree precisely when the difference of their arguments is
zero modulo `p ^ m`, by `ZMod.injective_stdAddChar` and `ZMod.intCast_eq_intCast_iff_dvd_sub`. -/
public lemma phase_eq_iff (m : ℕ) (x y : ℤ) :
    phase p m x = phase p m y ↔ (p : ℤ) ^ m ∣ x - y := by
  rw [phase, phase, ZMod.injective_stdAddChar.eq_iff, ZMod.intCast_eq_intCast_iff_dvd_sub,
    Int.natCast_pow, dvd_sub_comm]

/-- The polynomial phases at precision `m` realized on the labels `t` of `A` by a permutation
of `Ω` multiplying the functions `f` by their phases up to a common unit scalar, for prime `p`. -/
@[expose] public def available (p : ℕ) [Fact p.Prime] (m : ℕ) (t : ι → ℤ) (f : ι → Ω → ℂ)
    (A : Finset ι) : AddSubgroup ℤ[X] where
  carrier := {Q | ∃ σ : Equiv.Perm Ω, ∃ z : ℂ, ‖z‖ = 1 ∧
    ∀ i ∈ A, ∀ w, f i (σ w) = z * phase p m (Q.eval (t i)) * f i w}
  zero_mem' := by
    exact ⟨Equiv.refl Ω, 1, norm_one, by simp [phase]⟩
  add_mem' := by
    rintro Q R ⟨σ, z, hz, hσ⟩ ⟨τ, u, hu, hτ⟩
    refine ⟨τ.trans σ, z * u, by rw [norm_mul, hz, hu, one_mul], fun i hi w ↦ ?_⟩
    rw [Equiv.trans_apply, hσ i hi, hτ i hi, eval_add, phase_add]
    ring
  neg_mem' := by
    rintro Q ⟨σ, z, hz, hσ⟩
    refine ⟨σ.symm, z⁻¹, by rw [norm_inv, hz, inv_one], fun i hi w ↦ ?_⟩
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
    have hp : phase p m (Q.eval (t i)) ≠ 0 := norm_ne_zero_iff.mp (by simp)
    have hw := hσ i hi (σ.symm w)
    rw [Equiv.apply_symm_apply] at hw
    rw [hw, eval_neg, show phase p m (-(Q.eval (t i))) = (phase p m (Q.eval (t i)))⁻¹ by
      simp only [phase, Int.cast_neg, AddChar.map_neg_eq_inv]]
    field_simp

/-- A system of degree `k` and depth `n` at prime `p`: every polynomial of degree at most
`k` over the residue field lifts coefficientwise to an available phase at precision `k * n`
for the labels `t` and summands `f` indexed by `A`. -/
@[expose] public def System (p : ℕ) [Fact p.Prime] (k n : ℕ) (t : ι → ℤ) (f : ι → Ω → ℂ)
    (A : Finset ι) : Prop :=
  ∀ P : (ZMod p)[X], P.natDegree ≤ k →
    ∃ Q ∈ available p (k * n) t f A, Q.map (Int.castRingHom (ZMod p)) = P

variable {t : ι → ℤ} {f : ι → Ω → ℂ} {A B : Finset ι}

/-- At prime `p`, any restriction of a system to fewer indices is a system of the same
degree and depth. -/
public lemma System.mono (h : System p k n t f A) (hB : B ⊆ A) : System p k n t f B := by
  intro P hP
  obtain ⟨Q, ⟨σ, z, hz, hσ⟩, hQ⟩ := h P hP
  exact ⟨Q, ⟨σ, z, hz, fun i hi ↦ hσ i (hB hi)⟩, hQ⟩

/-- At prime `p`, every constant is available at any precision, regardless of the array. -/
public lemma constant_available (z : ℤ) : C z ∈ available p m t f A := by
  refine ⟨Equiv.refl Ω, phase p m (-z), by simp, fun i _ w ↦ ?_⟩
  rw [eval_C, ← phase_add, neg_add_cancel]
  simp [phase]

/-- A phase available at a prime `p` at precision `m` is also available at `n ≤ m`. -/
public lemma available_lower {Q : ℤ[X]} (h : Q ∈ available p m t f A) (hn : n ≤ m) :
    Q ∈ available p n t f A := by
  obtain ⟨σ, z, hz, hσ⟩ := (available p m t f A).zsmul_mem h ((p : ℤ) ^ (m - n))
  refine ⟨σ, z, hz, fun i hi w ↦ ?_⟩
  have hw := hσ i hi w
  rw [Polynomial.smul_eq_C_mul, eval_mul, eval_C] at hw
  have he (x : ℤ) : phase p m ((p : ℤ) ^ (m - n) * x) = phase p n x := by
    simpa only [Nat.sub_add_cancel hn] using phase_scale (p := p) (m - n) n x
  rwa [he] at hw

/-- At prime `p`, to prove the system condition of degree `k` and depth `n`, it suffices
to lift each positive monomial up to degree `k` at precision `k * n`. -/
public theorem system_of_monomials
    (h : ∀ j, 1 ≤ j → j ≤ k → ∃ Q ∈ available p (k * n) t f A,
      Q.map (Int.castRingHom (ZMod p)) = X ^ j) : System p k n t f A := by
  intro P hP
  have H (j : ℕ) (hj : j ∈ range (P.natDegree + 1)) :
      ∃ Q ∈ available p (k * n) t f A, Q.map (Int.castRingHom (ZMod p)) = X ^ j := by
    by_cases h0 : j = 0
    · exact ⟨C 1, constant_available _, by simp [h0]⟩
    exact h j (by omega) ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hP)
  choose! Q hQ hmap using H
  let r (j : ℕ) : ℤ := (P.coeff j).val
  refine ⟨∑ j ∈ range (P.natDegree + 1), r j • Q j,
    AddSubgroup.sum_mem _ (fun j hj ↦ AddSubgroup.zsmul_mem _ (hQ j hj) _), ?_⟩
  rw [Polynomial.map_sum]
  refine Eq.trans ?_ P.as_sum_range_C_mul_X_pow.symm
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, map_C, hmap i hi]
  simp [r]

end VinogradovMeanValue
