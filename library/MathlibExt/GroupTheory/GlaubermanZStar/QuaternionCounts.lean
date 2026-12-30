/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionEightSection
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Degree congruences from restriction to the quaternion group

Pair a restricted character with the faithful plane representation and with the trivial
representation. When the six elements of order four have the same value, these two
multiplicities determine the required congruences on the degree and involution trace.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open QuaternionGroup Representation

private abbrev Q := QuaternionGroup 2
private abbrev M := Matrix (Fin 2) (Fin 2) GaussianInt

private def root (i : ZMod 4) : GaussianInt :=
  if i = 0 then 1 else if i = 1 then ⟨0, 1⟩ else if i = 2 then -1 else ⟨0, -1⟩

private def spinFn : Q → M
  | a i => Matrix.of fun j k ↦ if j ≠ k then 0 else if j = 0 then root i else root (-i)
  | xa i => Matrix.of fun j k ↦ if j = k then 0 else if j = 0 then -root (-i) else root i

private def spinHom : Q →* M where
  toFun := spinFn
  map_one' := by decide
  map_mul' := by decide

private noncomputable def spin : Representation ℂ Q (Fin 2 → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (GaussianInt.toComplex.mapMatrix.toMonoidHom.comp spinHom)

private theorem spin_char (x : Q) : spin.character x⁻¹ =
    if x = 1 then 2 else if x = a 2 then -2 else 0 := by
  have h : ∀ y : Q, (spinHom y⁻¹).trace = if y = 1 then 2 else if y = a 2 then -2 else 0 :=
    by decide
  change LinearMap.trace ℂ _ (((spinHom x⁻¹).map GaussianInt.toComplex).toLin') = _
  rw [Matrix.trace_toLin'_eq, ← AddMonoidHom.map_trace, h]
  by_cases h1 : x = 1
  · rw [ite_eq_left h1, ite_eq_left h1, map_ofNat]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : x = a 2
    · rw [ite_eq_left h2, ite_eq_left h2, map_neg, map_ofNat]
    · rw [ite_eq_right h2, ite_eq_right h2, map_zero]

private theorem sum_three (f : Q → ℂ) (d t s : ℂ) (hd : f 1 = d) (ht : f (a 2) = t)
    (hs : ∀ x : Q, x ≠ 1 → x ≠ a 2 → f x = s) : ∑ x, f x = d + t + 6 * s := by
  classical
  have hcard : Fintype.card Q = 8 := card
  have he (x : Q) : f x = (if x = 1 then d - s else 0) +
      (if x = a 2 then t - s else 0) + s := by
    have hn : (a 2 : Q) ≠ 1 := by decide
    by_cases hx : x = 1
    · simp [hx, hd, Ne.symm hn]
    by_cases hx' : x = a 2
    · simp [hx', ht, hn]
    · simp [hx, hx', hs x hx hx']
  simp_rw [he, Finset.sum_add_distrib]
  simp [hcard, nsmul_eq_mul]
  ring

/-- **Quaternion degree and involution trace.** For a finite-dimensional complex representation
of the quaternion group of order eight write $d,t$ for its degree and central involution
trace. If the six elements of order four all have character value $s$, there are nonnegative
integers $m,k$ with $d-t=4m$ and $d+t+6s=8k$. They are the multiplicities of the faithful
plane and of the trivial representation, respectively.

Source: Restriction calculation using [E. C. Dade, *Character Theory Pertaining to Finite
Simple Groups* (§14, (14.16); §4, (4.20))][dade1971blocknotes]. -/
public theorem quaternion_restriction_counts {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (QuaternionGroup 2) V) (s : ℂ)
    (hs : ∀ x : QuaternionGroup 2, x ≠ 1 → x ≠ a 2 → ρ.character x = s) :
    ∃ m k : ℕ, ρ.character 1 - ρ.character (a 2) = 4 * m ∧
      ρ.character 1 + ρ.character (a 2) + 6 * s = 8 * k := by
  classical
  have hQ : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card, card]
  have hI : Invertible (Nat.card Q : ℂ) := invertibleOfNonzero (NeZero.ne _)
  have h₁ := card_inv_mul_sum_char_mul_char_eq_finrank spin ρ
  have h₂ := card_inv_mul_sum_char_eq_finrank ρ
  have hsum : ∑ x : Q, ρ.character x * spin.character x⁻¹ =
      ρ.character 1 * 2 + ρ.character (a 2) * (-2) + 6 * 0 := by
    apply sum_three
    · simp
    · simp [spin_char, show (a 2 : Q) ≠ 1 by decide]
    · intro x hx hx'
      simp [spin_char, hx, hx']
  rw [hsum, hQ] at h₁
  rw [sum_three _ _ _ _ rfl rfl hs, hQ] at h₂
  refine ⟨Module.finrank ℂ (spin.IntertwiningMap ρ), Module.finrank ℂ ρ.invariants, ?_, ?_⟩
  · linear_combination 4 * h₁
  · linear_combination 8 * h₂

end MathlibExt.GroupTheory.GlaubermanZStar
