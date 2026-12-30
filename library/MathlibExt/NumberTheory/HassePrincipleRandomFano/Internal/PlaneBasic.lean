/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Module
public import MathlibExt.Geometry.TorusCollapse.Lattice

/-!
# Primitive integer vectors, their Gram determinants and short relations
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes

open RealInnerProductSpace

variable {n : ℕ}

/-- An integer vector as a Euclidean vector. -/
noncomputable abbrev iv (x : Fin (n + 1) → ℤ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  MathlibExt.Geometry.TorusCollapse.shift x

/-- Primitive integer vectors: only units divide every coordinate. -/
def Prim (x : Fin (n + 1) → ℤ) : Prop := ∀ k : ℤ, (∀ i, k ∣ x i) → IsUnit k

/-- The Gram determinant of two vectors. -/
noncomputable def G (p q : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := ⟪p, p⟫ * ⟪q, q⟫ - ⟪p, q⟫ ^ 2

/-- Each coordinate of `iv x` is the corresponding integer coordinate cast to `ℝ`. -/
lemma iv_apply (x : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : iv x i = (x i : ℝ) :=
  MathlibExt.Geometry.TorusCollapse.shift_apply x i

/-- The map `iv` preserves two-term linear combinations with integer coefficients cast to `ℝ`. -/
lemma iv_comb (u w : Fin (n + 1) → ℤ) (a b : ℤ) :
    iv (a • u + b • w) = (a : ℝ) • iv u + (b : ℝ) • iv w := by
  ext i; simp [iv_apply]

/-- The map `iv` carries integer scaling to scaling by the corresponding real number. -/
lemma iv_smul (k : ℤ) (y : Fin (n + 1) → ℤ) : iv (k • y) = (k : ℝ) • iv y := by
  ext i; simp [iv_apply]

/-- The map `iv` preserves addition. -/
lemma iv_add (x y : Fin (n + 1) → ℤ) : iv (x + y) = iv x + iv y :=
  map_add MathlibExt.Geometry.TorusCollapse.shift x y

/-- The map `iv` sends zero to zero. -/
lemma iv_zero : iv (0 : Fin (n + 1) → ℤ) = 0 :=
  map_zero MathlibExt.Geometry.TorusCollapse.shift

/-- An integer vector maps to zero under `iv` exactly when it is zero. -/
lemma iv_eq_zero {x : Fin (n + 1) → ℤ} : iv x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i) h
    simpa [iv_apply] using this
  · rintro rfl; exact iv_zero

/-- The map `iv` from integer vectors to real Euclidean space is injective. -/
lemma iv_injective : Function.Injective (iv (n := n)) :=
  MathlibExt.Geometry.TorusCollapse.shift_injective

/-- The inner product of two embedded integer vectors is the sum of their real coordinate
products. -/
lemma inner_iv (x y : Fin (n + 1) → ℤ) : ⟪iv x, iv y⟫ = ∑ i, (x i : ℝ) * y i := by
  simp [iv_apply, PiLp.inner_apply, mul_comm]

/-- The inner product of two embedded integer vectors is their integer dot product cast to `ℝ`. -/
lemma inner_iv_int (x y : Fin (n + 1) → ℤ) : ⟪iv x, iv y⟫ = ((∑ i, x i * y i : ℤ) : ℝ) := by
  rw [inner_iv]; push_cast; rfl

/-- Taking two real linear combinations of a Euclidean pair multiplies its Gram determinant by the
squared determinant of the coefficient matrix. -/
lemma G_comb (p q : EuclideanSpace ℝ (Fin (n + 1))) (a b c e : ℝ) :
    G (a • p + b • q) (c • p + e • q) = (a * e - b * c) ^ 2 * G p q := by
  simp only [G, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm p q]
  ring

/-- The Gram determinant of two real Euclidean vectors is nonnegative. -/
lemma G_nonneg (p q : EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ G p q := by
  simpa only [G, sq] using sub_nonneg.mpr (real_inner_mul_inner_self_le p q)

private lemma G_le (p q : EuclideanSpace ℝ (Fin (n + 1))) : G p q ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
  simp only [G, real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ⟪p, q⟫]

/-- A vector with vanishing Gram determinant against a nonzero `p` is a multiple of `p`. -/
lemma eq_smul_of_G_eq_zero {p q : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ≠ 0)
    (h : G p q = 0) : q = (⟪p, q⟫ / ⟪p, p⟫) • p := by
  have hpp : 0 < ⟪p, p⟫ := real_inner_self_pos.mpr hp
  set r := q - (⟪p, q⟫ / ⟪p, p⟫) • p
  have hr : ⟪r, r⟫ = 0 := by
    have e : ⟪r, r⟫ = G p q / ⟪p, p⟫ := by
      simp only [r, G, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm p q]
      field_simp; ring
    rw [e, h, zero_div]
  have : r = 0 := inner_self_eq_zero.mp hr
  rw [sub_eq_zero] at this; exact this

/-- A primitive integer vector is nonzero. -/
lemma prim_ne {x : Fin (n + 1) → ℤ} (hx : Prim x) : x ≠ 0 := by
  rintro rfl
  have := hx 0 (fun _ => dvd_refl _)
  simp at this

/-- A primitive vector has a unimodular combination. -/
lemma prim_bezout {y : Fin (n + 1) → ℤ} (hy : Prim y) :
    ∃ u : Fin (n + 1) → ℤ, ∑ i, u i * y i = 1 := by
  have hspan : Ideal.span (Set.range y) = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨p, hp⟩ := (Submodule.IsPrincipal.principal m)
    have hpy : ∀ i, p ∣ y i := fun i => by
      have : y i ∈ m := hle (Ideal.subset_span ⟨i, rfl⟩)
      rw [hp, Submodule.mem_span_singleton] at this
      obtain ⟨a, ha⟩ := this
      exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
    have hu := hy p hpy
    apply hm.ne_top
    rw [hp]
    exact Ideal.span_singleton_eq_top.mpr hu
  have h1 : (1 : ℤ) ∈ Ideal.span (Set.range y) := by rw [hspan]; trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨u, hu⟩ := h1
  exact ⟨u, by simpa [mul_comm] using hu⟩

/-- Every nonzero integer vector `x` in dimension `n + 1` has `n` independent integer relations of
length at most `|x|`. -/
lemma trivial_relations {x : Fin (n + 1) → ℤ} (hx : x ≠ 0) :
    ∃ t : Fin n → Fin (n + 1) → ℤ, LinearIndependent ℝ (fun j => iv (t j)) ∧
      ∀ j, ⟪iv (t j), iv x⟫ = 0 ∧ ‖iv (t j)‖ ≤ ‖iv x‖ := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  set t : Fin n → Fin (n + 1) → ℤ := fun j =>
    x k • Pi.single (k.succAbove j) 1 - x (k.succAbove j) • Pi.single k 1
  have ht : ∀ j i, t j i =
      (if i = k.succAbove j then x k else 0) - (if i = k then x (k.succAbove j) else 0) := by
    intro j i
    simp only [t, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  refine ⟨t, ?_, fun j => ⟨?_, ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v (k.succAbove j₀)) hc
    simp only [PiLp.zero_apply] at this
    rw [show (∑ i, c i • iv (t i)) (k.succAbove j₀) = ∑ i, c i * (t i (k.succAbove j₀) : ℝ) by
      simp [iv_apply]] at this
    simp only [ht] at this
    rw [Finset.sum_eq_single j₀] at this
    · have hne : k.succAbove j₀ ≠ k := Fin.succAbove_ne k j₀
      simp only [ite_eq_right hne, sub_zero] at this
      have hk' : (x k : ℝ) ≠ 0 := by exact_mod_cast hk
      exact (mul_eq_zero.mp (by simpa using this)).resolve_right hk'
    · intro j _ hj
      have h1 : k.succAbove j₀ ≠ k.succAbove j := fun h => hj (Fin.succAbove_right_injective h).symm
      have hne : k.succAbove j₀ ≠ k := Fin.succAbove_ne k j₀
      simp [h1, hne]
    · simp
  · rw [inner_iv_int]
    have : ∑ i, t j i * x i = 0 := by
      simp only [ht, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    rw [this]; simp
  · have hne : k.succAbove j ≠ k := Fin.succAbove_ne k j
    have hsq : ∀ v : Fin (n + 1) → ℤ, ‖iv v‖ ^ 2 = ∑ i, (v i : ℝ) * v i := fun v => by
      rw [← real_inner_self_eq_norm_sq, inner_iv]
    have hsum : ∑ i, (t j i : ℝ) * t j i = (x k : ℝ) ^ 2 + (x (k.succAbove j) : ℝ) ^ 2 := by
      have hpt : ∀ i, (t j i : ℝ) * t j i = (if i = k.succAbove j then (x k : ℝ) ^ 2 else 0) +
          (if i = k then (x (k.succAbove j) : ℝ) ^ 2 else 0) := by
        intro i
        rw [ht]
        by_cases h1 : i = k.succAbove j
        · subst h1; simp [hne]; ring
        · by_cases h2 : i = k
          · subst h2; simp [Ne.symm hne]; ring
          · simp [h1, h2]
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp
    have hle : ∑ i, (t j i : ℝ) * t j i ≤ ∑ i, (x i : ℝ) * x i := by
      rw [hsum]
      have h2 : (x k : ℝ) ^ 2 + (x (k.succAbove j) : ℝ) ^ 2 =
          ∑ i ∈ ({k, k.succAbove j} : Finset (Fin (n + 1))), (x i : ℝ) * x i := by
        rw [Finset.sum_pair (Ne.symm hne)]; ring
      rw [h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_self_nonneg _)
    rw [← hsq, ← hsq] at hle
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp hle

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes
