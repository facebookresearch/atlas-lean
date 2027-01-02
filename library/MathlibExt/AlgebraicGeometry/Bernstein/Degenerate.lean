/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.Shear
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Measure

/-!
# The degenerate case of the planar Bernstein theorem

When every difference of exponents of one support is parallel to every difference of exponents
of the other, the mixed area vanishes and generic systems have no common zero in the torus.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted
open scoped Pointwise
open MeasureTheory

-- The determinant of two integer vectors of the plane.
private def det2 (x y : Fin 2 → ℤ) : ℤ := x 0 * y 1 - x 1 * y 0

/-- For a nonzero vector `ν` of `ℝ²` and a real number `c`, the line of the points `p` with
`ν_0 p_0 + ν_1 p_1 = c` has Lebesgue measure zero. -/
theorem volume_line (ν : Fin 2 → ℝ) (hν : ν ≠ 0) (c : ℝ) :
    volume {p : Fin 2 → ℝ | ν 0 * p 0 + ν 1 * p 1 = c} = 0 := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ν 0 * p 0 + ν 1 * p 1
      map_add' := fun p q ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r p ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  rcases Set.eq_empty_or_nonempty {p : Fin 2 → ℝ | ν 0 * p 0 + ν 1 * p 1 = c} with h | ⟨p₀, hp₀⟩
  · rw [h, measure_empty]
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro htop
    apply hν
    ext i
    have h0 : f (Pi.single 0 1) = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    have h1 : f (Pi.single 1 1) = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    fin_cases i
    · simpa [f] using h0
    · simpa [f] using h1
  apply measure_mono_null (t := (AffineSubspace.mk' p₀ (LinearMap.ker f) : Set (Fin 2 → ℝ)))
  · intro p hp
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub]
    simp only [Set.mem_ofPred_eq] at hp hp₀
    change (ν 0 * p 0 + ν 1 * p 1) - (ν 0 * p₀ 0 + ν 1 * p₀ 1) = 0
    rw [hp, hp₀, sub_self]
  · apply Measure.addHaar_affineSubspace
    intro htop
    apply hker
    rw [← AffineSubspace.direction_mk' p₀ (LinearMap.ker f), htop, AffineSubspace.direction_top]

-- A Newton polygon whose exponents lie on a line `ν · u = c` lies on that line.
private theorem newtonPolygon_subset_line (S : Finset (Fin 2 → ℤ)) (ν : Fin 2 → ℝ) (c : ℝ)
    (h : ∀ u ∈ S, ν 0 * (u 0 : ℝ) + ν 1 * (u 1 : ℝ) = c) :
    newtonPolygon S ⊆ {p : Fin 2 → ℝ | ν 0 * p 0 + ν 1 * p 1 = c} := by
  apply convexHull_min
  · rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  · let f : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
      { toFun := fun p ↦ ν 0 * p 0 + ν 1 * p 1
        linear :=
          { toFun := fun p ↦ ν 0 * p 0 + ν 1 * p 1
            map_add' := fun p q ↦ by simp only [Pi.add_apply]; ring
            map_smul' := fun r p ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring }
    exact (convex_singleton c).affine_preimage f

-- The common direction of a degenerate pair of supports with two points each.
private theorem exists_common_direction (A B : Finset (Fin 2 → ℤ)) (hd : Degenerate A B)
    {u₁ u₂ v₁ v₂ : Fin 2 → ℤ} (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A) (hu : u₁ ≠ u₂)
    (hv₁ : v₁ ∈ B) (hv₂ : v₂ ∈ B) (hv : v₁ ≠ v₂) :
    ∃ e : Fin 2 → ℤ, e ≠ 0 ∧ (∀ u ∈ A, ∀ u' ∈ A, det2 (u - u') e = 0) ∧
      (∀ v ∈ B, ∀ v' ∈ B, det2 (v - v') e = 0) := by
  refine ⟨v₁ - v₂, sub_ne_zero.mpr hv, fun u hu u' hu' ↦ ?_, fun v hv v' hv' ↦ ?_⟩
  · have := hd u hu u' hu' v₁ hv₁ v₂ hv₂
    simp only [det2, Pi.sub_apply]
    linarith
  · have h1 := hd u₁ hu₁ u₂ hu₂ v hv v' hv'
    have h2 := hd u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂
    have hd0 : u₁ 0 - u₂ 0 ≠ 0 ∨ u₁ 1 - u₂ 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hu
      ext i
      fin_cases i
      · exact sub_eq_zero.mp hcon.1
      · exact sub_eq_zero.mp hcon.2
    simp only [det2, Pi.sub_apply]
    rcases hd0 with h0 | h0
    · apply mul_left_cancel₀ h0
      linear_combination (v 0 - v' 0) * h2 - (v₁ 0 - v₂ 0) * h1
    · apply mul_left_cancel₀ h0
      linear_combination (v 1 - v' 1) * h2 - (v₁ 1 - v₂ 1) * h1

/-- The Newton polygon of a support with a single exponent `v` is the point `v`. -/
theorem newtonPolygon_singleton (v : Fin 2 → ℤ) :
    newtonPolygon {v} = {fun i ↦ (v i : ℝ)} := by
  simp [newtonPolygon, convexHull_singleton]

/-- The mixed area of the Newton polygon of a nonempty support `A` and that of a single exponent `v`
is zero. -/
theorem mixedArea_singleton_right (A : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (v : Fin 2 → ℤ) :
    mixedArea A {v} hA (Finset.singleton_nonempty v) = 0 := by
  rw [mixedArea, newtonPolygon_singleton, Set.add_singleton, Set.image_add_right,
    measure_preimage_add_right, measure_singleton]
  simp

/-- The mixed area of the Newton polygons of two nonempty supports is symmetric in the two
supports. -/
theorem mixedArea_comm (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty) :
    mixedArea A B hA hB = mixedArea B A hB hA := by
  rw [mixedArea, mixedArea, add_comm]
  ring

/-- If every difference of two exponents of a nonempty support `A` is parallel to every difference
of two exponents of a nonempty support `B`, then the mixed area of their Newton polygons is zero. -/
theorem mixedArea_of_degenerate (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty)
    (hB : B.Nonempty) (hd : Degenerate A B) : mixedArea A B hA hB = 0 := by
  by_cases hA1 : ∃ u ∈ A, ∃ u' ∈ A, u ≠ u'
  · by_cases hB1 : ∃ v ∈ B, ∃ v' ∈ B, v ≠ v'
    · obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := hA1
      obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := hB1
      obtain ⟨e, he, hAe, hBe⟩ := exists_common_direction A B hd hu₁ hu₂ hu hv₁ hv₂ hv
      set ν : Fin 2 → ℝ := ![(e 1 : ℝ), -(e 0 : ℝ)]
      have hν : ν ≠ 0 := by
        intro h0
        apply he
        have h0' := congrFun h0 0
        have h1' := congrFun h0 1
        simp [ν] at h0' h1'
        ext i
        fin_cases i
        · simpa using h1'
        · simpa using h0'
      have hline : ∀ (S : Finset (Fin 2 → ℤ)) (s₀ : Fin 2 → ℤ), s₀ ∈ S →
          (∀ s ∈ S, ∀ s' ∈ S, det2 (s - s') e = 0) →
          ∀ s ∈ S, ν 0 * (s 0 : ℝ) + ν 1 * (s 1 : ℝ) = ν 0 * (s₀ 0 : ℝ) + ν 1 * (s₀ 1 : ℝ) := by
        intro S s₀ hs₀ hS s hs
        have := hS s hs s₀ hs₀
        simp only [det2, Pi.sub_apply] at this
        simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h' : ((s 0 - s₀ 0) * e 1 - (s 1 - s₀ 1) * e 0 : ℤ) = 0 := this
        have h'' : ((s 0 : ℝ) - s₀ 0) * e 1 - ((s 1 : ℝ) - s₀ 1) * e 0 = 0 := by
          exact_mod_cast h'
        linarith
      have hP := newtonPolygon_subset_line A ν _ (hline A u₁ hu₁ hAe)
      have hQ := newtonPolygon_subset_line B ν _ (hline B v₁ hv₁ hBe)
      have hPQ : newtonPolygon A + newtonPolygon B ⊆ {p : Fin 2 → ℝ | ν 0 * p 0 + ν 1 * p 1 =
          (ν 0 * (u₁ 0 : ℝ) + ν 1 * (u₁ 1 : ℝ)) + (ν 0 * (v₁ 0 : ℝ) + ν 1 * (v₁ 1 : ℝ))} := by
        rintro _ ⟨p, hp, q, hq, rfl⟩
        have h1 := hP hp
        have h2 := hQ hq
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at h1 h2 ⊢
        linarith
      rw [mixedArea, measure_mono_null hPQ (volume_line ν hν _),
        measure_mono_null hP (volume_line ν hν _), measure_mono_null hQ (volume_line ν hν _)]
      simp
    · push Not at hB1
      obtain ⟨v, hv⟩ := id hB
      have : B = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun v' hv' ↦ hB1 v' hv' v hv⟩
      subst this
      exact mixedArea_singleton_right A hA v
  · push Not at hA1
    obtain ⟨u, hu⟩ := id hA
    have : A = {u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun u' hu' ↦ hA1 u' hu' u hu⟩
    subst this
    rw [mixedArea_comm]
    exact mixedArea_singleton_right B hB u

-- A primitive integer vector along a nonzero one, with a Bézout relation.
private theorem exists_primitive (e : Fin 2 → ℤ) (he : e ≠ 0) :
    ∃ w : Fin 2 → ℤ, ∃ s t : ℤ, s * w 0 + t * w 1 = 1 ∧ ∀ x : Fin 2 → ℤ, det2 x e = 0 →
      x = (s * x 0 + t * x 1) • w := by
  have hbez : ((Int.gcd (e 0) (e 1) : ℕ) : ℤ) =
      e 0 * Int.gcdA (e 0) (e 1) + e 1 * Int.gcdB (e 0) (e 1) := Int.gcd_eq_gcd_ab (e 0) (e 1)
  obtain ⟨a0, ha0⟩ : ((Int.gcd (e 0) (e 1) : ℕ) : ℤ) ∣ e 0 := Int.gcd_dvd_left _ _
  obtain ⟨a1, ha1⟩ : ((Int.gcd (e 0) (e 1) : ℕ) : ℤ) ∣ e 1 := Int.gcd_dvd_right _ _
  generalize Int.gcdA (e 0) (e 1) = sA at hbez
  generalize Int.gcdB (e 0) (e 1) = sB at hbez
  generalize ((Int.gcd (e 0) (e 1) : ℕ) : ℤ) = g at hbez ha0 ha1
  have hg : g ≠ 0 := by
    rintro rfl
    apply he
    ext i
    fin_cases i
    · simpa using ha0
    · simpa using ha1
  have hb : sA * a0 + sB * a1 = 1 := by
    apply mul_left_cancel₀ hg
    linear_combination -hbez - sA * ha0 - sB * ha1
  refine ⟨![a0, a1], sA, sB, by simpa using hb, ?_⟩
  intro x hx
  simp only [det2] at hx
  rw [ha0, ha1] at hx
  have hx' : x 0 * a1 = x 1 * a0 := by
    apply mul_left_cancel₀ hg
    linear_combination hx
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    linear_combination (-x 0) * hb + sB * hx'
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    linear_combination (-x 1) * hb - sA * hx'

-- A monomial at a point of a line through `x₀` with direction `w`.
private theorem monomial_shift (z : ℂˣ × ℂˣ) (x₀ w : Fin 2 → ℤ) (n : ℤ) :
    z.1 ^ (x₀ + n • w) 0 * z.2 ^ (x₀ + n • w) 1 =
      (z.1 ^ x₀ 0 * z.2 ^ x₀ 1) * (z.1 ^ w 0 * z.2 ^ w 1) ^ n := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zpow_add, mul_zpow, ← zpow_mul]
  rw [mul_comm (w 0) n, mul_comm (w 1) n]
  simp only [mul_assoc, mul_left_comm]

/-- The sparse Laurent polynomial with the single exponent `u` and coefficient `a` takes the value
`a x^{u_0} y^{u_1}` at each point `(x, y)` of the torus `(ℂ^*)²`. -/
theorem sparseEval_singleton (u : Fin 2 → ℤ) (a : ({u} : Finset (Fin 2 → ℤ)) → ℂ)
    (z : ℂˣ × ℂˣ) :
    sparseEval {u} a z =
      a ⟨u, Finset.mem_singleton_self u⟩ * ((z.1 ^ u 0 * z.2 ^ u 1 : ℂˣ) : ℂ) := by
  rw [sparseEval, Fintype.sum_eq_single ⟨u, Finset.mem_singleton_self u⟩]
  intro x hx
  exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx

-- A sparse Laurent polynomial whose exponents lie on a line `x₀ + ℤ w` is a monomial times a
-- Laurent polynomial in `z^w`.
private theorem sparseEval_line (S : Finset (Fin 2 → ℤ)) (x₀ w : Fin 2 → ℤ) (n : S → ℤ)
    (hn : ∀ x : S, (x : Fin 2 → ℤ) = x₀ + n x • w) (coef : S → ℂ) (z : ℂˣ × ℂˣ) :
    sparseEval S coef z = ((z.1 ^ x₀ 0 * z.2 ^ x₀ 1 : ℂˣ) : ℂ) *
      ∑ x : S, coef x * (((z.1 ^ w 0 * z.2 ^ w 1) ^ n x : ℂˣ) : ℂ) := by
  rw [sparseEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hn x, monomial_shift]
  push_cast
  ring

-- Clearing the denominator of a Laurent polynomial in one variable, on a line of exponents.
private theorem sum_eq_neg_of_line {S : Finset (Fin 2 → ℤ)} (n : S → ℤ) (x₀ : S) (hn0 : n x₀ = 0)
    (K : ℕ) (hK : ∀ x, 0 ≤ n x + K) (coef : S → ℂ) (τ : ℂˣ)
    (h : ∑ x : S, coef x * ((τ ^ n x : ℂˣ) : ℂ) = 0) :
    coef x₀ * (τ : ℂ) ^ K = -∑ x ∈ Finset.univ.erase x₀, coef x * (τ : ℂ) ^ (n x + K).toNat := by
  classical
  have hpow : ∀ x, ((τ ^ n x : ℂˣ) : ℂ) * (τ : ℂ) ^ K = (τ : ℂ) ^ (n x + K).toNat := by
    intro x
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (hK x)]
  have h1 : ∑ x : S, coef x * (τ : ℂ) ^ (n x + K).toNat = 0 := by
    calc ∑ x : S, coef x * (τ : ℂ) ^ (n x + K).toNat
        = (∑ x : S, coef x * ((τ ^ n x : ℂˣ) : ℂ)) * (τ : ℂ) ^ K := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_assoc, hpow]
      _ = 0 := by rw [h, zero_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hn0, zero_add, Int.toNat_natCast] at h1
  linear_combination h1

private theorem generic_empty_of_degenerate (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty)
    (hB : B.Nonempty) (hd : Degenerate A B) :
    IsGeneric A B (fun a b ↦ zeroSet A B a b = ∅) := by
  classical
  by_cases hA1 : ∃ u ∈ A, ∃ u' ∈ A, u ≠ u'
  · by_cases hB1 : ∃ v ∈ B, ∃ v' ∈ B, v ≠ v'
    · obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := hA1
      obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := hB1
      obtain ⟨e, he, hAe, hBe⟩ := exists_common_direction A B hd hu₁ hu₂ hu hv₁ hv₂ hv
      obtain ⟨w, s, t, -, hmul⟩ := exists_primitive e he
      let a0 : A := ⟨u₁, hu₁⟩
      let b0 : B := ⟨v₁, hv₁⟩
      let c : A → ℤ := fun u ↦ s * ((u : Fin 2 → ℤ) 0 - u₁ 0) + t * ((u : Fin 2 → ℤ) 1 - u₁ 1)
      let d : B → ℤ := fun v ↦ s * ((v : Fin 2 → ℤ) 0 - v₁ 0) + t * ((v : Fin 2 → ℤ) 1 - v₁ 1)
      have hc : ∀ u : A, (u : Fin 2 → ℤ) = u₁ + c u • w := fun u ↦ by
        have := hmul ((u : Fin 2 → ℤ) - u₁) (hAe u u.2 u₁ hu₁)
        simp only [Pi.sub_apply] at this
        rw [← this]
        abel
      have hd' : ∀ v : B, (v : Fin 2 → ℤ) = v₁ + d v • w := fun v ↦ by
        have := hmul ((v : Fin 2 → ℤ) - v₁) (hBe v v.2 v₁ hv₁)
        simp only [Pi.sub_apply] at this
        rw [← this]
        abel
      have hc0 : c a0 = 0 := by simp [c, a0]
      have hd0 : d b0 = 0 := by simp [d, b0]
      set K : ℕ := ∑ u : A, (c u).natAbs + ∑ v : B, (d v).natAbs
      have hcK : ∀ u, 0 ≤ c u + K := fun u ↦ by
        have h1 : (c u).natAbs ≤ K := le_trans
          (Finset.single_le_sum (f := fun u ↦ (c u).natAbs) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ u)) (Nat.le_add_right _ _)
        omega
      have hdK : ∀ v, 0 ≤ d v + K := fun v ↦ by
        have h1 : (d v).natAbs ≤ K := le_trans
          (Finset.single_le_sum (f := fun v ↦ (d v).natAbs) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ v)) (Nat.le_add_left _ _)
        omega
      refine isGeneric_of_cover (σ := A ⊕ B) le_rfl (MvPolynomial.X (Sum.inr b0))
        (MvPolynomial.X (Sum.inl a0)) (MvPolynomial.X_ne_zero _) (Sum.elim
          (fun u ↦ if u = a0 then -∑ u' ∈ Finset.univ.erase a0,
              MvPolynomial.X (Sum.inl u') * MvPolynomial.X (Sum.inl a0) ^ (c u' + K).toNat
            else MvPolynomial.X (Sum.inl u) * MvPolynomial.X (Sum.inl a0) ^ K)
          (fun v ↦ if v = b0 then -∑ v' ∈ Finset.univ.erase b0,
              MvPolynomial.X (Sum.inr v') * MvPolynomial.X (Sum.inl a0) ^ (d v' + K).toNat
            else MvPolynomial.X (Sum.inr v) * MvPolynomial.X (Sum.inl a0) ^ K)) K ?_
      intro a b hab
      obtain ⟨z, hza, hzb⟩ := Set.nonempty_iff_ne_empty.mpr hab
      set τ : ℂˣ := z.1 ^ w 0 * z.2 ^ w 1
      let wpt : A ⊕ B → ℂ := Sum.elim (fun u ↦ if u = a0 then (τ : ℂ) else a u)
        (fun v ↦ if v = b0 then 0 else b v)
      have hsa : ∑ u : A, a u * ((τ ^ c u : ℂˣ) : ℂ) = 0 := by
        rw [sparseEval_line A u₁ w c hc a z] at hza
        exact (mul_eq_zero.mp hza).resolve_left (Units.ne_zero _)
      have hsb : ∑ v : B, b v * ((τ ^ d v : ℂˣ) : ℂ) = 0 := by
        rw [sparseEval_line B v₁ w d hd' b z] at hzb
        exact (mul_eq_zero.mp hzb).resolve_left (Units.ne_zero _)
      have hsa' := sum_eq_neg_of_line c a0 hc0 K hcK a τ hsa
      have hsb' := sum_eq_neg_of_line d b0 hd0 K hdK b τ hsb
      refine ⟨wpt, by simp [wpt, b0], by simp [wpt, a0], ?_⟩
      have hXa : MvPolynomial.eval wpt (MvPolynomial.X (Sum.inl a0)) = (τ : ℂ) := by simp [wpt]
      rintro (u | v)
      · by_cases hu0 : u = a0
        · subst hu0
          simp only [Sum.elim_inl, ↓reduceIte, map_neg, map_sum, map_mul, map_pow, hXa]
          rw [hsa']
          congr 1
          refine Finset.sum_congr rfl fun u' hu' ↦ ?_
          rw [MvPolynomial.eval_X]
          simp [wpt, Finset.ne_of_mem_erase hu']
        · simp [wpt, hu0, hXa]
      · by_cases hv0 : v = b0
        · subst hv0
          simp only [Sum.elim_inr, ↓reduceIte, map_neg, map_sum, map_mul, map_pow, hXa]
          rw [hsb']
          congr 1
          refine Finset.sum_congr rfl fun v' hv' ↦ ?_
          rw [MvPolynomial.eval_X]
          simp [wpt, Finset.ne_of_mem_erase hv']
        · simp [wpt, hv0, hXa]
    · push Not at hB1
      obtain ⟨v, hv⟩ := id hB
      have hBv : B = {v} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun v' hv' ↦ hB1 v' hv' v hv⟩
      subst hBv
      refine ⟨MvPolynomial.X (Sum.inr ⟨v, Finset.mem_singleton_self v⟩), MvPolynomial.X_ne_zero _,
        fun a b hab ↦ ?_⟩
      rw [MvPolynomial.eval_X, Sum.elim_inr] at hab
      ext z
      simp only [zeroSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h
      rw [sparseEval_singleton] at h
      exact mul_ne_zero hab (Units.ne_zero _) h
  · push Not at hA1
    obtain ⟨u, hu⟩ := id hA
    have hAu : A = {u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun u' hu' ↦ hA1 u' hu' u hu⟩
    subst hAu
    refine ⟨MvPolynomial.X (Sum.inl ⟨u, Finset.mem_singleton_self u⟩), MvPolynomial.X_ne_zero _,
      fun a b hab ↦ ?_⟩
    rw [MvPolynomial.eval_X, Sum.elim_inl] at hab
    ext z
    simp only [zeroSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h
    rw [sparseEval_singleton] at h
    exact absurd h (mul_ne_zero hab (Units.ne_zero _))

/-- **Bernstein's theorem for degenerate supports.** If every difference of two exponents of a
nonempty support `A` is parallel to every difference of two exponents of a nonempty support `B`,
then the conclusion of Bernstein's theorem in the plane holds for `A` and `B`. -/
theorem statement_of_degenerate (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty)
    (hB : B.Nonempty) (hd : Degenerate A B) : Statement A B hA hB := by
  refine (generic_empty_of_degenerate A B hA hB hd).mono fun a b h ↦ ?_
  rw [h, mixedArea_of_degenerate A B hA hB hd]
  simp

end MathlibExt.AlgebraicGeometry.Bernstein
