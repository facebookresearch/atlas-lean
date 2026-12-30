/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.Hahn

/-!
# The lowest exponent of the resultant in `y`

For generic coefficients, the lowest exponent in `x` of the resultant in `y` of two sparse
Laurent polynomials is the combination of left trapezoid sums of their Newton polygons and of
their Minkowski sum.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted
open Polynomial
open scoped Pointwise

section Singles

variable {ι : Type*}

private theorem coeff_sum_single (R : Finset ι) (e : ι → ℚ) (he : Set.InjOn e R) (c : ι → ℂ) {i : ι}
    (hi : i ∈ R) : (∑ j ∈ R, HahnSeries.single (e j) (c j)).coeff (e i) = c i := by
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    rw [HahnSeries.coeff_single]
    split_ifs with h
    · exact absurd (he hj hi h.symm) hji
    · rfl
  · intro h
    exact absurd hi h

private theorem coeff_sum_single_eq_zero (R : Finset ι) (e : ι → ℚ) (c : ι → ℂ) {q : ℚ}
    (hq : ∀ i ∈ R, e i ≠ q) : (∑ j ∈ R, HahnSeries.single (e j) (c j)).coeff q = 0 := by
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [HahnSeries.coeff_single]
  split_ifs with h
  · exact absurd h.symm (hq j hj)
  · rfl

-- A finite sum of singles with distinct exponents and nonzero coefficients is nonzero, of
-- order the least exponent.
private theorem order_sum_single (R : Finset ι) (hR : R.Nonempty) (e : ι → ℚ) (he : Set.InjOn e R)
    (c : ι → ℂ) (hc : ∀ i ∈ R, c i ≠ 0) :
    (∑ j ∈ R, HahnSeries.single (e j) (c j)) ≠ 0 ∧
      (∑ j ∈ R, HahnSeries.single (e j) (c j)).order = R.inf' hR e := by
  set x := ∑ j ∈ R, HahnSeries.single (e j) (c j)
  obtain ⟨i, hi, hie⟩ := Finset.exists_mem_eq_inf' hR e
  have hxi : x.coeff (e i) = c i := coeff_sum_single R e he c hi
  have hx : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (hxi ▸ hc i hi)
  refine ⟨hx, le_antisymm ?_ ?_⟩
  · rw [hie]
    exact HahnSeries.order_le_of_coeff_ne_zero (hxi ▸ hc i hi)
  · by_contra hlt
    push Not at hlt
    have h0 : x.coeff x.order ≠ 0 := fun h ↦ hx (HahnSeries.coeff_order_eq_zero.mp h)
    apply h0
    apply coeff_sum_single_eq_zero
    intro j hj hje
    exact absurd (hje ▸ Finset.inf'_le e hj) (not_le.mpr hlt)

end Singles

section Uniformizer

-- The uniformizer `t` of Hahn series.
private def tUnit : (HahnSeries ℚ ℂ)ˣ :=
  Units.mk0 (HahnSeries.single 1 1) (HahnSeries.single_ne_zero one_ne_zero)

private theorem tUnit_zpow (n : ℤ) :
    ((tUnit ^ n : (HahnSeries ℚ ℂ)ˣ) : HahnSeries ℚ ℂ) = HahnSeries.single (n : ℚ) 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    simp [tUnit, HahnSeries.single_mul_single]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    have hinv : ((tUnit⁻¹ : (HahnSeries ℚ ℂ)ˣ) : HahnSeries ℚ ℂ) = HahnSeries.single (-1) 1 := by
      rw [Units.val_inv_eq_inv_val]
      apply inv_eq_of_mul_eq_one_left
      simp [tUnit, HahnSeries.single_mul_single]
    rw [hinv, HahnSeries.single_mul_single]
    push_cast
    simp [sub_eq_add_neg]

-- Laurent polynomials in `x` as Hahn series in `t = x`.
private def psi0 : LaurentPolynomial ℂ →+* HahnSeries ℚ ℂ :=
  LaurentPolynomial.eval₂ HahnSeries.C tUnit

private theorem psi0_C_mul_T (c : ℂ) (n : ℤ) :
    psi0 (LaurentPolynomial.C c * LaurentPolynomial.T n) = HahnSeries.single (n : ℚ) c := by
  rw [psi0, LaurentPolynomial.eval₂_C_mul_T, tUnit_zpow, HahnSeries.C_apply,
    HahnSeries.single_mul_single]
  simp

private theorem coeff_psi0_int (p : LaurentPolynomial ℂ) (n : ℤ) :
    (psi0 p).coeff (n : ℚ) = p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T m a =>
    rw [psi0_C_mul_T, HahnSeries.coeff_single, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : n = m
    · subst h
      simp
    · have h1 : ¬ ((n : ℚ) = (m : ℚ)) := by exact_mod_cast h
      simp only [h1, Ne.symm h, ↓reduceIte]

private theorem coeff_psi0_eq_zero (p : LaurentPolynomial ℂ) {q : ℚ} (hq : ∀ n : ℤ, (n : ℚ) ≠ q) :
    (psi0 p).coeff q = 0 := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq' => simp [hp, hq']
  | C_mul_T m a =>
    rw [psi0_C_mul_T, HahnSeries.coeff_single]
    simp only [(hq m).symm, ↓reduceIte]

-- The order of a nonzero Laurent polynomial, seen as a Hahn series, is its lowest exponent.
private theorem order_psi0 {p : LaurentPolynomial ℂ} (hp : p ≠ 0) :
    psi0 p ≠ 0 ∧ (psi0 p).order = (lowExp p : ℚ) := by
  have hne : p.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    apply hp
    ext n
    simp [h]
  have hlow : lowExp p = p.coeff.support.min' hne := by simp [lowExp, hne]
  have hc : p.coeff (lowExp p) ≠ 0 := by
    rw [hlow]
    exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
  have hx : (psi0 p).coeff (lowExp p : ℚ) ≠ 0 := by rwa [coeff_psi0_int]
  have hx0 : psi0 p ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hx
  refine ⟨hx0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hx) ?_⟩
  have h0 : (psi0 p).coeff (psi0 p).order ≠ 0 := fun h ↦ hx0 (HahnSeries.coeff_order_eq_zero.mp h)
  by_cases hint : ∃ n : ℤ, (n : ℚ) = (psi0 p).order
  · obtain ⟨n, hn⟩ := hint
    rw [← hn, coeff_psi0_int] at h0
    rw [← hn, Int.cast_le, hlow]
    exact Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr h0)
  · push Not at hint
    exact absurd (coeff_psi0_eq_zero p hint) h0

end Uniformizer

section YPoly

variable {A : Finset (Fin 2 → ℤ)} (hA : A.Nonempty)

/-- The row `u_1 - lo A` of an exponent `u` of a nonempty support `A`, as a natural number: its
height counted from the lowest height. -/
def rowIdx (A : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (u : A) : ℕ :=
  ((u : Fin 2 → ℤ) 1 - lo A hA).toNat

/-- The set of the exponents of a nonempty support `A` in row `j`, that is, at height `lo A + j`. -/
def row (A : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (j : ℕ) : Finset A :=
  Finset.univ.filter fun u : A ↦ rowIdx A hA u = j

/-- The row of an exponent `u` of a nonempty support `A`, as an integer, is `u_1 - lo A`. -/
theorem rowIdx_cast (u : A) : (rowIdx A hA u : ℤ) = (u : Fin 2 → ℤ) 1 - lo A hA :=
  Int.toNat_of_nonneg (by linarith [lo_le hA u.2])

private theorem rowIdx_le (u : A) : rowIdx A hA u ≤ hgt A hA := by
  have h1 := rowIdx_cast hA u
  have h2 := hgt_cast hA
  have h3 := le_hi hA u.2
  omega

/-- An exponent of a nonempty support `A` lies in the row `hgt A` if and only if its height is the
highest height `hi A`. -/
theorem rowIdx_eq_hgt_iff (u : A) : rowIdx A hA u = hgt A hA ↔ (u : Fin 2 → ℤ) 1 = hi A hA := by
  have h1 := rowIdx_cast hA u
  have h2 := hgt_cast hA
  omega

/-- An exponent of a nonempty support `A` lies in the row `0` if and only if its height is the
lowest height `lo A`. -/
theorem rowIdx_eq_zero_iff (u : A) : rowIdx A hA u = 0 ↔ (u : Fin 2 → ℤ) 1 = lo A hA := by
  have h1 := rowIdx_cast hA u
  have h2 := lo_le hA u.2
  omega

private theorem injOn_row (j : ℕ) :
    Set.InjOn (fun u : A ↦ (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ)) (row A hA j) := by
  intro u hu v hv h
  simp only [row, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
  simp only at h
  have h0 : (u : Fin 2 → ℤ) 0 = (v : Fin 2 → ℤ) 0 := by exact_mod_cast h
  have h1 : (u : Fin 2 → ℤ) 1 = (v : Fin 2 → ℤ) 1 := by
    have := rowIdx_cast hA u
    have := rowIdx_cast hA v
    omega
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1

-- The polynomial in `y` over Hahn series in `t = x`.
private def gK (A : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (a : A → ℂ) : (HahnSeries ℚ ℂ)[X] :=
  (ypoly A hA a).map psi0

private theorem coeff_gK (a : A → ℂ) (j : ℕ) : (gK A hA a).coeff j =
    ∑ u ∈ row A hA j, HahnSeries.single (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) (a u) := by
  have hsum : ∀ (s : Finset A) (f : A → (LaurentPolynomial ℂ)[X]),
      (∑ u ∈ s, f u).coeff j = ∑ u ∈ s, (f u).coeff j := fun s f ↦
    map_sum (Polynomial.lcoeff (LaurentPolynomial ℂ) j) f s
  rw [gK, coeff_map, ypoly, hsum, map_sum, row, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [coeff_monomial, Finsupp.single_apply]
  by_cases h : rowIdx A hA u = j
  · have h' : ((u : Fin 2 → ℤ) 1 - lo A hA).toNat = j := h
    simp only [h', h, ↓reduceIte]
    exact psi0_C_mul_T _ _
  · have h' : ¬ ((u : Fin 2 → ℤ) 1 - lo A hA).toNat = j := h
    simp only [h', h, ↓reduceIte, map_zero]

private theorem row_nonempty_hgt : (row A hA (hgt A hA)).Nonempty := by
  obtain ⟨u, hu, h⟩ := exists_mem_hi hA
  exact ⟨⟨u, hu⟩, by simp [row, rowIdx_eq_hgt_iff, h]⟩

private theorem row_nonempty_zero : (row A hA 0).Nonempty := by
  obtain ⟨u, hu, h⟩ := exists_mem_lo hA
  exact ⟨⟨u, hu⟩, by simp [row, rowIdx_eq_zero_iff, h]⟩

/-- A nonempty support `A` has no exponent in the rows `j > hgt A`. -/
theorem row_eq_empty {j : ℕ} (hj : hgt A hA < j) : row A hA j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  simp only [row, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have := rowIdx_le hA u
  omega

variable {a : A → ℂ}

private theorem coeff_gK_ne_zero (ha : ∀ u, a u ≠ 0) {j : ℕ} (hj : (row A hA j).Nonempty) :
    (gK A hA a).coeff j ≠ 0 ∧ ((gK A hA a).coeff j).order =
      (row A hA j).inf' hj (fun u : A ↦ (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ)) := by
  rw [coeff_gK]
  exact order_sum_single _ hj _ (injOn_row hA j) a fun u _ ↦ ha u

private theorem natDegree_gK (ha : ∀ u, a u ≠ 0) : (gK A hA a).natDegree = hgt A hA := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_gK, row_eq_empty hA (by exact_mod_cast hm), Finset.sum_empty]
  · exact (coeff_gK_ne_zero hA ha (row_nonempty_hgt hA)).1

private theorem gK_ne_zero (ha : ∀ u, a u ≠ 0) : gK A hA a ≠ 0 := by
  intro h
  have := (coeff_gK_ne_zero hA ha (row_nonempty_hgt hA)).1
  rw [h, coeff_zero] at this
  exact this rfl

private theorem coeff_zero_gK_ne_zero (ha : ∀ u, a u ≠ 0) : (gK A hA a).coeff 0 ≠ 0 :=
  (coeff_gK_ne_zero hA ha (row_nonempty_zero hA)).1

private theorem order_leadingCoeff_gK (ha : ∀ u, a u ≠ 0) :
    (((gK A hA a).leadingCoeff.order : ℚ) : ℝ) = topMin A hA := by
  rw [leadingCoeff, natDegree_gK hA ha, (coeff_gK_ne_zero hA ha (row_nonempty_hgt hA)).2]
  apply le_antisymm
  · obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_eq_inf' (s := A.filter fun u ↦ u 1 = hi A hA)
      (by obtain ⟨u, hu, h⟩ := exists_mem_hi hA; exact ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩)
      (fun u : Fin 2 → ℤ ↦ (u 0 : ℝ))
    rw [Finset.mem_filter] at hv
    unfold topMin
    rw [hv']
    have : (⟨v, hv.1⟩ : A) ∈ row A hA (hgt A hA) := by
      simp [row, rowIdx_eq_hgt_iff, hv.2]
    have h := Finset.inf'_le (fun u : A ↦ (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ)) this
    exact_mod_cast h
  · obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_eq_inf' (row_nonempty_hgt hA)
      (fun u : A ↦ (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ))
    rw [hu']
    simp only [row, Finset.mem_filter, Finset.mem_univ, true_and, rowIdx_eq_hgt_iff] at hu
    have h := Finset.inf'_le (s := A.filter fun u ↦ u 1 = hi A hA) (fun u : Fin 2 → ℤ ↦ (u 0 : ℝ))
      (Finset.mem_filter.mpr ⟨u.2, hu⟩)
    unfold topMin
    push_cast
    exact h

-- The Gauss norm of the polynomial in `y`.
private theorem gaussNorm_gK (ha : ∀ u, a u ≠ 0) (γ : ℝ) :
    (gK A hA a).gaussNorm hahnAbs (Real.exp (-γ)) = Real.exp (-phi A hA γ) := by
  apply le_antisymm
  · unfold Polynomial.gaussNorm
    split_ifs with hsupp
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hcj : (gK A hA a).coeff j ≠ 0 := mem_support_iff.mp hj
      have hR : (row A hA j).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [coeff_gK, h, Finset.sum_empty] at hcj
        exact hcj rfl
      obtain ⟨hne, hord⟩ := coeff_gK_ne_zero hA ha hR
      obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_eq_inf' hR
        (fun u : A ↦ (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ))
      rw [hahnAbs_apply hne, hord, hu', ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hphi : phi A hA γ ≤ (((u : Fin 2 → ℤ) 0 : ℤ) : ℝ) +
          (((u : Fin 2 → ℤ) 1 - lo A hA : ℤ) : ℝ) * γ :=
        Finset.inf'_le (fun u : Fin 2 → ℤ ↦ (u 0 : ℝ) + ((u 1 - lo A hA : ℤ) : ℝ) * γ) u.2
      simp only [row, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hj' : ((u : Fin 2 → ℤ) 1 - lo A hA : ℤ) = (j : ℤ) := by rw [← hu, rowIdx_cast]
      have hj'' : (((u : Fin 2 → ℤ) 1 - lo A hA : ℤ) : ℝ) = (j : ℝ) := by exact_mod_cast hj'
      rw [hj''] at hphi
      have e : ((((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) : ℝ) = (((u : Fin 2 → ℤ) 0 : ℤ) : ℝ) :=
        Rat.cast_intCast _
      rw [e]
      linarith
    · exact (Real.exp_pos _).le
  · obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_eq_inf' hA
      (fun u : Fin 2 → ℤ ↦ (u 0 : ℝ) + ((u 1 - lo A hA : ℤ) : ℝ) * γ)
    set j := rowIdx A hA ⟨u, hu⟩
    have hR : (row A hA j).Nonempty := ⟨⟨u, hu⟩, by simp [row, j]⟩
    obtain ⟨hne, hord⟩ := coeff_gK_ne_zero hA ha hR
    have hle := (gK A hA a).le_gaussNorm hahnAbs (Real.exp_pos (-γ)).le j
    refine le_trans ?_ hle
    rw [hahnAbs_apply hne, hord, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmin := Finset.inf'_le (fun u : A ↦ (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ))
      (show (⟨u, hu⟩ : A) ∈ row A hA j by simp [row, j])
    have hmin' : (((row A hA j).inf' hR fun u : A ↦ (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) : ℚ) : ℝ) ≤
        (u 0 : ℝ) := by exact_mod_cast hmin
    have hj' : ((u 1 - lo A hA : ℤ) : ℝ) = (j : ℝ) := by
      have := rowIdx_cast hA ⟨u, hu⟩
      exact_mod_cast this.symm
    have hphi : phi A hA γ = (u 0 : ℝ) + ((u 1 - lo A hA : ℤ) : ℝ) * γ := hu'
    rw [hphi, hj']
    linarith

-- **Orders of the roots.** The tropical sum of the orders of the roots in `y` is the tropical
-- sum of the increments of the left boundary.
private theorem sum_min_roots_gK (ha : ∀ u, a u ≠ 0) (γ : ℝ) :
    ((gK A hA a).roots.map fun α ↦ min (α.order : ℝ) γ).sum =
      ∑ i ∈ Finset.range (hgt A hA), min (-incr (lam A hA) i) γ := by
  have h1 := gaussNorm_eq_exp (gK A hA a) (gK_ne_zero hA ha) (coeff_zero_gK_ne_zero hA ha) γ
  rw [gaussNorm_gK hA ha] at h1
  have h2 := Real.exp_injective h1
  rw [sum_min_incr, ← order_leadingCoeff_gK hA ha]
  linarith

end YPoly

section Edges

variable {A : Finset (Fin 2 → ℤ)} (hA : A.Nonempty)

-- The minimum over the support of `u₀ + (u₁ - lo) γ`, for a rational slope `γ`.
private def phiQ (A : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (γ : ℚ) : ℚ :=
  (Finset.univ : Finset A).inf' (by obtain ⟨u, hu⟩ := hA; exact ⟨⟨u, hu⟩, Finset.mem_univ _⟩)
    fun u ↦ (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) + (rowIdx A hA u : ℚ) * γ

-- The face of the support in the direction `(1, γ)`.
private def face (A : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (γ : ℚ) : Finset A :=
  Finset.univ.filter fun u : A ↦
    (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) + (rowIdx A hA u : ℚ) * γ = phiQ A hA γ

-- The edge polynomial of the face in the direction `(1, γ)`, evaluated at `c`.
private def edgeEval (A : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (γ : ℚ) (a : A → ℂ) (c : ℂ) : ℂ :=
  ∑ u ∈ face A hA γ, a u * c ^ rowIdx A hA u

private theorem eval_gK (a : A → ℂ) (α : HahnSeries ℚ ℂ) : (gK A hA a).eval α =
    ∑ u : A, HahnSeries.single (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) (a u) * α ^ rowIdx A hA u := by
  rw [gK, eval_map, ypoly, ← coe_eval₂RingHom, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [coe_eval₂RingHom, eval₂_monomial, psi0_C_mul_T]
  rfl

private theorem face_nonempty (γ : ℚ) : (face A hA γ).Nonempty := by
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf'
    (by obtain ⟨u, hu⟩ := hA; exact ⟨⟨u, hu⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset A).Nonempty)
    (fun u : A ↦ (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) + (rowIdx A hA u : ℚ) * γ)
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm⟩⟩

private theorem phiQ_le (γ : ℚ) (u : A) :
    phiQ A hA γ ≤ (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) + (rowIdx A hA u : ℚ) * γ :=
  Finset.inf'_le _ (Finset.mem_univ u)

variable {a : A → ℂ}

-- **Leading coefficients of roots.** The leading coefficient of a nonzero root in `y` is a
-- root of the edge polynomial in the direction given by its order.
private theorem edgeEval_of_root (ha : ∀ u, a u ≠ 0) {α : HahnSeries ℚ ℂ} (hα : α ≠ 0)
    (hroot : (gK A hA a).eval α = 0) : edgeEval A hA α.order a α.leadingCoeff = 0 := by
  classical
  set γ := α.order
  set c := α.leadingCoeff
  set w := phiQ A hA γ
  have hterm : ∀ u : A, (HahnSeries.single (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) (a u) *
      α ^ rowIdx A hA u).coeff w = if u ∈ face A hA γ then a u * c ^ rowIdx A hA u else 0 := by
    intro u
    have hs : HahnSeries.single (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) (a u) ≠ 0 :=
      HahnSeries.single_ne_zero (ha u)
    have hp : α ^ rowIdx A hA u ≠ 0 := pow_ne_zero _ hα
    have hord : (HahnSeries.single (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) (a u) *
        α ^ rowIdx A hA u).order = (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) + (rowIdx A hA u : ℚ) * γ := by
      rw [HahnSeries.order_mul hs hp, HahnSeries.order_single (ha u), HahnSeries.order_pow,
        nsmul_eq_mul]
    split_ifs with hu
    · have hw : w = (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ) + (rowIdx A hA u : ℚ) * γ :=
        (Finset.mem_filter.mp hu).2.symm
      rw [hw, ← hord, ← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_mul,
        leadingCoeff_pow', HahnSeries.leadingCoeff_of_single]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [hord]
      exact lt_of_le_of_ne (phiQ_le hA γ u) fun h ↦ hu (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h.symm⟩)
  have h0 := congrArg (fun x : HahnSeries ℚ ℂ ↦ x.coeff w) hroot
  simp only [eval_gK, HahnSeries.coeff_sum, hterm, HahnSeries.coeff_zero] at h0
  rw [← Finset.sum_filter] at h0
  simpa [edgeEval, face] using h0

-- The slopes of the lines through pairs of exponents at distinct heights.
private def pairSlopes (A : Finset (Fin 2 → ℤ)) : Finset ℚ :=
  ((A ×ˢ A).filter fun p ↦ p.1 1 ≠ p.2 1).image fun p ↦
    -((p.1 0 - p.2 0 : ℤ) : ℚ) / ((p.1 1 - p.2 1 : ℤ) : ℚ)

private theorem mem_pairSlopes (ha : ∀ u, a u ≠ 0) {γ : ℚ} {c : ℂ} (hc : c ≠ 0)
    (h : edgeEval A hA γ a c = 0) : γ ∈ pairSlopes A := by
  classical
  obtain ⟨u, hu⟩ := face_nonempty hA γ
  by_cases hsingle : ∀ u' ∈ face A hA γ, u' = u
  · have : face A hA γ = {u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, hsingle⟩
    rw [edgeEval, this, Finset.sum_singleton] at h
    exact absurd h (mul_ne_zero (ha u) (pow_ne_zero _ hc))
  push Not at hsingle
  obtain ⟨u', hu', hne⟩ := hsingle
  have e1 := (Finset.mem_filter.mp hu).2
  have e2 := (Finset.mem_filter.mp hu').2
  have hrow : rowIdx A hA u' ≠ rowIdx A hA u := by
    intro hr
    apply hne
    apply injOn_row hA (rowIdx A hA u)
    · simp [row, hr]
    · simp [row]
    · change (((u' : Fin 2 → ℤ) 0 : ℤ) : ℚ) = (((u : Fin 2 → ℤ) 0 : ℤ) : ℚ)
      rw [hr] at e2
      linarith
  have c1 := rowIdx_cast hA u
  have c2 := rowIdx_cast hA u'
  have h1 : (u' : Fin 2 → ℤ) 1 ≠ (u : Fin 2 → ℤ) 1 := by omega
  refine Finset.mem_image.mpr ⟨((u' : Fin 2 → ℤ), (u : Fin 2 → ℤ)),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨u'.2, u.2⟩, h1⟩, ?_⟩
  have hk : ((rowIdx A hA u' : ℤ) : ℚ) - ((rowIdx A hA u : ℤ) : ℚ) =
      (((u' : Fin 2 → ℤ) 1 - (u : Fin 2 → ℤ) 1 : ℤ) : ℚ) := by
    rw [c1, c2]
    push_cast
    ring
  have hk0 : (((u' : Fin 2 → ℤ) 1 - (u : Fin 2 → ℤ) 1 : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr h1
  simp only
  rw [div_eq_iff hk0, ← hk]
  push_cast at e1 e2 ⊢
  linarith

end Edges

section Assembly

-- Edge polynomials of the two supports in a common direction have no common nonzero root,
-- generically.
private theorem generic_edge (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty)
    (γ : ℚ) :
    IsGeneric A B (fun a b ↦ ∀ c : ℂ, c ≠ 0 →
      ¬ (edgeEval A hA γ a c = 0 ∧ edgeEval B hB γ b c = 0)) := by
  classical
  obtain ⟨u₀, hu₀, hminu⟩ := Finset.exists_min_image (face A hA γ) (rowIdx A hA)
    (face_nonempty hA γ)
  obtain ⟨v₀, hv₀, hminv⟩ := Finset.exists_min_image (face B hB γ) (rowIdx B hB)
    (face_nonempty hB γ)
  refine isGeneric_of_cover (σ := A ⊕ B) le_rfl (MvPolynomial.X (Sum.inr v₀)) 1
    (MvPolynomial.X_ne_zero _) (Sum.elim
      (fun u ↦ if u = u₀ then -∑ u' ∈ (face A hA γ).erase u₀,
          MvPolynomial.X (Sum.inl u') *
            MvPolynomial.X (Sum.inl u₀) ^ (rowIdx A hA u' - rowIdx A hA u₀)
        else MvPolynomial.X (Sum.inl u))
      (fun v ↦ if v = v₀ then -∑ v' ∈ (face B hB γ).erase v₀,
          MvPolynomial.X (Sum.inr v') *
            MvPolynomial.X (Sum.inl u₀) ^ (rowIdx B hB v' - rowIdx B hB v₀)
        else MvPolynomial.X (Sum.inr v))) 0 ?_
  intro a b hab
  push Not at hab
  obtain ⟨c, hc, hA0, hB0⟩ := hab
  let wpt : A ⊕ B → ℂ := Sum.elim (fun u ↦ if u = u₀ then c else a u)
    (fun v ↦ if v = v₀ then 0 else b v)
  have pivot : ∀ {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (s : S → ℂ) (x₀ : S),
      x₀ ∈ face S hS γ → (∀ x ∈ face S hS γ, rowIdx S hS x₀ ≤ rowIdx S hS x) →
      edgeEval S hS γ s c = 0 →
      s x₀ = -∑ x ∈ (face S hS γ).erase x₀, s x * c ^ (rowIdx S hS x - rowIdx S hS x₀) := by
    intro S hS s x₀ hx₀ hmin h
    rw [edgeEval, ← Finset.add_sum_erase _ _ hx₀] at h
    have hfac : ∀ x ∈ (face S hS γ).erase x₀, s x * c ^ rowIdx S hS x =
        c ^ rowIdx S hS x₀ * (s x * c ^ (rowIdx S hS x - rowIdx S hS x₀)) := by
      intro x hx
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (hmin x (Finset.mem_of_mem_erase hx))]
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, mul_comm (s x₀), ← mul_add] at h
    have := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc)
    linear_combination this
  have hrelA := pivot hA a u₀ hu₀ hminu hA0
  have hrelB := pivot hB b v₀ hv₀ hminv hB0
  refine ⟨wpt, by simp [wpt], by simp, ?_⟩
  rintro (u | v)
  · by_cases hu : u = u₀
    · subst hu
      simp only [Sum.elim_inl, ↓reduceIte, map_neg, map_sum, map_mul, map_pow,
        MvPolynomial.eval_X, wpt, pow_zero, mul_one]
      rw [hrelA]
      congr 1
      refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      simp [Finset.ne_of_mem_erase hu']
    · simp [wpt, hu]
  · by_cases hv : v = v₀
    · subst hv
      simp only [Sum.elim_inr, Sum.elim_inl, ↓reduceIte, map_neg, map_sum, map_mul, map_pow,
        MvPolynomial.eval_X, wpt, pow_zero, mul_one]
      rw [hrelB]
      congr 1
      refine Finset.sum_congr rfl fun v' hv' ↦ ?_
      simp [Finset.ne_of_mem_erase hv']
    · simp [wpt, hv]

variable {A B : Finset (Fin 2 → ℤ)} {hA : A.Nonempty} {hB : B.Nonempty}

private theorem root_ne_zero {a : A → ℂ} (ha : ∀ u, a u ≠ 0) {α : HahnSeries ℚ ℂ}
    (hα : α ∈ (gK A hA a).roots) : α ≠ 0 := by
  rintro rfl
  rw [mem_roots (gK_ne_zero hA ha), IsRoot, ← coeff_zero_eq_eval_zero] at hα
  exact coeff_zero_gK_ne_zero hA ha hα

-- Roots in `y` of the two polynomials have distinct leading terms, under the edge condition.
private theorem order_sub_roots {a : A → ℂ} {b : B → ℂ} (ha : ∀ u, a u ≠ 0) (hb : ∀ v, b v ≠ 0)
    (hedge : ∀ γ ∈ pairSlopes A, ∀ c : ℂ, c ≠ 0 →
      ¬ (edgeEval A hA γ a c = 0 ∧ edgeEval B hB γ b c = 0))
    {α β : HahnSeries ℚ ℂ} (hα : α ∈ (gK A hA a).roots) (hβ : β ∈ (gK B hB b).roots) :
    α - β ≠ 0 ∧ (α - β).order = min α.order β.order := by
  have hα0 := root_ne_zero ha hα
  have hβ0 := root_ne_zero hb hβ
  refine order_sub_eq_min hα0 hβ0 fun hord hlc ↦ ?_
  have hc : α.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hα0
  have e1 := edgeEval_of_root hA ha hα0 ((mem_roots (gK_ne_zero hA ha)).mp hα)
  have e2 := edgeEval_of_root hB hb hβ0 ((mem_roots (gK_ne_zero hB hb)).mp hβ)
  rw [← hord, ← hlc] at e2
  exact hedge _ (mem_pairSlopes hA ha hc e1) _ hc ⟨e1, e2⟩

-- Swapping the double tropical sum over the roots.
private theorem sum_product_min (s t : Multiset (HahnSeries ℚ ℂ)) {m n : ℕ} (x : ℕ → ℝ) (y : ℕ → ℝ)
    (hs : ∀ γ : ℝ, (s.map fun α ↦ min (α.order : ℝ) γ).sum = ∑ i ∈ Finset.range m, min (x i) γ)
    (ht : ∀ γ : ℝ, (t.map fun β ↦ min (β.order : ℝ) γ).sum = ∑ j ∈ Finset.range n, min (y j) γ) :
    ((s ×ˢ t).map fun p ↦ min (p.1.order : ℝ) (p.2.order : ℝ)).sum =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (x i) (y j) := by
  have h1 : ((s ×ˢ t).map fun p ↦ min (p.1.order : ℝ) (p.2.order : ℝ)).sum =
      (s.map fun α ↦ ∑ j ∈ Finset.range n, min (y j) (α.order : ℝ)).sum := by
    clear hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons,
        Multiset.sum_cons, Multiset.map_map]
      congr 1
      rw [← ht (a.order : ℝ)]
      congr 1
      refine Multiset.map_congr rfl fun β _ ↦ ?_
      simp [min_comm]
  have h2 : ∀ u : Multiset (HahnSeries ℚ ℂ),
      (u.map fun α ↦ ∑ j ∈ Finset.range n, min (y j) (α.order : ℝ)).sum =
        ∑ j ∈ Finset.range n, (u.map fun α ↦ min (α.order : ℝ) (y j)).sum := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [min_comm]
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ hs (y j)

/-- **Lowest exponent of the resultant.** Let `A` and `B` be nonempty supports. For generic
coefficients, the resultant in `y` of the two sparse Laurent polynomials is nonzero, and its lowest
exponent in `x` is `Lsum (A + B) - Lsum A - Lsum B`, where `Lsum` is the trapezoid sum of the left
boundary of the Newton polygon. -/
theorem generic_res_low (A B : Finset (Fin 2 → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty) :
    IsGeneric A B (fun a b ↦ res A B hA hB a b ≠ 0 ∧
      (lowExp (res A B hA hB a b) : ℝ) = Lsum (A + B) (hA.add hB) - Lsum A hA - Lsum B hB) := by
  classical
  have G0 := generic_coeffs_ne_zero A B
  have G1 := IsGeneric.finset_forall (pairSlopes A) fun γ _ ↦ generic_edge A B hA hB γ
  refine (G0.and G1).mono ?_
  rintro a b ⟨⟨ha, hb⟩, hedge⟩
  set gA := gK A hA a
  set gB := gK B hB b
  have hpsi : psi0 (res A B hA hB a b) = resultant gA gB gA.natDegree gB.natDegree := by
    rw [natDegree_gK hA ha, natDegree_gK hB hb]
    simp only [gA, gB, gK]
    rw [resultant_map_map]
    rfl
  rw [resultant_eq_lc_prod] at hpsi
  have hlcA : gA.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (gK_ne_zero hA ha)
  have hlcB : gB.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (gK_ne_zero hB hb)
  have hP := order_multiset_prod ((gA.roots ×ˢ gB.roots).map fun ij ↦ ij.1 - ij.2) (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨h1, h2⟩ := Multiset.mem_product.mp hp
    exact (order_sub_roots ha hb hedge h1 h2).1)
  have hlc : gA.leadingCoeff ^ gB.natDegree * gB.leadingCoeff ^ gA.natDegree ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hlcA) (pow_ne_zero _ hlcB)
  have hnz : psi0 (res A B hA hB a b) ≠ 0 := by
    rw [hpsi]
    exact mul_ne_zero hlc hP.1
  have hres : res A B hA hB a b ≠ 0 := fun h ↦ hnz (by rw [h, map_zero])
  refine ⟨hres, ?_⟩
  have hlow := (order_psi0 hres).2
  have hsum : (((((gA.roots ×ˢ gB.roots).map fun ij ↦ ij.1 - ij.2).map
      HahnSeries.order).sum : ℚ) : ℝ) =
      ((gA.roots ×ˢ gB.roots).map fun p ↦ min (p.1.order : ℝ) (p.2.order : ℝ)).sum := by
    rw [Rat.cast_multiset_sum, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    obtain ⟨h1, h2⟩ := Multiset.mem_product.mp hp
    simp only [Function.comp_apply, (order_sub_roots ha hb hedge h1 h2).2, Rat.cast_min]
  have hord : (((psi0 (res A B hA hB a b)).order : ℚ) : ℝ) =
      gB.natDegree * (((gA.leadingCoeff.order : ℚ) : ℝ)) +
        gA.natDegree * (((gB.leadingCoeff.order : ℚ) : ℝ)) +
        ((gA.roots ×ˢ gB.roots).map fun p ↦ min (p.1.order : ℝ) (p.2.order : ℝ)).sum := by
    rw [hpsi, HahnSeries.order_mul hlc hP.1, HahnSeries.order_mul (pow_ne_zero _ hlcA)
      (pow_ne_zero _ hlcB), HahnSeries.order_pow, HahnSeries.order_pow, nsmul_eq_mul, nsmul_eq_mul,
      hP.2, ← hsum]
    push_cast
    ring
  have hcast : (lowExp (res A B hA hB a b) : ℝ) =
      (((psi0 (res A B hA hB a b)).order : ℚ) : ℝ) := by
    rw [hlow]
    push_cast
    rfl
  rw [hcast, hord, natDegree_gK hA ha, natDegree_gK hB hb, order_leadingCoeff_gK hA ha,
    order_leadingCoeff_gK hB hb, sum_product_min gA.roots gB.roots _ _ (sum_min_roots_gK hA ha)
      (sum_min_roots_gK hB hb), Lsum_add hA hB]

end Assembly

end MathlibExt.AlgebraicGeometry.Bernstein
