/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.ResHigh
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The local count of common zeros

For two nonempty supports, each with a unique top exponent and a unique bottom exponent, when all
the coefficients are nonzero and every common zero in the torus is a transversal intersection of
two curves with nonvertical tangents, the number of common zeros above a point `x` of `ℂ^*` is the
order of vanishing at `x` of the resultant in `y`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted
open Polynomial
open scoped Pointwise

variable {A B : Finset (Fin 2 → ℤ)}

/-- The toric derivative `x ∂g/∂x` at a point `z` of the torus `(ℂ^*)²` of the sparse Laurent
polynomial `g` with support `S` and coefficients `c`: the sum of `c_u u_0 z^u` over `u ∈ S`. -/
def sx (S : Finset (Fin 2 → ℤ)) (c : S → ℂ) (z : ℂˣ × ℂˣ) : ℂ :=
  ∑ u : S, c u * ((u : Fin 2 → ℤ) 0 : ℂ) *
    ((z.1 ^ (u : Fin 2 → ℤ) 0 * z.2 ^ (u : Fin 2 → ℤ) 1 : ℂˣ) : ℂ)

/-- The toric derivative `y ∂g/∂y` at a point `z` of the torus `(ℂ^*)²` of the sparse Laurent
polynomial `g` with support `S` and coefficients `c`: the sum of `c_u u_1 z^u` over `u ∈ S`. -/
def sy (S : Finset (Fin 2 → ℤ)) (c : S → ℂ) (z : ℂˣ × ℂˣ) : ℂ :=
  ∑ u : S, c u * ((u : Fin 2 → ℤ) 1 : ℂ) *
    ((z.1 ^ (u : Fin 2 → ℤ) 0 * z.2 ^ (u : Fin 2 → ℤ) 1 : ℂˣ) : ℂ)

/-- The condition that, at every common zero in the torus `(ℂ^*)²` of the sparse Laurent polynomials
`g` and `h` with supports `A` and `B` and coefficients `a` and `b`, the toric derivatives `y ∂g/∂y`
and `y ∂h/∂y` are nonzero and so is the toric Jacobian
`(x ∂g/∂x) (y ∂h/∂y) - (y ∂g/∂y) (x ∂h/∂x)`. -/
def GoodZeros (A B : Finset (Fin 2 → ℤ)) (a : A → ℂ) (b : B → ℂ) : Prop :=
  ∀ z ∈ zeroSet A B a b, sy A a z ≠ 0 ∧ sy B b z ≠ 0 ∧
    sx A a z * sy B b z - sy A a z * sx B b z ≠ 0


/-- The set of the `y` in `ℂ^*` such that `(x, y)` is a common zero of the two sparse Laurent
polynomials with supports `A` and `B` and coefficients `a` and `b`, for a given `x` in `ℂ^*`. -/
def zfiber (A B : Finset (Fin 2 → ℤ)) (a : A → ℂ) (b : B → ℂ) (x : ℂˣ) : Set ℂˣ :=
  {y | (x, y) ∈ zeroSet A B a b}

/-- The power series `x + t` in the variable `t` over `ℂ`, for `x` in `ℂ^*`, as a unit. -/
def shiftU (x : ℂˣ) : (PowerSeries ℂ)ˣ :=
  IsUnit.unit (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp : IsUnit
    (PowerSeries.constantCoeff (PowerSeries.C (x : ℂ) + PowerSeries.X))))

private theorem val_shiftU (x : ℂˣ) :
    ((shiftU x : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = PowerSeries.C (x : ℂ) + PowerSeries.X :=
  IsUnit.unit_spec _

/-- **Expansion of Laurent polynomials at a point.** For `x` in `ℂ^*`, the ring homomorphism from
the Laurent polynomials in one variable over `ℂ` to the power series in `t` that substitutes `x + t`
for the variable. -/
def psiAt (x : ℂˣ) : LaurentPolynomial ℂ →+* PowerSeries ℂ :=
  LaurentPolynomial.eval₂ PowerSeries.C (shiftU x)


section Specialize

variable (x : ℂˣ)

-- Evaluation of Laurent polynomials at `x`.
private def evAt : LaurentPolynomial ℂ →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) x

private theorem constantCoeff_psiAt (p : LaurentPolynomial ℂ) :
    PowerSeries.constantCoeff (psiAt x p) = evAt x p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n c =>
    rw [psiAt, evAt, LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T, map_mul,
      PowerSeries.constantCoeff_C, RingHom.id_apply]
    congr 1
    set u : (PowerSeries ℂ)ˣ := shiftU x
    have hu : Units.map (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ).toMonoidHom u = x :=
      Units.ext (by simp [u, val_shiftU])
    have e : (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ) ((u ^ n : (PowerSeries ℂ)ˣ) :
        PowerSeries ℂ) = ((Units.map (PowerSeries.constantCoeff :
          PowerSeries ℂ →+* ℂ).toMonoidHom (u ^ n) : ℂˣ) : ℂ) := rfl
    rw [e, map_zpow, hu]

private theorem constantCoeff_comp_psiAt :
    (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ).comp (psiAt x) = evAt x :=
  RingHom.ext (constantCoeff_psiAt x)

private theorem coeff_ypoly {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (c : S → ℂ) (j : ℕ) :
    (ypoly S hS c).coeff j = ∑ u ∈ row S hS j,
      LaurentPolynomial.C (c u) * LaurentPolynomial.T ((u : Fin 2 → ℤ) 0) := by
  have hsum : ∀ (s : Finset S) (f : S → (LaurentPolynomial ℂ)[X]),
      (∑ u ∈ s, f u).coeff j = ∑ u ∈ s, (f u).coeff j := fun s f ↦
    map_sum (Polynomial.lcoeff (LaurentPolynomial ℂ) j) f s
  rw [ypoly, hsum, row, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [coeff_monomial, Finsupp.single_apply]
  by_cases h : rowIdx S hS u = j
  · have h' : ((u : Fin 2 → ℤ) 1 - lo S hS).toNat = j := h
    simp only [h', h, ↓reduceIte]
  · have h' : ¬ ((u : Fin 2 → ℤ) 1 - lo S hS).toNat = j := h
    simp only [h', h, ↓reduceIte]

-- The polynomial in `y` specialized at `x`.
private def gAt (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (c : S → ℂ) : ℂ[X] :=
  (ypoly S hS c).map (evAt x)

-- The polynomial in `y` expanded at `x`, over power series in `x - x₀`.
private def GAt (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (c : S → ℂ) : (PowerSeries ℂ)[X] :=
  (ypoly S hS c).map (psiAt x)

private theorem map_GAt {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (c : S → ℂ) :
    (GAt x S hS c).map PowerSeries.constantCoeff = gAt x S hS c := by
  rw [GAt, gAt, Polynomial.map_map, constantCoeff_comp_psiAt]

private theorem eval_gAt {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (c : S → ℂ) (y : ℂˣ) :
    (y : ℂ) ^ lo S hS * (gAt x S hS c).eval (y : ℂ) = sparseEval S c (x, y) := by
  rw [gAt, eval_map, ypoly, ← coe_eval₂RingHom, map_sum, Finset.mul_sum, sparseEval]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [coe_eval₂RingHom, eval₂_monomial, evAt, LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply]
  have hk : ((((u : Fin 2 → ℤ) 1 - lo S hS).toNat : ℕ) : ℤ) = (u : Fin 2 → ℤ) 1 - lo S hS :=
    Int.toNat_of_nonneg (by linarith [lo_le hS u.2])
  rw [← zpow_natCast, hk]
  push_cast
  rw [mul_comm ((y : ℂ) ^ lo S hS), mul_assoc, mul_assoc, ← zpow_add₀ y.ne_zero]
  simp

private theorem derivative_gAt {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (c : S → ℂ) (y : ℂˣ) :
    (y : ℂ) ^ (lo S hS + 1) * (gAt x S hS c).derivative.eval (y : ℂ) =
      sy S c (x, y) - lo S hS * sparseEval S c (x, y) := by
  rw [gAt, ypoly, Polynomial.map_sum, derivative_sum, ← coe_evalRingHom, map_sum, Finset.mul_sum,
    sy,
    sparseEval, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [coe_evalRingHom, Polynomial.map_monomial, derivative_monomial, eval_monomial, evAt,
    LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply]
  have hk : ((((u : Fin 2 → ℤ) 1 - lo S hS).toNat : ℕ) : ℤ) = (u : Fin 2 → ℤ) 1 - lo S hS :=
    Int.toNat_of_nonneg (by linarith [lo_le hS u.2])
  set k := ((u : Fin 2 → ℤ) 1 - lo S hS).toNat
  have hmono : ((x ^ (u : Fin 2 → ℤ) 0 * y ^ (u : Fin 2 → ℤ) 1 : ℂˣ) : ℂ) =
      ((x ^ (u : Fin 2 → ℤ) 0 : ℂˣ) : ℂ) * (y : ℂ) ^ (lo S hS + k) := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val (u := y)]
    congr 2
    rw [show (lo S hS + (k : ℤ)) = (u : Fin 2 → ℤ) 1 by rw [hk]; ring]
  rw [hmono]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · have hu1 : ((u : Fin 2 → ℤ) 1 : ℂ) = lo S hS := by
      have : (u : Fin 2 → ℤ) 1 = lo S hS := by rw [hk0] at hk; push_cast at hk; linarith
      exact_mod_cast this
    rw [hk0]
    simp only [hu1, CharP.cast_eq_zero, mul_zero, zero_mul, add_zero]
    ring
  · have e : (y : ℂ) ^ (lo S hS + 1) * (y : ℂ) ^ (k - 1) = (y : ℂ) ^ (lo S hS + k) := by
      rw [← zpow_natCast, ← zpow_add₀ y.ne_zero]
      congr 1
      push_cast [Nat.cast_sub hk0]
      ring
    have hu1 : ((u : Fin 2 → ℤ) 1 : ℂ) = lo S hS + k := by
      have : (u : Fin 2 → ℤ) 1 = lo S hS + k := by rw [hk]; ring
      exact_mod_cast this
    rw [hu1]
    calc (y : ℂ) ^ (lo S hS + 1) * ((c u * ((x ^ (u : Fin 2 → ℤ) 0 : ℂˣ) : ℂ)) * (k : ℂ) *
          (y : ℂ) ^ (k - 1))
        = c u * ((x ^ (u : Fin 2 → ℤ) 0 : ℂˣ) : ℂ) * k *
          ((y : ℂ) ^ (lo S hS + 1) * (y : ℂ) ^ (k - 1)) := by ring
      _ = _ := by rw [e]; ring

end Specialize


section Degrees

variable {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty)

private theorem row_eq_singleton_of_card {j : ℕ} {t : ℤ}
    (hrow : ∀ u : S, rowIdx S hS u = j ↔ (u : Fin 2 → ℤ) 1 = t)
    (hcard : (S.filter fun u ↦ u 1 = t).card = 1) : ∃ ut : S, row S hS j = {ut} := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hvS : v ∈ S.filter fun u ↦ u 1 = t := hv ▸ Finset.mem_singleton_self v
  rw [Finset.mem_filter] at hvS
  refine ⟨⟨v, hvS.1⟩, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · simp [row, hrow, hvS.2]
  · intro w hw
    simp only [row, Finset.mem_filter, Finset.mem_univ, true_and, hrow] at hw
    have : (w : Fin 2 → ℤ) ∈ S.filter fun u ↦ u 1 = t := Finset.mem_filter.mpr ⟨w.2, hw⟩
    rw [hv, Finset.mem_singleton] at this
    exact Subtype.ext this

private theorem exists_top (hSe : UniqueEnds S hS) : ∃ ut : S, row S hS (hgt S hS) = {ut} :=
  row_eq_singleton_of_card hS (fun u ↦ rowIdx_eq_hgt_iff hS u) hSe.1

private theorem exists_bot (hSe : UniqueEnds S hS) : ∃ ub : S, row S hS 0 = {ub} :=
  row_eq_singleton_of_card hS (fun u ↦ rowIdx_eq_zero_iff hS u) hSe.2

variable (x : ℂˣ) (c : S → ℂ)

private theorem coeff_GAt (j : ℕ) : (GAt x S hS c).coeff j = psiAt x ((ypoly S hS c).coeff j) :=
  coeff_map _ _

private theorem coeff_gAt (j : ℕ) : (gAt x S hS c).coeff j = evAt x ((ypoly S hS c).coeff j) :=
  coeff_map _ _

private theorem coeff_ypoly_eq_zero {j : ℕ} (hj : hgt S hS < j) : (ypoly S hS c).coeff j = 0 := by
  rw [coeff_ypoly, row_eq_empty hS hj, Finset.sum_empty]

private theorem evAt_C_mul_T (a : ℂ) (n : ℤ) :
    evAt x (LaurentPolynomial.C a * LaurentPolynomial.T n) = a * ((x ^ n : ℂˣ) : ℂ) := by
  rw [evAt, LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply]

private theorem natDegree_GAt {ut : S} (hut : row S hS (hgt S hS) = {ut}) (hc : c ut ≠ 0) :
    (GAt x S hS c).natDegree = hgt S hS ∧ IsUnit (GAt x S hS c).leadingCoeff := by
  have htop : (GAt x S hS c).coeff (hgt S hS) =
      psiAt x (LaurentPolynomial.C (c ut) * LaurentPolynomial.T ((ut : Fin 2 → ℤ) 0)) := by
    rw [coeff_GAt, coeff_ypoly, hut, Finset.sum_singleton]
  have hunit : IsUnit ((GAt x S hS c).coeff (hgt S hS)) := by
    rw [htop, PowerSeries.isUnit_iff_constantCoeff, constantCoeff_psiAt, evAt_C_mul_T]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hc (Units.ne_zero _))
  have hdeg : (GAt x S hS c).natDegree = hgt S hS := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [coeff_GAt, coeff_ypoly_eq_zero hS c (by exact_mod_cast hm), map_zero]
    · exact hunit.ne_zero
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg]
  exact hunit

private theorem natDegree_gAt {ut : S} (hut : row S hS (hgt S hS) = {ut}) (hc : c ut ≠ 0) :
    (gAt x S hS c).natDegree = hgt S hS := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_gAt, coeff_ypoly_eq_zero hS c (by exact_mod_cast hm), map_zero]
  · rw [coeff_gAt, coeff_ypoly, hut, Finset.sum_singleton, evAt_C_mul_T]
    exact mul_ne_zero hc (Units.ne_zero _)

private theorem coeff_zero_gAt {ub : S} (hub : row S hS 0 = {ub}) (hc : c ub ≠ 0) :
    (gAt x S hS c).coeff 0 ≠ 0 := by
  rw [coeff_gAt, coeff_ypoly, hub, Finset.sum_singleton, evAt_C_mul_T]
  exact mul_ne_zero hc (Units.ne_zero _)

end Degrees

section Hensel

-- **Lifting a simple root.** A simple root of the reduction of a polynomial over power series
-- with a unit leading coefficient lifts to a root.
private theorem exists_root_lift (G : (PowerSeries ℂ)[X]) (hG : IsUnit G.leadingCoeff) (c : ℂ)
    (hc : (G.map PowerSeries.constantCoeff).IsRoot c)
    (hc' : (G.map PowerSeries.constantCoeff).derivative.eval c ≠ 0) :
    ∃ α : PowerSeries ℂ, G.IsRoot α ∧ PowerSeries.constantCoeff α = c := by
  obtain ⟨w, hw⟩ := hG
  set G₁ := Polynomial.C (↑w⁻¹ : PowerSeries ℂ) * G
  have hmonic : G₁.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hw, Units.inv_mul]
  have hev : ∀ a : PowerSeries ℂ, PowerSeries.constantCoeff (G.eval a) =
      (G.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff a) := by
    intro a
    rw [eval_map]
    change PowerSeries.constantCoeff (G.eval₂ (RingHom.id _) a) = _
    rw [Polynomial.hom_eval₂, RingHom.comp_id]
  have hevd : ∀ a : PowerSeries ℂ, PowerSeries.constantCoeff (G.derivative.eval a) =
      (G.map PowerSeries.constantCoeff).derivative.eval (PowerSeries.constantCoeff a) := by
    intro a
    rw [derivative_map, eval_map]
    change PowerSeries.constantCoeff (G.derivative.eval₂ (RingHom.id _) a) = _
    rw [Polynomial.hom_eval₂, RingHom.comp_id]
  obtain ⟨α, hroot, hα⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) G₁ hmonic
    (PowerSeries.C c) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, eval_mul, eval_C, map_mul, hev,
        PowerSeries.constantCoeff_C, hc.eq_zero, mul_zero])
    (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, derivative_mul, derivative_C, zero_mul, zero_add,
        eval_mul, eval_C, map_mul, hevd, PowerSeries.constantCoeff_C]
      refine isUnit_iff_ne_zero.mpr (mul_ne_zero ?_ hc')
      exact (PowerSeries.isUnit_iff_constantCoeff.mp (Units.isUnit w⁻¹)).ne_zero)
  refine ⟨α, ?_, ?_⟩
  · have : G₁.eval α = 0 := hroot
    rw [eval_mul, eval_C] at this
    exact (mul_eq_zero.mp this).resolve_left (Units.ne_zero _)
  · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
      sub_eq_zero] at hα
    exact hα

end Hensel


section ResultantLocal

private theorem resultant_ne_zero_of_no_common_root {f g : ℂ[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ∀ y, f.IsRoot y → ¬ g.IsRoot y) : resultant f g f.natDegree g.natDegree ≠ 0 := by
  rw [resultant_eq_lc_prod_of_isAlgClosed]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg))) ?_
  rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  rintro ⟨⟨y, y'⟩, hyy, h0⟩
  obtain ⟨h1, h2⟩ := Multiset.mem_product.mp hyy
  simp only [sub_eq_zero] at h0
  subst h0
  exact h y ((mem_roots hf).mp h1) ((mem_roots hg).mp h2)

-- A power series with nonzero constant term has order zero.
private theorem order_eq_zero_of_constantCoeff {φ : PowerSeries ℂ}
    (h : PowerSeries.constantCoeff φ ≠ 0) : φ.order = 0 :=
  PowerSeries.order_zero_of_isUnit (PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr h))

-- The resultant of a polynomial over power series with unit leading coefficient: the formal
-- degrees match the reduction.
private theorem constantCoeff_resultant (F₁ F₂ : (PowerSeries ℂ)[X]) (h₁ : IsUnit F₁.leadingCoeff)
    (h₂ : IsUnit F₂.leadingCoeff) :
    PowerSeries.constantCoeff (resultant F₁ F₂ F₁.natDegree F₂.natDegree) =
      resultant (F₁.map PowerSeries.constantCoeff) (F₂.map PowerSeries.constantCoeff)
        (F₁.map PowerSeries.constantCoeff).natDegree
        (F₂.map PowerSeries.constantCoeff).natDegree := by
  rw [natDegree_map_of_leadingCoeff_ne_zero _
      (PowerSeries.isUnit_iff_constantCoeff.mp h₁).ne_zero,
    natDegree_map_of_leadingCoeff_ne_zero _ (PowerSeries.isUnit_iff_constantCoeff.mp h₂).ne_zero,
    resultant_map_map]

private theorem map_ne_zero_of_isUnit {F : (PowerSeries ℂ)[X]} (h : IsUnit F.leadingCoeff) :
    F.map PowerSeries.constantCoeff ≠ 0 := by
  intro h0
  have := congrArg (fun p : ℂ[X] ↦ p.coeff F.natDegree) h0
  simp only [coeff_map, coeff_zero] at this
  exact (PowerSeries.isUnit_iff_constantCoeff.mp h).ne_zero this

-- **The local resultant.** For two polynomials over power series with unit leading
-- coefficients whose reductions have only simple common roots, the order of the resultant is the
-- sum of the orders of the differences of the lifted common roots.
private theorem order_resultant_local (G H : (PowerSeries ℂ)[X]) (hG : IsUnit G.leadingCoeff)
    (hH : IsUnit H.leadingCoeff) (C₀ : Finset ℂ)
    (hC : ∀ y, y ∈ C₀ ↔ (G.map PowerSeries.constantCoeff).IsRoot y ∧
      (H.map PowerSeries.constantCoeff).IsRoot y)
    (hsG : ∀ c ∈ C₀, (G.map PowerSeries.constantCoeff).derivative.eval c ≠ 0)
    (hsH : ∀ c ∈ C₀, (H.map PowerSeries.constantCoeff).derivative.eval c ≠ 0)
    (α β : ℂ → PowerSeries ℂ)
    (hα : ∀ c ∈ C₀, G.IsRoot (α c) ∧ PowerSeries.constantCoeff (α c) = c)
    (hβ : ∀ c ∈ C₀, H.IsRoot (β c) ∧ PowerSeries.constantCoeff (β c) = c) :
    (resultant G H G.natDegree H.natDegree).order = ∑ c ∈ C₀, (α c - β c).order := by
  classical
  set ev : PowerSeries ℂ →+* ℂ := PowerSeries.constantCoeff
  -- split off the lifted common roots
  have hdvd : ∀ (F : (PowerSeries ℂ)[X]) (γ : ℂ → PowerSeries ℂ),
      (∀ c ∈ C₀, F.IsRoot (γ c) ∧ ev (γ c) = c) →
      ∏ c ∈ C₀, (X - Polynomial.C (γ c)) ∣ F := by
    intro F γ hγ
    apply Finset.prod_dvd_of_coprime
    · intro c hc c' hc' hne
      apply isCoprime_X_sub_C_of_isUnit_sub
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub]
      change IsUnit (ev (γ c) - ev (γ c'))
      rw [(hγ c hc).2, (hγ c' hc').2]
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
    · intro c hc
      exact dvd_iff_isRoot.mpr (hγ c hc).1
  obtain ⟨G'', hG''⟩ := hdvd G α hα
  obtain ⟨H'', hH''⟩ := hdvd H β hβ
  set Pα := ∏ c ∈ C₀, (X - Polynomial.C (α c))
  set Pβ := ∏ c ∈ C₀, (X - Polynomial.C (β c))
  have hPα : Pα.Monic := monic_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C _
  have hPβ : Pβ.Monic := monic_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C _
  have hlcG'' : G''.leadingCoeff = G.leadingCoeff := by
    rw [hG'', leadingCoeff_mul, hPα.leadingCoeff, one_mul]
  have hlcH'' : H''.leadingCoeff = H.leadingCoeff := by
    rw [hH'', leadingCoeff_mul, hPβ.leadingCoeff, one_mul]
  have hG''u : IsUnit G''.leadingCoeff := hlcG'' ▸ hG
  have hH''u : IsUnit H''.leadingCoeff := hlcH'' ▸ hH
  have hdegG : G.natDegree = Pα.natDegree + G''.natDegree := by
    rw [hG'', hPα.natDegree_mul' (leadingCoeff_ne_zero.mp ?_)]
    · exact leadingCoeff_ne_zero.mpr (fun h ↦ hG''u.ne_zero (by rw [h, leadingCoeff_zero]))
  have hdegH : H.natDegree = Pβ.natDegree + H''.natDegree := by
    rw [hH'', hPβ.natDegree_mul' (leadingCoeff_ne_zero.mp ?_)]
    · exact leadingCoeff_ne_zero.mpr (fun h ↦ hH''u.ne_zero (by rw [h, leadingCoeff_zero]))
  -- factor the resultant
  have hfac : resultant G H G.natDegree H.natDegree =
      (resultant Pα Pβ Pα.natDegree Pβ.natDegree * resultant Pα H'' Pα.natDegree H''.natDegree) *
      (resultant G'' Pβ G''.natDegree Pβ.natDegree *
        resultant G'' H'' G''.natDegree H''.natDegree) := by
    rw [hdegG, hdegH]
    conv_lhs => rw [hG'', hH'']
    rw [resultant_mul_left _ _ _ _ (by rw [← hH'', hdegH]),
      resultant_mul_right _ _ _ _ le_rfl, resultant_mul_right _ _ _ _ le_rfl]
  -- the reductions
  have hredα : Pα.map ev = ∏ c ∈ C₀, (X - Polynomial.C c) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    rw [Polynomial.map_sub, map_X, map_C, (hα c hc).2]
  have hredβ : Pβ.map ev = ∏ c ∈ C₀, (X - Polynomial.C c) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    rw [Polynomial.map_sub, map_X, map_C, (hβ c hc).2]
  set p := ∏ c ∈ C₀, (X - Polynomial.C c)
  have hp_root : ∀ y, p.IsRoot y ↔ y ∈ C₀ := by
    intro y
    simp only [p, IsRoot, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
      sub_eq_zero]
    exact ⟨fun ⟨c, hc, h⟩ ↦ h ▸ hc, fun h ↦ ⟨y, h, rfl⟩⟩
  have hgdec : G.map ev = p * G''.map ev := by rw [hG'', Polynomial.map_mul, hredα]
  have hhdec : H.map ev = p * H''.map ev := by rw [hH'', Polynomial.map_mul, hredβ]
  -- a simple root of `p * q` in `C₀` is not a root of `q`
  have hsimple : ∀ q : ℂ[X], ∀ c ∈ C₀, (p * q).derivative.eval c ≠ 0 → ¬ q.IsRoot c := by
    intro q c hc hd hq
    apply hd
    rw [derivative_mul, eval_add, eval_mul, eval_mul, (hp_root c).mpr hc, hq.eq_zero, mul_zero,
      zero_mul, add_zero]
  have hG''0 := map_ne_zero_of_isUnit hG''u
  have hH''0 := map_ne_zero_of_isUnit hH''u
  have hp0 : p ≠ 0 := (monic_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C c).ne_zero
  have hunit1 : (resultant Pα H'' Pα.natDegree H''.natDegree).order = 0 := by
    apply order_eq_zero_of_constantCoeff
    rw [constantCoeff_resultant _ _ (by rw [hPα.leadingCoeff]; exact isUnit_one) hH''u, hredα]
    refine resultant_ne_zero_of_no_common_root hp0 hH''0 fun y hy hy' ↦ ?_
    have hc := (hp_root y).mp hy
    exact hsimple _ y hc (hhdec ▸ hsH y hc) hy'
  have hunit2 : (resultant G'' Pβ G''.natDegree Pβ.natDegree).order = 0 := by
    apply order_eq_zero_of_constantCoeff
    rw [constantCoeff_resultant _ _ hG''u (by rw [hPβ.leadingCoeff]; exact isUnit_one), hredβ]
    refine resultant_ne_zero_of_no_common_root hG''0 hp0 fun y hy hy' ↦ ?_
    have hc := (hp_root y).mp hy'
    exact hsimple _ y hc (hgdec ▸ hsG y hc) hy
  have hunit3 : (resultant G'' H'' G''.natDegree H''.natDegree).order = 0 := by
    apply order_eq_zero_of_constantCoeff
    rw [constantCoeff_resultant _ _ hG''u hH''u]
    refine resultant_ne_zero_of_no_common_root hG''0 hH''0 fun y hy hy' ↦ ?_
    have hc : y ∈ C₀ := (hC y).mpr ⟨by rw [hgdec, IsRoot, eval_mul, hy.eq_zero, mul_zero],
      by rw [hhdec, IsRoot, eval_mul, hy'.eq_zero, mul_zero]⟩
    exact hsimple _ y hc (hgdec ▸ hsG y hc) hy
  -- the product of the linear factors
  have hlin : resultant Pα Pβ Pα.natDegree Pβ.natDegree =
      ∏ c ∈ C₀, ∏ c' ∈ C₀, (α c - β c') := by
    rw [resultant_prod_left _ _ _ _ (by
        rw [Finset.prod_ne_zero_iff]
        intro c _
        rw [(monic_X_sub_C _).leadingCoeff]
        exact one_ne_zero) le_rfl]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [natDegree_X_sub_C, resultant_prod_right _ _ _ _ (by rw [natDegree_X_sub_C]) (by
        rw [Finset.prod_ne_zero_iff]
        intro c' _
        rw [(monic_X_sub_C _).leadingCoeff]
        exact one_ne_zero)]
    refine Finset.prod_congr rfl fun c' _ ↦ ?_
    have e : (X - Polynomial.C (α c)).resultant (X - Polynomial.C (β c')) 1
        (X - Polynomial.C (β c')).natDegree =
        (X - Polynomial.C (α c)).resultant (X - Polynomial.C (β c')) 1 1 := by
      rw [natDegree_X_sub_C]
    rw [e, resultant_X_sub_C_right (r := β c')
      (hf := (by rw [natDegree_X_sub_C] : (X - Polynomial.C (α c)).natDegree ≤ 1))]
    simp
  have hlinord : (∏ c ∈ C₀, ∏ c' ∈ C₀, (α c - β c')).order = ∑ c ∈ C₀, (α c - β c).order := by
    rw [PowerSeries.order_prod]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [PowerSeries.order_prod, Finset.sum_eq_single c]
    · intro c' hc' hne
      apply order_eq_zero_of_constantCoeff
      rw [map_sub]
      change ev (α c) - ev (β c') ≠ 0
      rw [(hα c hc).2, (hβ c' hc').2]
      exact sub_ne_zero.mpr (Ne.symm hne)
    · intro h
      exact absurd hc h
  rw [hfac, PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_mul, hunit1, hunit2,
    hunit3, hlin, hlinord]
  simp

end ResultantLocal


section FirstOrder

private theorem constantCoeff_shiftU_zpow (x : ℂˣ) (n : ℤ) :
    PowerSeries.constantCoeff ((shiftU x ^ n : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      (x : ℂ) ^ n := by
  have hu : Units.map (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ).toMonoidHom (shiftU x) =
      x := Units.ext (by simp [val_shiftU])
  have e : (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ) ((shiftU x ^ n : (PowerSeries ℂ)ˣ) :
      PowerSeries ℂ) = ((Units.map (PowerSeries.constantCoeff :
        PowerSeries ℂ →+* ℂ).toMonoidHom (shiftU x ^ n) : ℂˣ) : ℂ) := rfl
  rw [e, map_zpow, hu, Units.val_zpow_eq_zpow_val]

private theorem coeff_one_shiftU_zpow (x : ℂˣ) (n : ℤ) :
    PowerSeries.coeff 1 ((shiftU x ^ n : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      (n : ℂ) * (x : ℂ) ^ (n - 1) := by
  have hx : (x : ℂ) ≠ 0 := x.ne_zero
  have h1 : PowerSeries.coeff 1 ((shiftU x : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 := by
    simp [val_shiftU]
  have h0 : PowerSeries.constantCoeff ((shiftU x : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = x := by
    simp [val_shiftU]
  induction n using Int.induction_on with
  | zero => simp [PowerSeries.coeff_one]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, PowerSeries.coeff_one_mul, ih, constantCoeff_shiftU_zpow,
      h1, h0]
    push_cast
    rw [show (n : ℤ) + 1 - 1 = n by ring, show (n : ℤ) - 1 = n + (-1) by ring,
      zpow_add₀ hx]
    field_simp
  | pred n ih =>
    have hinv0 : PowerSeries.constantCoeff (((shiftU x)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
        (x : ℂ)⁻¹ := by
      have := constantCoeff_shiftU_zpow x (-1)
      simpa using this
    have hinv1 : PowerSeries.coeff 1 (((shiftU x)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
        -((x : ℂ) ^ 2)⁻¹ := by
      have hmul := congrArg (PowerSeries.coeff 1) (Units.mul_inv (shiftU x))
      rw [PowerSeries.coeff_one_mul, h0, h1, hinv0, PowerSeries.coeff_one] at hmul
      simp only [one_ne_zero, ↓reduceIte] at hmul
      apply mul_left_cancel₀ hx
      rw [show (x : ℂ) * -((x : ℂ) ^ 2)⁻¹ = -(x : ℂ)⁻¹ by field_simp]
      linear_combination hmul
    rw [zpow_sub_one, Units.val_mul, PowerSeries.coeff_one_mul, ih, constantCoeff_shiftU_zpow,
      hinv0, hinv1]
    rw [show -(n : ℤ) - 1 - 1 = -(n : ℤ) + (-2) by ring,
      show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring,
      zpow_add₀ hx, zpow_add₀ hx]
    push_cast
    field_simp

private theorem derivative_gAt_eval (x : ℂˣ) {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (c : S → ℂ)
    (y : ℂ) : (gAt x S hS c).derivative.eval y = ∑ u : S, c u * ((x ^ (u : Fin 2 → ℤ) 0 : ℂˣ) : ℂ) *
      (rowIdx S hS u : ℂ) * y ^ (rowIdx S hS u - 1) := by
  rw [gAt, ypoly, Polynomial.map_sum, derivative_sum, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [coe_evalRingHom, Polynomial.map_monomial, derivative_monomial, eval_monomial, evAt,
    LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply]
  rfl

-- **First-order expansion of a lifted root.** If `α` is a root of the polynomial expanded at
-- `x`, with residue a common zero `y`, then `x α₁ sy + y sx = 0`.
private theorem first_order (x : ℂˣ) {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (c : S → ℂ)
    (α : PowerSeries ℂ) (hα : (GAt x S hS c).IsRoot α) (y : ℂˣ)
    (hy : PowerSeries.constantCoeff α = y) (hz : sparseEval S c (x, y) = 0) :
    (x : ℂ) * PowerSeries.coeff 1 α * sy S c (x, y) + (y : ℂ) * sx S c (x, y) = 0 := by
  have hx : (x : ℂ) ≠ 0 := x.ne_zero
  have hy0 : (y : ℂ) ≠ 0 := y.ne_zero
  have h0 : PowerSeries.coeff 1 ((GAt x S hS c).eval α) = 0 := by rw [hα.eq_zero, map_zero]
  rw [GAt, eval_map, ypoly, ← coe_eval₂RingHom, map_sum, map_sum] at h0
  have hterm : ∀ u : S, PowerSeries.coeff 1 (eval₂RingHom (psiAt x) α (monomial
      ((u : Fin 2 → ℤ) 1 - lo S hS).toNat (LaurentPolynomial.C (c u) *
        LaurentPolynomial.T ((u : Fin 2 → ℤ) 0)))) =
      PowerSeries.coeff 1 α * (c u * ((x ^ (u : Fin 2 → ℤ) 0 : ℂˣ) : ℂ) * (rowIdx S hS u : ℂ) *
        (y : ℂ) ^ (rowIdx S hS u - 1)) +
      c u * ((u : Fin 2 → ℤ) 0 : ℂ) * (x : ℂ) ^ ((u : Fin 2 → ℤ) 0 - 1) *
        (y : ℂ) ^ rowIdx S hS u := by
    intro u
    rw [coe_eval₂RingHom, eval₂_monomial, psiAt, LaurentPolynomial.eval₂_C_mul_T,
      PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow, hy]
    simp only [map_mul, PowerSeries.coeff_C_mul, PowerSeries.constantCoeff_C,
      coeff_one_shiftU_zpow, constantCoeff_shiftU_zpow, Units.val_zpow_eq_zpow_val, rowIdx]
    ring
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← derivative_gAt_eval] at h0
  have hd := derivative_gAt x hS c y
  rw [hz, mul_zero, sub_zero] at hd
  have hsx : (x : ℂ) * (y : ℂ) ^ lo S hS * ∑ u : S, c u * ((u : Fin 2 → ℤ) 0 : ℂ) *
      (x : ℂ) ^ ((u : Fin 2 → ℤ) 0 - 1) * (y : ℂ) ^ rowIdx S hS u = sx S c (x, y) := by
    rw [sx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hk : ((rowIdx S hS u : ℕ) : ℤ) = (u : Fin 2 → ℤ) 1 - lo S hS := rowIdx_cast hS u
    dsimp only
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← zpow_natCast,
      hk]
    have e1 : (x : ℂ) * (x : ℂ) ^ ((u : Fin 2 → ℤ) 0 - 1) = (x : ℂ) ^ ((u : Fin 2 → ℤ) 0) := by
      rw [← zpow_one_add₀ hx]
      ring_nf
    have e2 : (y : ℂ) ^ lo S hS * (y : ℂ) ^ ((u : Fin 2 → ℤ) 1 - lo S hS) =
        (y : ℂ) ^ ((u : Fin 2 → ℤ) 1) := by
      rw [← zpow_add₀ hy0]
      ring_nf
    calc (x : ℂ) * (y : ℂ) ^ lo S hS * (c u * ((u : Fin 2 → ℤ) 0 : ℂ) *
          (x : ℂ) ^ ((u : Fin 2 → ℤ) 0 - 1) * (y : ℂ) ^ ((u : Fin 2 → ℤ) 1 - lo S hS))
        = c u * ((u : Fin 2 → ℤ) 0 : ℂ) * ((x : ℂ) * (x : ℂ) ^ ((u : Fin 2 → ℤ) 0 - 1)) *
          ((y : ℂ) ^ lo S hS * (y : ℂ) ^ ((u : Fin 2 → ℤ) 1 - lo S hS)) := by ring
      _ = _ := by rw [e1, e2]; ring
  have key : (x : ℂ) * (y : ℂ) ^ (lo S hS + 1) *
      (PowerSeries.coeff 1 α * (gAt x S hS c).derivative.eval (y : ℂ) +
        ∑ u : S, c u * ((u : Fin 2 → ℤ) 0 : ℂ) * (x : ℂ) ^ ((u : Fin 2 → ℤ) 0 - 1) *
          (y : ℂ) ^ rowIdx S hS u) = 0 := by
    rw [h0, mul_zero]
  rw [← hd, ← hsx, ← key, zpow_add_one₀ hy0]
  ring

end FirstOrder

/-- **Common zeros above a point and the resultant.** Let `A` and `B` be nonempty supports with
unique ends, let `a` and `b` be coefficients that are all nonzero, and suppose that
`GoodZeros A B a b` holds. Then, for every `x` in `ℂ^*`, there are finitely many common zeros
`(x, y)` in the torus above `x`, and their number is the order of vanishing at `x` of the resultant
in `y` of the two sparse Laurent polynomials. -/
theorem order_psiAt_res (hA : A.Nonempty) (hB : B.Nonempty) (hAe : UniqueEnds A hA)
    (hBe : UniqueEnds B hB) (a : A → ℂ) (b : B → ℂ) (ha : ∀ u, a u ≠ 0) (hb : ∀ v, b v ≠ 0)
    (hgood : GoodZeros A B a b) (x : ℂˣ) :
    (zfiber A B a b x).Finite ∧
      (psiAt x (res A B hA hB a b)).order = ((zfiber A B a b x).ncard : ℕ∞) := by
  classical
  obtain ⟨utA, hutA⟩ := exists_top hA hAe
  obtain ⟨ubA, hubA⟩ := exists_bot hA hAe
  obtain ⟨utB, hutB⟩ := exists_top hB hBe
  obtain ⟨ubB, hubB⟩ := exists_bot hB hBe
  set G := GAt x A hA a
  set H := GAt x B hB b
  obtain ⟨hGdeg, hGu⟩ := natDegree_GAt hA x a hutA (ha utA)
  obtain ⟨hHdeg, hHu⟩ := natDegree_GAt hB x b hutB (hb utB)
  have hgmap : G.map PowerSeries.constantCoeff = gAt x A hA a := map_GAt x hA a
  have hhmap : H.map PowerSeries.constantCoeff = gAt x B hB b := map_GAt x hB b
  have hg00 := coeff_zero_gAt hA x a hubA (ha ubA)
  have hh00 := coeff_zero_gAt hB x b hubB (hb ubB)
  have hg0 : gAt x A hA a ≠ 0 := fun h0 ↦ hg00 (by rw [h0, coeff_zero])
  have hh0 : gAt x B hB b ≠ 0 := fun h0 ↦ hh00 (by rw [h0, coeff_zero])
  set C₀ : Finset ℂ := (gAt x A hA a).roots.toFinset.filter fun y ↦ (gAt x B hB b).IsRoot y
  have hC : ∀ y, y ∈ C₀ ↔ (gAt x A hA a).IsRoot y ∧ (gAt x B hB b).IsRoot y := by
    intro y
    simp [C₀, Multiset.mem_toFinset, mem_roots hg0]
  have hC0 : ∀ c ∈ C₀, c ≠ 0 := by
    intro c hc h0
    rw [h0] at hc
    have := ((hC 0).mp hc).1
    rw [IsRoot, ← coeff_zero_eq_eval_zero] at this
    exact hg00 this
  have hroot_iff : ∀ (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) (s : S → ℂ) (y : ℂˣ),
      sparseEval S s (x, y) = 0 ↔ (gAt x S hS s).IsRoot y := by
    intro S hS s y
    rw [← eval_gAt x hS s y, IsRoot, mul_eq_zero, or_iff_right (zpow_ne_zero _ y.ne_zero)]
  have hzf : ∀ y : ℂˣ, y ∈ zfiber A B a b x ↔ (y : ℂ) ∈ C₀ := by
    intro y
    rw [hC]
    exact and_congr (hroot_iff A hA a y) (hroot_iff B hB b y)
  have himage : (fun y : ℂˣ ↦ (y : ℂ)) '' zfiber A B a b x = (C₀ : Set ℂ) := by
    ext c
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hzf y).mp hy
    · intro hc
      exact ⟨Units.mk0 c (hC0 c hc), (hzf _).mpr hc, rfl⟩
  have hfin : (zfiber A B a b x).Finite :=
    Set.Finite.of_finite_image (himage ▸ C₀.finite_toSet) Units.val_injective.injOn
  have hcard : (zfiber A B a b x).ncard = C₀.card := by
    rw [← Set.ncard_image_of_injective _ Units.val_injective, himage, Set.ncard_coe_finset]
  refine ⟨hfin, ?_⟩
  have hgz : ∀ c (hc : c ∈ C₀), (x, Units.mk0 c (hC0 c hc)) ∈ zeroSet A B a b :=
    fun c hc ↦ (hzf (Units.mk0 c (hC0 c hc))).mpr hc
  have hsG : ∀ c ∈ C₀, (G.map PowerSeries.constantCoeff).derivative.eval c ≠ 0 := by
    intro c hc hd
    rw [hgmap] at hd
    have h1 := derivative_gAt x hA a (Units.mk0 c (hC0 c hc))
    rw [(hgz c hc).1, mul_zero, sub_zero, Units.val_mk0, hd, mul_zero] at h1
    exact (hgood _ (hgz c hc)).1 h1.symm
  have hsH : ∀ c ∈ C₀, (H.map PowerSeries.constantCoeff).derivative.eval c ≠ 0 := by
    intro c hc hd
    rw [hhmap] at hd
    have h1 := derivative_gAt x hB b (Units.mk0 c (hC0 c hc))
    rw [(hgz c hc).2, mul_zero, sub_zero, Units.val_mk0, hd, mul_zero] at h1
    exact (hgood _ (hgz c hc)).2.1 h1.symm
  have hliftG : ∀ c ∈ C₀, ∃ α : PowerSeries ℂ, G.IsRoot α ∧ PowerSeries.constantCoeff α = c :=
    fun c hc ↦ exists_root_lift G hGu c (by rw [hgmap]; exact ((hC c).mp hc).1) (hsG c hc)
  have hliftH : ∀ c ∈ C₀, ∃ β : PowerSeries ℂ, H.IsRoot β ∧ PowerSeries.constantCoeff β = c :=
    fun c hc ↦ exists_root_lift H hHu c (by rw [hhmap]; exact ((hC c).mp hc).2) (hsH c hc)
  choose! α hα using hliftG
  choose! β hβ using hliftH
  have hpsi : psiAt x (res A B hA hB a b) = resultant G H G.natDegree H.natDegree := by
    rw [hGdeg, hHdeg, res, ← resultant_map_map]
    rfl
  have hone : ∀ c ∈ C₀, (α c - β c).order = 1 := by
    intro c hc
    obtain ⟨hgA, hgB, hJ⟩ := hgood _ (hgz c hc)
    have e1 := first_order x hA a (α c) (hα c hc).1 (Units.mk0 c (hC0 c hc)) (hα c hc).2
      (hgz c hc).1
    have e2 := first_order x hB b (β c) (hβ c hc).1 (Units.mk0 c (hC0 c hc)) (hβ c hc).2
      (hgz c hc).2
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from Nat.cast_one.symm, PowerSeries.order_eq_nat]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [map_sub]
      intro hw
      apply hJ
      have hc0 : (c : ℂ) ≠ 0 := hC0 c hc
      apply mul_left_cancel₀ hc0
      rw [mul_zero]
      simp only [Units.val_mk0] at e1 e2
      linear_combination sy B b (x, Units.mk0 c (hC0 c hc)) * e1 -
        sy A a (x, Units.mk0 c (hC0 c hc)) * e2 -
        (x : ℂ) * sy A a (x, Units.mk0 c (hC0 c hc)) * sy B b (x, Units.mk0 c (hC0 c hc)) * hw
    · have : i = 0 := by omega
      subst this
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, (hα c hc).2, (hβ c hc).2,
        sub_self]
  rw [hpsi, order_resultant_local G H hGu hHu C₀ (by rw [hgmap, hhmap]; exact hC) hsG hsH α β hα
    hβ, hcard, Finset.sum_congr rfl hone]
  simp

end MathlibExt.AlgebraicGeometry.Bernstein
