/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.OrderClassNumberFormula
public import MathlibExt.NumberTheory.NumberField.OrderOfConductor
public import MathlibExt.NumberTheory.NumberField.QuadraticUnitsModConductor
public import MathlibExt.NumberTheory.NumberField.ImaginaryQuadraticOrderUnits

/-!
# The class number formula for quadratic orders

For a quadratic field `K` and an integer `f ≥ 1`, the order `O = ℤ + f𝒪_K`
(`NumberField.orderOfConductor K f`) has class number

$$h(O)\,[\mathcal{O}_K^\times : O^\times] = h(\mathcal{O}_K)\, f
\prod_{p \mid f} \left(1 - \frac{\chi(p)}{p}\right)$$

(`NumberField.natCard_classGroup_orderOfConductor`), where `χ(p) = 1, -1, 0` as `p` splits, is
inert or ramifies in `K` (`NumberField.quadraticSplittingSign`). For an imaginary quadratic field
the unit index is `1` for `f = 1` and `#𝒪_Kˣ / 2 ∈ {1, 2, 3}` for `f ≥ 2`
(`NumberField.index_units_orderOfConductor`). This is D. A. Cox's Theorem 7.24 for the ideal class
group of the order, with the splitting sign in place of the Kronecker symbol of the field
discriminant.
-/

@[expose] public section

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **The index of the residue unit groups of `ℤ + f𝒪_K`.** Let `K` be a quadratic field
(`[K : ℚ] = 2`), `f ≥ 1` an integer and `O = ℤ + f𝒪_K` the order of conductor `f`. Then
`[(𝒪_K/f𝒪_K)ˣ : (O/f𝒪_K)ˣ] = f ∏_{p ∣ f} (1 - χ(p)/p)`, where
`χ(p) = NumberField.quadraticSplittingSign K p` is `1`, `-1` or `0` as `p` splits, is inert or
ramifies in `K`. -/
theorem index_range_residueUnitsMap_orderOfConductor (hK : Module.finrank ℚ K = 2) (f : ℕ)
    (hf : 0 < f) :
    ((isOrder_orderOfConductor (K := K) f hf).residueUnitsMap.range.index : ℚ) =
      f * ∏ p ∈ f.primeFactors, (1 - (quadraticSplittingSign K p : ℚ) / p) := by
  have hK2 : 2 ≤ Module.finrank ℚ K := hK.ge
  set hO := isOrder_orderOfConductor (K := K) f hf
  have h := hO.index_range_residueUnitsMap_mul_natCard
  rw [natCard_units_quotient_orderOfConductor f hf hK2] at h
  have hc := conductorIdeal_orderOfConductor (K := K) f hK2
  have hcard : (Nat.card (integralClosure ℤ K ⧸
      ((orderOfConductor K f).comap (integralClosure ℤ K).val).conductorIdeal)ˣ : ℚ) =
      (f : ℚ) ^ 2 * ∏ p ∈ f.primeFactors,
        ((1 - 1 / (p : ℚ)) * (1 - (quadraticSplittingSign K p : ℚ) / p)) := by
    rw [hc]; exact natCard_units_quotient_span_natCast hK f hf
  have hq : (hO.residueUnitsMap.range.index : ℚ) * f.totient =
      (Nat.card (integralClosure ℤ K ⧸
        ((orderOfConductor K f).comap (integralClosure ℤ K).val).conductorIdeal)ˣ : ℚ) := by
    exact_mod_cast h
  rw [hcard, Nat.totient_eq_mul_prod_factors, Finset.prod_mul_distrib] at hq
  have hne : (f : ℚ) * ∏ p ∈ f.primeFactors, (1 - (p : ℚ)⁻¹) ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hf.ne') (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    have hp1 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  apply mul_right_cancel₀ hne
  rw [hq]
  simp only [one_div]
  ring

/-- **The class number formula for quadratic orders (Cox, Theorem 7.24).** Let `K` be a quadratic
field (`[K : ℚ] = 2`), `f ≥ 1` an integer and `O = ℤ + f𝒪_K` the order of conductor `f`. Then

$$h(O)\,[\mathcal{O}_K^\times : O^\times] = h(\mathcal{O}_K)\, f
\prod_{p \mid f} \left(1 - \frac{\chi(p)}{p}\right),$$

where `h(O) = Nat.card (ClassGroup O)` is the order of the group of invertible fractional ideals
of `O` modulo principal ones, `h(𝒪_K) = NumberField.classNumber K`, `[𝒪_Kˣ : Oˣ]` is the index of
the image of `Oˣ` in `𝒪_Kˣ`, and `χ(p) = NumberField.quadraticSplittingSign K p` is `1`, `-1` or
`0` as `p` splits, is inert or ramifies in `K`.

Cox states it for imaginary quadratic fields with the Kronecker symbol `(d_K/p)` in place of
`χ(p)`; these agree by the decomposition of rational primes in a quadratic field, which is not
proved here. The proof combines Conrad's Theorem 5.3
(`NumberField.IsOrder.natCard_classGroup_mul_index`), the conductor `f𝒪_K` of `ℤ + f𝒪_K` with
`(O/f𝒪_K)ˣ ≅ (ℤ/fℤ)ˣ` of order `φ(f)`, and the count
`#(𝒪_K/f𝒪_K)ˣ = f² ∏_{p ∣ f}(1 - 1/p)(1 - χ(p)/p)`.

Sources: D. A. Cox, *Primes of the form* `x² + ny²`, Theorem 7.24 (as stated on the planned page
of the class number formula for orders); K. Conrad, *The conductor ideal of an order*,
Theorem 5.3, p. 16, Example 2.2, p. 2, and Remark 2.3, p. 3. -/
theorem natCard_classGroup_orderOfConductor (hK : Module.finrank ℚ K = 2) (f : ℕ) (hf : 0 < f) :
    (Nat.card (ClassGroup (orderOfConductor K f)) : ℚ) *
        (isOrder_orderOfConductor (K := K) f hf).unitsInclMap.range.index =
      classNumber K * f * ∏ p ∈ f.primeFactors, (1 - (quadraticSplittingSign K p : ℚ) / p) := by
  set hO := isOrder_orderOfConductor (K := K) f hf
  have := hO.isFractionRing
  have h := hO.natCard_classGroup_mul_index
  have hcl : Nat.card (ClassGroup (integralClosure ℤ K)) = classNumber K := by
    rw [classNumber]
    exact Nat.card_eq_fintype_card (α := ClassGroup (NumberField.RingOfIntegers K))
  have hq : (Nat.card (ClassGroup (orderOfConductor K f)) : ℚ) * hO.unitsInclMap.range.index =
      (Nat.card (ClassGroup (integralClosure ℤ K)) : ℚ) * hO.residueUnitsMap.range.index := by
    exact_mod_cast h
  rw [hq, hcl, index_range_residueUnitsMap_orderOfConductor hK f hf]
  ring


/-- For a quadratic field and `f ≥ 2`, the order `ℤ + f𝒪_K` is not the ring of integers, as its
index is `f` (`NumberField.index_orderOfConductor`). -/
theorem orderOfConductor_ne_integralClosure (hK : Module.finrank ℚ K = 2) {f : ℕ} (hf : 2 ≤ f) :
    orderOfConductor K f ≠ integralClosure ℤ K := by
  intro h
  have hidx := index_orderOfConductor (K := K) f (by omega) hK.ge
  rw [hK, h] at hidx
  have htop : (integralClosure ℤ K).comap (integralClosure ℤ K).val = ⊤ := by
    ext x; simp only [Subalgebra.mem_comap, Subalgebra.coe_val, Algebra.mem_top, iff_true]
    exact x.2
  rw [htop] at hidx
  have : ((⊤ : Subalgebra ℤ (integralClosure ℤ K)).toSubmodule.toAddSubgroup) = ⊤ := by
    ext x; simp
  rw [this, AddSubgroup.index_top, show 2 - 1 = 1 from rfl, pow_one] at hidx
  omega

/-- **The unit index of `ℤ + f𝒪_K` in an imaginary quadratic field.** For `K` imaginary quadratic
(`[K : ℚ] = 2`, `K` totally complex) and `f ≥ 1`, the index `e = [𝒪_Kˣ : Oˣ]` of the order
`O = ℤ + f𝒪_K` is `1`, `2` or `3`; it is `1` for `f = 1`, and for `f ≥ 2` it is `#𝒪_Kˣ / 2`,
where `#𝒪_Kˣ` is `2`, `4` or `6` (`NumberField.IsOrder.natCard_units_integralClosure`).

Source: the planned page on units of imaginary quadratic orders, after A. W. Knapp, *Advanced
Algebra*, Chapter I, §6, pp. 35–36; K. Conrad, *The conductor ideal of an order*, Examples 5.4
and 5.5, pp. 16–17. -/
theorem index_units_orderOfConductor (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] (f : ℕ)
    (hf : 0 < f) :
    let U := (isOrder_orderOfConductor (K := K) f hf).unitsInclMap.range
    (U.index = 1 ∨ U.index = 2 ∨ U.index = 3) ∧ (f = 1 → U.index = 1) ∧
      (2 ≤ f → U.index * 2 = Nat.card (integralClosure ℤ K)ˣ) := by
  intro U
  obtain ⟨h1, h2, h3⟩ := IsOrder.index_units_range (isOrder_orderOfConductor (K := K) f hf) hK
  refine ⟨h1, fun hf1 => h2 (by rw [hf1, orderOfConductor_one]), fun hf2 =>
    h3 (orderOfConductor_ne_integralClosure hK hf2)⟩

/-- **Cox's Theorem 7.24 for imaginary quadratic orders, with the unit index evaluated.** Let `K`
be an imaginary quadratic field, `f ≥ 1` and `O = ℤ + f𝒪_K`. Then there is a natural number
`e ∈ {1, 2, 3}`, with `e = 1` for `f = 1` and `2e = #𝒪_Kˣ` for `f ≥ 2`, such that
`h(O) · e = h(𝒪_K) · f ∏_{p ∣ f} (1 - χ(p)/p)`, where
`χ(p) = NumberField.quadraticSplittingSign K p`.

The statement asserts only that such an `e` exists. The proof takes for `e` the unit index
`[𝒪_Kˣ : Oˣ]`; that this index satisfies the formula is
`NumberField.natCard_classGroup_orderOfConductor`, and that it has the three properties is
`NumberField.index_units_orderOfConductor`. -/
theorem natCard_classGroup_orderOfConductor_of_isTotallyComplex (hK : Module.finrank ℚ K = 2)
    [IsTotallyComplex K] (f : ℕ) (hf : 0 < f) :
    ∃ e : ℕ, (e = 1 ∨ e = 2 ∨ e = 3) ∧ (f = 1 → e = 1) ∧
      (2 ≤ f → e * 2 = Nat.card (integralClosure ℤ K)ˣ) ∧
      (Nat.card (ClassGroup (orderOfConductor K f)) : ℚ) * e =
        classNumber K * f * ∏ p ∈ f.primeFactors, (1 - (quadraticSplittingSign K p : ℚ) / p) :=
  ⟨_, index_units_orderOfConductor hK f hf |>.1, index_units_orderOfConductor hK f hf |>.2.1,
    index_units_orderOfConductor hK f hf |>.2.2, natCard_classGroup_orderOfConductor hK f hf⟩

end NumberField
