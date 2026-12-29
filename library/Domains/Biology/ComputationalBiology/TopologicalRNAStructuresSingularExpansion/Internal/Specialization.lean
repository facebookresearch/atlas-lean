/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition

/-!
# The generating functions of RNA structures at a fixed `y`

A series in `x` and `y` in which `y` never has a larger exponent than `x` specialises to a series in
`x` at each complex `y`. The genus-zero functional equation and the chord form of the shape
decomposition then give identities between power series over `ℂ`: the square root `rootAt` of the
discriminant, and `𝐃_g · rootAt^{6g-1} = numerator` (`genFunAt_mul_rootAt_pow`).
-/

@[expose] public section

open Finset MetaMathlibExt MetaMathlibExt.HarerZagier
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition (Biv idx)
open WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted
open scoped Polynomial PowerSeries

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal

/-! ### Polynomials in `x` and `y` at a fixed `y` -/

/-- A polynomial in `x` and `y` as a polynomial in `x`, at a fixed complex value of `y`. -/
noncomputable def atY (y : ℂ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ[X] :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C y]

/-- A rational constant at a fixed `y`. -/
theorem atY_C (y : ℂ) (q : ℚ) : atY y (MvPolynomial.C q) = Polynomial.C (q : ℂ) := by simp [atY]

/-- The arc monomial `x²y` at a fixed `y`. -/
theorem atY_arcMonomial (y : ℂ) :
    atY y arcMonomial = Polynomial.C y * Polynomial.X ^ 2 := by
  have h0 : atY y (MvPolynomial.X 0) = Polynomial.X := by simp [atY]
  have h1 : atY y (MvPolynomial.X 1) = Polynomial.C y := by simp [atY]
  rw [arcMonomial, map_mul, map_pow, h0, h1, mul_comm]

/-- The polynomial `𝐀` at a fixed `y`. -/
theorem atY_polyA (r : ℕ) (y : ℂ) :
    atY y (polyA r) = 1 - atY y arcMonomial + atY y arcMonomial ^ r := by
  rw [polyA, map_add, map_sub, map_one, map_pow]

/-- The polynomial `𝐁` at a fixed `y`. -/
theorem atY_polyB (lam r : ℕ) (y : ℂ) :
    atY y (polyB lam r) = (1 - Polynomial.X) * atY y (polyA r) +
      atY y arcMonomial ^ r * ∑ i ∈ range (lam - 1), Polynomial.X ^ i := by
  have h : atY y (MvPolynomial.X 0) = Polynomial.X := by simp [atY]
  simp only [polyB, map_add, map_mul, map_sub, map_one, map_pow, map_sum, h]

/-- The discriminant at a fixed `y`. -/
theorem atY_discriminant (lam r : ℕ) (y : ℂ) :
    atY y (discriminant lam r) =
      atY y (polyB lam r) ^ 2 - 4 * atY y arcMonomial ^ r * atY y (polyA r) := by
  rw [discriminant, map_sub, map_mul, map_mul, map_pow, map_pow, map_ofNat]

/-- Fixing `y` and then evaluating at `x` is evaluating at `(x, y)`. -/
theorem eval_atY (x y : ℂ) (P : MvPolynomial (Fin 2) ℚ) :
    (atY y P).eval x = MvPolynomial.aeval ![x, y] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [atY]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    fin_cases i <;> simp [atY]

/-! ### Specialising `y` in a series in `x` and `y` -/

private theorem idx_zero (a b : ℕ) : idx a b 0 = a := by simp [idx]

private theorem idx_one (a b : ℕ) : idx a b 1 = b := by simp [idx]

private theorem idx_eta (e : Fin 2 →₀ ℕ) : idx (e 0) (e 1) = e := by
  ext i; fin_cases i <;> simp [idx]

/-- The coefficients of `F` with more `y` than `x` vanish. -/
private def ArcBounded (F : Biv) : Prop := ∀ a b, a < b → MvPowerSeries.coeff (idx a b) F = 0

/-- The coefficient of `xⁿ` in `F`, as a polynomial in `y` truncated at degree `n`. -/
private noncomputable def xCoeff (F : Biv) (n : ℕ) : ℂ[X] :=
  ∑ l ∈ range (n + 1), Polynomial.monomial l ((MvPowerSeries.coeff (idx n l) F : ℚ) : ℂ)

private theorem coeff_xCoeff {F : Biv} (hF : ArcBounded F) (n l : ℕ) :
    (xCoeff F n).coeff l = ((MvPowerSeries.coeff (idx n l) F : ℚ) : ℂ) := by
  rw [xCoeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [sum_ite_eq' (range (n + 1)) l]
  split_ifs with h
  · rfl
  · rw [hF n l (by simpa using h), Rat.cast_zero]

private theorem coeff_idx_mul (F G : Biv) (n l : ℕ) :
    MvPowerSeries.coeff (idx n l) (F * G) = ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal l,
      MvPowerSeries.coeff (idx p.1 q.1) F * MvPowerSeries.coeff (idx p.2 q.2) G := by
  classical
  rw [MvPowerSeries.coeff_mul, ← sum_product']
  refine sum_nbij' (fun p => ((p.1 0, p.2 0), (p.1 1, p.2 1)))
    (fun q => (idx q.1.1 q.2.1, idx q.1.2 q.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := HasAntidiagonal.mem_antidiagonal.mp hp
    rw [mem_product, HasAntidiagonal.mem_antidiagonal, HasAntidiagonal.mem_antidiagonal]
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    rw [Finsupp.add_apply, idx_zero] at h0
    rw [Finsupp.add_apply, idx_one] at h1
    exact ⟨h0, h1⟩
  · intro q hq
    rw [mem_product, HasAntidiagonal.mem_antidiagonal, HasAntidiagonal.mem_antidiagonal] at hq
    rw [HasAntidiagonal.mem_antidiagonal]
    ext i
    fin_cases i <;> simp [idx, hq.1, hq.2]
  · intro p _
    simp only [idx_eta]
  · intro q _
    simp only [idx_zero, idx_one]
  · intro p _
    simp only [idx_eta]

private theorem ArcBounded.mul {F G : Biv} (hF : ArcBounded F) (hG : ArcBounded G) :
    ArcBounded (F * G) := by
  intro a b hab
  rw [coeff_idx_mul]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  have h1 := HasAntidiagonal.mem_antidiagonal.mp hp
  have h2 := HasAntidiagonal.mem_antidiagonal.mp hq
  rcases Nat.lt_or_ge p.1 q.1 with h | h
  · rw [hF _ _ h, zero_mul]
  · rw [hG _ _ (by omega), mul_zero]

private theorem xCoeff_mul {F G : Biv} (hF : ArcBounded F) (hG : ArcBounded G) (n : ℕ) :
    xCoeff (F * G) n = ∑ p ∈ antidiagonal n, xCoeff F p.1 * xCoeff G p.2 := by
  ext l
  rw [coeff_xCoeff (hF.mul hG), coeff_idx_mul, Polynomial.finsetSum_coeff]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  rw [Polynomial.coeff_mul]
  exact sum_congr rfl fun q _ => by rw [coeff_xCoeff hF, coeff_xCoeff hG]

/-- Specialise `y` to a complex number. -/
private noncomputable def specialize (y : ℂ) (F : Biv) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => (xCoeff F n).eval y

/-- `F` specialises to `p` at `y`. -/
private def SpecializesTo (y : ℂ) (F : Biv) (p : ℂ⟦X⟧) : Prop :=
  ArcBounded F ∧ specialize y F = p

private theorem SpecializesTo.unique {y : ℂ} {F : Biv} {p q : ℂ⟦X⟧} (h : SpecializesTo y F p)
    (h' : SpecializesTo y F q) : p = q :=
  h.2.symm.trans h'.2

private theorem SpecializesTo.mul {y : ℂ} {F G : Biv} {p q : ℂ⟦X⟧} (hF : SpecializesTo y F p)
    (hG : SpecializesTo y G q) : SpecializesTo y (F * G) (p * q) := by
  refine ⟨hF.1.mul hG.1, ?_⟩
  rw [← hF.2, ← hG.2]
  ext n
  rw [specialize, PowerSeries.coeff_mk, xCoeff_mul hF.1 hG.1, PowerSeries.coeff_mul,
    Polynomial.eval_finsetSum]
  refine sum_congr rfl fun p _ => ?_
  rw [Polynomial.eval_mul, specialize, specialize, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

private theorem SpecializesTo.add {y : ℂ} {F G : Biv} {p q : ℂ⟦X⟧} (hF : SpecializesTo y F p)
    (hG : SpecializesTo y G q) : SpecializesTo y (F + G) (p + q) := by
  refine ⟨fun a b hab => by rw [map_add, hF.1 a b hab, hG.1 a b hab, add_zero], ?_⟩
  rw [← hF.2, ← hG.2]
  ext n
  simp only [specialize, PowerSeries.coeff_mk, map_add, xCoeff, ← Polynomial.eval_add,
    ← sum_add_distrib, Rat.cast_add]

private theorem SpecializesTo.C (y : ℂ) (c : ℚ) :
    SpecializesTo y (MvPowerSeries.C c) (PowerSeries.C (c : ℂ)) := by
  classical
  have h : ∀ a b, MvPowerSeries.coeff (idx a b) (MvPowerSeries.C c : Biv) =
      if a = 0 ∧ b = 0 then c else 0 := by
    intro a b
    rw [MvPowerSeries.coeff_C]
    have : idx a b = 0 ↔ a = 0 ∧ b = 0 := by
      constructor
      · intro h
        exact ⟨by rw [← idx_zero a b, h]; rfl, by rw [← idx_one a b, h]; rfl⟩
      · rintro ⟨rfl, rfl⟩; simp [idx]
    simp only [this]
  refine ⟨fun a b hab => by rw [h, ite_eq_right (by omega)], ?_⟩
  ext n
  rw [specialize, PowerSeries.coeff_mk, PowerSeries.coeff_C, xCoeff, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, h]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

private theorem SpecializesTo.one (y : ℂ) : SpecializesTo y 1 1 := by
  simpa using SpecializesTo.C y 1

private theorem SpecializesTo.neg {y : ℂ} {F : Biv} {p : ℂ⟦X⟧} (hF : SpecializesTo y F p) :
    SpecializesTo y (-F) (-p) := by
  have := (SpecializesTo.C y (-1)).mul hF
  simpa using this

private theorem SpecializesTo.sub {y : ℂ} {F G : Biv} {p q : ℂ⟦X⟧} (hF : SpecializesTo y F p)
    (hG : SpecializesTo y G q) : SpecializesTo y (F - G) (p - q) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hF.add hG.neg

private theorem SpecializesTo.pow {y : ℂ} {F : Biv} {p : ℂ⟦X⟧} (hF : SpecializesTo y F p) (m : ℕ) :
    SpecializesTo y (F ^ m) (p ^ m) := by
  induction m with
  | zero => simpa using SpecializesTo.one y
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul hF

private theorem SpecializesTo.sum {y : ℂ} {ι : Type*} (s : Finset ι) {F : ι → Biv} {p : ι → ℂ⟦X⟧}
    (h : ∀ i ∈ s, SpecializesTo y (F i) (p i)) : SpecializesTo y (∑ i ∈ s, F i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SpecializesTo.C y 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem SpecializesTo.monomial (y : ℂ) {a b : ℕ} (hab : b ≤ a) :
    SpecializesTo y (MvPowerSeries.monomial (idx a b) 1)
      ((Polynomial.C (y ^ b) * Polynomial.X ^ a : ℂ[X]) : ℂ⟦X⟧) := by
  classical
  have h : ∀ c d, MvPowerSeries.coeff (idx c d) (MvPowerSeries.monomial (idx a b) 1 : Biv) =
      if c = a ∧ d = b then 1 else 0 := by
    intro c d
    rw [MvPowerSeries.coeff_monomial]
    have : idx c d = idx a b ↔ c = a ∧ d = b := by
      constructor
      · intro h
        exact ⟨by rw [← idx_zero c d, h, idx_zero], by rw [← idx_one c d, h, idx_one]⟩
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [this]
  refine ⟨fun c d hcd => by rw [h, ite_eq_right (by omega)], ?_⟩
  ext n
  rw [specialize, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, xCoeff, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, h]
  by_cases hn : n = a
  · subst hn
    rw [sum_eq_single_of_mem b (by rw [mem_range]; omega)]
    · simp
    · intro d _ hd
      simp [hd]
  · simp [hn]

private theorem SpecializesTo.x (y : ℂ) :
    SpecializesTo y (MvPowerSeries.X 0) ((Polynomial.X : ℂ[X]) : ℂ⟦X⟧) := by
  have := SpecializesTo.monomial y (Nat.zero_le 1)
  simpa [idx, MvPowerSeries.X] using this

private theorem specializesTo_arc (y : ℂ) :
    SpecializesTo y (arcMonomial : Biv) ((atY y arcMonomial : ℂ[X]) : ℂ⟦X⟧) := by
  have := SpecializesTo.monomial y (show 1 ≤ 2 by norm_num)
  have h : (arcMonomial : Biv) = MvPowerSeries.monomial (idx 2 1) 1 := by
    rw [arcMonomial, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X,
      MvPolynomial.coe_X, MvPowerSeries.X_pow_eq, MvPowerSeries.X,
      MvPowerSeries.monomial_mul_monomial, one_mul, idx]
  rw [h, atY_arcMonomial]
  simpa using this

private theorem coe_eq_ringHom (φ : MvPolynomial (Fin 2) ℚ) :
    (φ : Biv) = MvPolynomial.coeToMvPowerSeries.ringHom φ := rfl

private theorem coe_polyA (r : ℕ) :
    (polyA r : Biv) = 1 - (arcMonomial : Biv) + (arcMonomial : Biv) ^ r := by
  rw [polyA, coe_eq_ringHom, map_add, map_sub, map_one, map_pow]; rfl

private theorem coe_polyB (lam r : ℕ) :
    (polyB lam r : Biv) = (1 - MvPowerSeries.X 0) * (polyA r : Biv) +
      (arcMonomial : Biv) ^ r * ∑ i ∈ range (lam - 1), MvPowerSeries.X 0 ^ i := by
  rw [polyB, coe_eq_ringHom, map_add, map_mul, map_mul, map_sub, map_one, map_pow, map_sum]
  simp only [map_pow, ← coe_eq_ringHom, MvPolynomial.coe_X]

private theorem specializesTo_polyA (r : ℕ) (y : ℂ) :
    SpecializesTo y (polyA r : Biv) ((atY y (polyA r) : ℂ[X]) : ℂ⟦X⟧) := by
  have := ((SpecializesTo.one y).sub (specializesTo_arc y)).add ((specializesTo_arc y).pow r)
  rw [coe_polyA, atY_polyA]
  simpa using this

private theorem specializesTo_polyB (lam r : ℕ) (y : ℂ) :
    SpecializesTo y (polyB lam r : Biv) ((atY y (polyB lam r) : ℂ[X]) : ℂ⟦X⟧) := by
  have := (((SpecializesTo.one y).sub (SpecializesTo.x y)).mul (specializesTo_polyA r y)).add
    (((specializesTo_arc y).pow r).mul (SpecializesTo.sum (range (lam - 1)) fun i _ =>
        (SpecializesTo.x y).pow i))
  rw [coe_polyB, atY_polyB]
  have e : ((∑ i ∈ range (lam - 1), Polynomial.X ^ i : ℂ[X]) : ℂ⟦X⟧) =
      ∑ i ∈ range (lam - 1), ((Polynomial.X : ℂ[X]) : ℂ⟦X⟧) ^ i := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp
  rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_pow, e]
  exact this

/-- The series `𝐃_g(x, y)` in `x`, at a fixed complex value of `y`. -/
noncomputable def genFunAt (g lam r : ℕ) (y : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => coeffAt g lam r n y

private theorem specializesTo_genFun (g lam r : ℕ) (y : ℂ) :
    SpecializesTo y (genFun g lam r) (genFunAt g lam r y) := by
  refine ⟨fun a b hab => ?_, ?_⟩
  · rw [coeff_genFun, idx_zero, idx_one, structureCount_eq_zero_of_lt hab, Nat.cast_zero]
  · ext n
    rw [specialize, PowerSeries.coeff_mk, genFunAt, PowerSeries.coeff_mk, xCoeff,
      Polynomial.eval_finsetSum, coeffAt]
    refine sum_congr rfl fun l _ => ?_
    rw [Polynomial.eval_monomial, coeff_genFun, idx_zero, idx_one, Rat.cast_natCast]

/-! ### The algebraic form of `𝐃_g` -/

private theorem constantCoeff_arcMonomial :
    MvPowerSeries.constantCoeff (arcMonomial : Biv) = 0 := by
  rw [arcMonomial, MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, MvPowerSeries.constantCoeff_X,
    mul_zero]

private theorem constantCoeff_polyA {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff (polyA r : Biv) = 1 := by
  rw [coe_polyA, map_add, map_sub, map_one, map_pow, constantCoeff_arcMonomial, zero_pow (by omega)]
  norm_num

private theorem constantCoeff_polyB (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff (polyB lam r : Biv) = 1 := by
  rw [coe_polyB, map_add, map_mul, map_sub, map_one, MvPowerSeries.constantCoeff_X,
    constantCoeff_polyA hr, map_mul, map_pow, constantCoeff_arcMonomial, zero_pow (by omega)]
  norm_num

/-- The formal square root `𝐁 - 2 (x²y)^r 𝐃_0` of the discriminant. -/
private noncomputable def formalRoot (lam r : ℕ) : Biv :=
  (polyB lam r : Biv) - 2 * (arcMonomial : Biv) ^ r * genFun 0 lam r

private theorem formalRoot_sq {lam r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) :
    formalRoot lam r ^ 2 =
      (polyB lam r : Biv) ^ 2 - 4 * (arcMonomial : Biv) ^ r * (polyA r : Biv) := by
  have h := genFun_zero_functional_equation hlam hr
  rw [MvPolynomial.coe_pow] at h
  rw [formalRoot]
  linear_combination (4 * (arcMonomial : Biv) ^ r) * h

private theorem constantCoeff_formalRoot (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    MvPowerSeries.constantCoeff (formalRoot lam r) = 1 := by
  rw [formalRoot, map_sub, map_mul, map_mul, map_pow, constantCoeff_arcMonomial,
    zero_pow (by omega), constantCoeff_polyB lam hr]
  ring

private theorem eq_of_sq_eq_sq {σ : Type*} {S T : MvPowerSeries σ ℚ} (h : S ^ 2 = T ^ 2)
    (hS : MvPowerSeries.constantCoeff S = 1) (hT : MvPowerSeries.constantCoeff T = 1) : S = T := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
  · exact h1
  · rw [h1, map_neg, hT] at hS
    norm_num at hS

/-- The polynomial `∑ᵢ qᵢ 𝐀 ((x²y)^r 𝐀)^{2g+i} 𝐁^{6g-2-2(2g+i)}`, summed over `i < g`, where
`Q = ∑ᵢ qᵢ Xⁱ`. For the numerator `Q` of `𝐂_g` it is the numerator of `𝐃_g`
(`genFunAt_mul_rootAt_pow`). -/
noncomputable def numerator (g lam r : ℕ) (Q : ℚ[X]) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ range g, MvPolynomial.C (Q.coeff i) * (polyA r *
    (arcMonomial ^ r * polyA r) ^ (2 * g + i) * polyB lam r ^ (6 * g - 2 - 2 * (2 * g + i)))

private theorem coe_numerator (g lam r : ℕ) (Q : ℚ[X]) : (numerator g lam r Q : Biv) =
    ∑ i ∈ range g, MvPowerSeries.C (Q.coeff i) * ((polyA r : Biv) *
      ((arcMonomial : Biv) ^ r * (polyA r : Biv)) ^ (2 * g + i) *
        (polyB lam r : Biv) ^ (6 * g - 2 - 2 * (2 * g + i))) := by
  rw [numerator, coe_eq_ringHom, map_sum]
  simp only [map_mul, map_pow, ← coe_eq_ringHom, MvPolynomial.coe_C]

private theorem genFun_mul_formalRoot_pow {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam) (hr : 1 ≤ r)
    (hlr : lam ≤ r + 1) {Q : ℚ[X]} (hQ : Q.natDegree = g - 1) {s : ℚ⟦X⟧}
    (hs : s ^ 2 = 1 - PowerSeries.C 4 * PowerSeries.X) (hs0 : PowerSeries.constantCoeff s = 1)
    (hQC : chordSeries g * s ^ (6 * g - 1) = PowerSeries.X ^ (2 * g) * (Q : ℚ⟦X⟧)) :
    genFun g lam r * formalRoot lam r ^ (6 * g - 1) = (numerator g lam r Q : Biv) := by
  set A : Biv := ((polyA r : MvPolynomial (Fin 2) ℚ) : Biv) with hA
  set B : Biv := ((polyB lam r : MvPolynomial (Fin 2) ℚ) : Biv) with hB
  set M : Biv := ((arcMonomial : MvPolynomial (Fin 2) ℚ) : Biv) with hM
  have hBB : B * B⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _
    (by rw [constantCoeff_polyB lam hr]; norm_num)
  set z := chordArgument lam r with hz
  have hB2 : MvPowerSeries.constantCoeff (B ^ 2) ≠ 0 := by
    rw [map_pow, constantCoeff_polyB lam hr]; norm_num
  have hzB : z * B ^ 2 = M ^ r * A := by
    rw [hz, chordArgument, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_pow,
      mul_assoc, MvPowerSeries.inv_mul_cancel _ hB2, mul_one]
  let Φ : ℚ⟦X⟧ →ₐ[ℚ] Biv :=
    PowerSeries.substAlgHom (R := ℚ) (hasSubst_chordArgument lam hr)
  have hΦX : Φ PowerSeries.X = z := PowerSeries.substAlgHom_X _
  have hΦC : ∀ q : ℚ, Φ (PowerSeries.C q) = MvPowerSeries.C q := fun q => Φ.commutes q
  have hΦ4 : Φ (PowerSeries.C 4) = 4 := by
    rw [hΦC]; exact map_ofNat (MvPowerSeries.C (σ := Fin 2) (R := ℚ)) 4
  -- the square root
  have hroot : B * Φ s = formalRoot lam r := by
    refine eq_of_sq_eq_sq ?_ ?_ (constantCoeff_formalRoot lam hr)
    · rw [formalRoot_sq hlam hr, mul_pow, ← map_pow, hs, map_sub, map_one, map_mul, hΦ4, hΦX]
      linear_combination (-4) * hzB
    · obtain ⟨τ, hτ⟩ : PowerSeries.X ∣ s - 1 := by
        rw [PowerSeries.X_dvd_iff, map_sub, hs0, map_one, sub_self]
      have h1 : Φ s = 1 + z * Φ τ := by
        rw [← hΦX, ← map_mul, ← hτ, map_sub, map_one]; ring
      rw [map_mul, constantCoeff_polyB lam hr, h1, map_add, map_one, map_mul,
        constantCoeff_chordArgument lam hr]
      ring
  have hdec := (genFun_shape_decomposition hg hlam hr hlr).2
  have hΦg : (chordSeries g).subst (chordArgument lam r) = Φ (chordSeries g) := by
    simp only [Φ, PowerSeries.coe_substAlgHom]
  rw [hΦg] at hdec
  have h2 := congrArg Φ hQC
  rw [map_mul, map_mul, map_pow, map_pow, hΦX] at h2
  have hΦQ : Φ (Q : ℚ⟦X⟧) = ∑ i ∈ range g, MvPowerSeries.C (Q.coeff i) * z ^ i := by
    have h3 : (Q : ℚ⟦X⟧) =
        ∑ i ∈ range g, PowerSeries.C (Q.coeff i) * PowerSeries.X ^ i := by
      conv_lhs => rw [Q.as_sum_range' g (by omega)]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp
    rw [h3, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_mul, map_pow, hΦX, hΦC]
  rw [hdec, ← hroot, mul_pow]
  have h4 : A * B⁻¹ * Φ (chordSeries g) * (B ^ (6 * g - 1) * Φ s ^ (6 * g - 1)) =
      A * B ^ (6 * g - 2) * (z ^ (2 * g) * Φ (Q : ℚ⟦X⟧)) := by
    rw [← h2, show 6 * g - 1 = (6 * g - 2) + 1 by omega, pow_succ B]
    linear_combination (A * Φ (chordSeries g) * B ^ (6 * g - 2) * Φ s ^ (6 * g - 2 + 1)) * hBB
  rw [h4, hΦQ, coe_numerator, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [← hA, ← hB, ← hM, ← hzB, mul_pow, ← pow_mul]
  have h5 : B ^ (6 * g - 2) = B ^ (2 * (2 * g + i)) * B ^ (6 * g - 2 - 2 * (2 * g + i)) := by
    rw [← pow_add]; congr 1; omega
  rw [h5, pow_add z]
  ring

/-! ### The specialised identities -/

/-- The series `𝐁 - 2(x²y)^r 𝐃_0` at a fixed `y`; for `λ, r ≥ 1` it squares to the discriminant. -/
noncomputable def rootAt (lam r : ℕ) (y : ℂ) : ℂ⟦X⟧ :=
  ((atY y (polyB lam r) : ℂ[X]) : ℂ⟦X⟧) -
    2 * ((atY y arcMonomial : ℂ[X]) : ℂ⟦X⟧) ^ r * genFunAt 0 lam r y

private theorem SpecializesTo.two (y : ℂ) : SpecializesTo y 2 2 := by
  have h := SpecializesTo.C y 2
  have h1 : (MvPowerSeries.C (2 : ℚ) : Biv) = 2 :=
    map_ofNat (MvPowerSeries.C (σ := Fin 2) (R := ℚ)) 2
  have h2 : (PowerSeries.C ((2 : ℚ) : ℂ) : ℂ⟦X⟧) = 2 := by
    rw [Rat.cast_ofNat]; exact map_ofNat (PowerSeries.C (R := ℂ)) 2
  rwa [h1, h2] at h

private theorem specializesTo_formalRoot (lam r : ℕ) (y : ℂ) :
    SpecializesTo y (formalRoot lam r) (rootAt lam r y) :=
  (specializesTo_polyB lam r y).sub (((SpecializesTo.two y).mul ((specializesTo_arc y).pow r)).mul
      (specializesTo_genFun 0 lam r y))

/-- For `λ, r ≥ 1`, the genus-zero equation `(x²y)^r 𝐃_0² - 𝐁 𝐃_0 + 𝐀 = 0` at a fixed `y`. -/
theorem genFunAt_zero_quadratic {lam r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) (y : ℂ) :
    ((atY y arcMonomial : ℂ[X]) : ℂ⟦X⟧) ^ r * genFunAt 0 lam r y ^ 2 -
      ((atY y (polyB lam r) : ℂ[X]) : ℂ⟦X⟧) * genFunAt 0 lam r y +
        ((atY y (polyA r) : ℂ[X]) : ℂ⟦X⟧) = 0 := by
  have h := genFun_zero_functional_equation hlam hr
  rw [MvPolynomial.coe_pow] at h
  have h1 := ((((specializesTo_arc y).pow r).mul ((specializesTo_genFun 0 lam r y).pow 2)).sub
    ((specializesTo_polyB lam r y).mul (specializesTo_genFun 0 lam r y))).add
        (specializesTo_polyA r y)
  rw [h] at h1
  exact h1.unique (by simpa using SpecializesTo.C y 0)

private theorem coe_atY_discriminant (lam r : ℕ) (y : ℂ) :
    ((atY y (discriminant lam r) : ℂ[X]) : ℂ⟦X⟧) = ((atY y (polyB lam r) : ℂ[X]) : ℂ⟦X⟧) ^ 2 -
      4 * ((atY y arcMonomial : ℂ[X]) : ℂ⟦X⟧) ^ r * ((atY y (polyA r) : ℂ[X]) : ℂ⟦X⟧) := by
  rw [atY_discriminant]
  have h4 : ((4 : ℂ[X]) : ℂ⟦X⟧) = 4 := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]; exact map_ofNat _ 4
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_pow, h4]

/-- For `λ, r ≥ 1`, the square of `rootAt` is the discriminant. -/
theorem rootAt_sq {lam r : ℕ} (hlam : 1 ≤ lam) (hr : 1 ≤ r) (y : ℂ) :
    rootAt lam r y ^ 2 = ((atY y (discriminant lam r) : ℂ[X]) : ℂ⟦X⟧) := by
  have h := genFunAt_zero_quadratic hlam hr y
  rw [coe_atY_discriminant, rootAt]
  linear_combination (4 * ((atY y arcMonomial : ℂ[X]) : ℂ⟦X⟧) ^ r) * h

private theorem constantCoeff_atY_arcMonomial (y : ℂ) :
    PowerSeries.constantCoeff ((atY y arcMonomial : ℂ[X]) : ℂ⟦X⟧) = 0 := by
  rw [atY_arcMonomial]; simp

private theorem eval_zero_atY_arcMonomial (y : ℂ) : (atY y arcMonomial).eval 0 = 0 := by
  simp [atY_arcMonomial]

private theorem eval_zero_atY_polyA {r : ℕ} (hr : 1 ≤ r) (y : ℂ) :
    (atY y (polyA r)).eval 0 = 1 := by
  simp [atY_polyA, eval_zero_atY_arcMonomial, zero_pow (by omega : r ≠ 0)]

private theorem eval_zero_atY_polyB (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) (y : ℂ) :
    (atY y (polyB lam r)).eval 0 = 1 := by
  simp [atY_polyB, eval_zero_atY_arcMonomial, eval_zero_atY_polyA hr, zero_pow (by omega : r ≠ 0)]

/-- For `r ≥ 1`, the discriminant is `1` at `x = 0`. -/
theorem eval_zero_atY_discriminant (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) (y : ℂ) :
    (atY y (discriminant lam r)).eval 0 = 1 := by
  simp [atY_discriminant, eval_zero_atY_arcMonomial, eval_zero_atY_polyB lam hr,
    zero_pow (by omega : r ≠ 0)]

/-- For `r ≥ 1`, the constant term of `rootAt` is `1`. -/
theorem constantCoeff_rootAt (lam : ℕ) {r : ℕ} (hr : 1 ≤ r) (y : ℂ) :
    PowerSeries.constantCoeff (rootAt lam r y) = 1 := by
  have h : PowerSeries.constantCoeff ((atY y (polyB lam r) : ℂ[X]) : ℂ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_atY_polyB lam hr]
  rw [rootAt, map_sub, map_mul, map_mul, map_pow, constantCoeff_atY_arcMonomial,
    zero_pow (by omega), h]
  ring

/-- The polynomial `numerator g λ r Q` at a fixed `y`, written out as a power series. -/
theorem coe_atY_numerator (g lam r : ℕ) (Q : ℚ[X]) (y : ℂ) :
    ((atY y (numerator g lam r Q) : ℂ[X]) : ℂ⟦X⟧) =
      ∑ i ∈ range g, PowerSeries.C ((Q.coeff i : ℚ) : ℂ) * (((atY y (polyA r) : ℂ[X]) : ℂ⟦X⟧) *
        (((atY y arcMonomial : ℂ[X]) : ℂ⟦X⟧) ^ r * ((atY y (polyA r) : ℂ[X]) : ℂ⟦X⟧)) ^
          (2 * g + i) * ((atY y (polyB lam r) : ℂ[X]) : ℂ⟦X⟧) ^
            (6 * g - 2 - 2 * (2 * g + i))) := by
  rw [numerator, map_sum, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [map_mul, map_pow, atY_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]

private theorem specializesTo_numerator (g lam r : ℕ) (Q : ℚ[X]) (y : ℂ) :
    SpecializesTo y (numerator g lam r Q : Biv) ((atY y (numerator g lam r Q) : ℂ[X]) : ℂ⟦X⟧) := by
  have h := SpecializesTo.sum (range g) fun i _ => (SpecializesTo.C y (Q.coeff i)).mul
    (((specializesTo_polyA r y).mul ((((specializesTo_arc y).pow r).mul
      (specializesTo_polyA r y)).pow (2 * g + i))).mul
        ((specializesTo_polyB lam r y).pow (6 * g - 2 - 2 * (2 * g + i))))
  rw [coe_numerator, coe_atY_numerator]
  exact h

/-- For `g, λ, r ≥ 1` and `λ ≤ r + 1`, if `𝐂_g = X^{2g} Q (1 - 4X)^{-(6g-1)/2}` with
`deg Q = g - 1`, then `𝐃_g · rootAt^{6g-1}` is the polynomial `numerator g λ r Q`. Here
`s = (1 - 4X)^{1/2}`. -/
theorem genFunAt_mul_rootAt_pow {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam) (hr : 1 ≤ r)
    (hlr : lam ≤ r + 1) {Q : ℚ[X]} (hQ : Q.natDegree = g - 1) {s : ℚ⟦X⟧}
    (hs : s ^ 2 = 1 - PowerSeries.C 4 * PowerSeries.X) (hs0 : PowerSeries.constantCoeff s = 1)
    (hQC : chordSeries g * s ^ (6 * g - 1) = PowerSeries.X ^ (2 * g) * (Q : ℚ⟦X⟧)) (y : ℂ) :
    genFunAt g lam r y * rootAt lam r y ^ (6 * g - 1) =
      ((atY y (numerator g lam r Q) : ℂ[X]) : ℂ⟦X⟧) := by
  have h := (specializesTo_genFun g lam r y).mul
    ((specializesTo_formalRoot lam r y).pow (6 * g - 1))
  rw [genFun_mul_formalRoot_pow hg hlam hr hlr hQ hs hs0 hQC] at h
  exact h.unique (specializesTo_numerator g lam r Q y)

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal
