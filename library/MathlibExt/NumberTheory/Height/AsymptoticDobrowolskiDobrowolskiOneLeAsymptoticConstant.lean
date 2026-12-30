/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.AsymptoticDobrowolski
public import MathlibExt.NumberTheory.Height.StewartDegreeBound
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Dobrowolski's lower bound for the asymptotic Dobrowolski constant

This file proves `dobrowolski_one_le_asymptoticConstant`.

For a monic polynomial of degree $d$, give its roots weight $t = \log d / \log\log d$.
For each of $\lfloor t^2/2 \rfloor$ selected primes $p$, add the $p$-th powers of the
roots with weight one. Each prime for which two powers coincide doubles a lower bound
on the size of a fiber, so only logarithmically many primes must be excluded.

The Frobenius congruence gives a lower bound for the weighted sum of logarithmic
distances. For the upper bound, move the points into the open unit disk and expand
the logarithmic kernel as a series of squares. Comparing these estimates with the
prime-counting bound gives the required Mahler measure inequality.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.AsymptoticDobrowolski

open NumberField

section Helpers

open Polynomial

-- The resultant and Frobenius arguments follow the private lemmas in StewartDegreeBound.
/-- For a monic integer polynomial `P` and an integer polynomial `g`, the product of the values of
`g` at the complex roots of `P` is the integer `resultant P g`. -/
private theorem prod_roots_eval_eq_resultant (P g : ℤ[X]) (hP : P.Monic) :
    ((P.map (Int.castRingHom ℂ)).roots.map fun x => (g.map (Int.castRingHom ℂ)).eval x).prod =
      ((resultant P g P.natDegree g.natDegree : ℤ) : ℂ) := by
  have h := resultant_eq_prod_eval (P.map (Int.castRingHom ℂ)) (g.map (Int.castRingHom ℂ))
    g.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [(hP.map _).leadingCoeff, one_pow, one_mul, hP.natDegree_map, resultant_map_map] at h
  exact h.symm

/-- A nonzero product of values of an integer polynomial at the complex roots of a monic integer
polynomial has absolute value at least `1`. -/
private theorem one_le_norm_prod_roots_eval (P g : ℤ[X]) (hP : P.Monic)
    (hne : ((P.map (Int.castRingHom ℂ)).roots.map
      fun x => (g.map (Int.castRingHom ℂ)).eval x).prod ≠ 0) :
    1 ≤ ‖((P.map (Int.castRingHom ℂ)).roots.map
      fun x => (g.map (Int.castRingHom ℂ)).eval x).prod‖ := by
  rw [prod_roots_eval_eq_resultant P g hP] at hne ⊢
  have hz : resultant P g P.natDegree g.natDegree ≠ 0 := by exact_mod_cast hne
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz

/-! ### Powers of a non-root of unity are not conjugates -/

/-- If `α ≠ 0` is algebraic and not a root of unity, `p ≥ 2` and `x` is a conjugate of `α`, then
`x ^ p` is not a conjugate of `α`: otherwise all `α ^ (p ^ k)` would be among the finitely many
conjugates of `α`. -/
private theorem aeval_pow_ne_zero {α : ℂ} (hα0 : α ≠ 0) (hroot : ¬IsOfFinOrder α)
    (hint : IsIntegral ℚ α) {p : ℕ} (hp : 2 ≤ p) {x : ℂ} (hx : aeval x (minpoly ℚ α) = 0) :
    aeval (x ^ p) (minpoly ℚ α) ≠ 0 := by
  intro hxp
  have hfx : minpoly ℚ α = minpoly ℚ x :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hx (minpoly.monic hint)
  have hdvd : minpoly ℚ x ∣ expand ℚ p (minpoly ℚ α) :=
    minpoly.dvd ℚ x (by rw [expand_aeval]; exact hxp)
  rw [← hfx] at hdvd
  have hclosed : ∀ z : ℂ, aeval z (minpoly ℚ α) = 0 → aeval (z ^ p) (minpoly ℚ α) = 0 := by
    intro z hz
    obtain ⟨q, hq⟩ := hdvd
    rw [← expand_aeval, hq, map_mul, hz, zero_mul]
  have hall : ∀ k : ℕ, α ^ (p ^ k) ∈ (minpoly ℚ α).rootSet ℂ := by
    intro k
    rw [mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul]
      exact hclosed _ ih
  obtain ⟨a, b, hab, heq⟩ :=
    Set.Finite.exists_lt_map_eq_of_forall_mem hall ((minpoly ℚ α).rootSet_finite ℂ)
  apply hroot
  rw [isOfFinOrder_iff_pow_eq_one]
  have hlt : p ^ a < p ^ b := Nat.pow_lt_pow_right hp hab
  refine ⟨p ^ b - p ^ a, Nat.sub_pos_of_lt hlt, ?_⟩
  have hsplit : α ^ (p ^ b) = α ^ (p ^ a) * α ^ (p ^ b - p ^ a) := by
    rw [← pow_add, Nat.add_sub_cancel' hlt.le]
  rw [← heq] at hsplit
  have hne : α ^ (p ^ a) ≠ 0 := pow_ne_zero _ hα0
  have := mul_left_cancel₀ hne (hsplit.symm.trans (mul_one _).symm)
  exact this

/-! ### The Frobenius congruence -/

/-- For a prime `p` and `P ∈ ℤ[X]`, `P(X ^ p) = P(X) ^ p + p * g(X)` for some `g ∈ ℤ[X]`. -/
private theorem exists_expand_eq_pow_add (P : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    ∃ g : ℤ[X], expand ℤ p P = P ^ p + C (p : ℤ) * g := by
  have := Fact.mk hp
  have hmod : (expand ℤ p P - P ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, map_expand, Polynomial.map_pow, ZMod.expand_card, sub_self]
  have hdvd : C (p : ℤ) ∣ expand ℤ p P - P ^ p := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun q => q.coeff i) hmod
    simp only [coeff_map, coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  obtain ⟨g, hg⟩ := hdvd
  exact ⟨g, by rw [← hg]; ring⟩

/-- The product of the absolute values of the values of an integer polynomial `g` at the complex
roots of a monic integer polynomial `P` is at least `1` when none of these values vanishes. -/
private theorem one_le_prod_norm_roots_eval (P g : ℤ[X]) (hP : P.Monic)
    (hne : ∀ x ∈ (P.map (Int.castRingHom ℂ)).roots, (g.map (Int.castRingHom ℂ)).eval x ≠ 0) :
    1 ≤ ((P.map (Int.castRingHom ℂ)).roots.map
      fun x => ‖(g.map (Int.castRingHom ℂ)).eval x‖).prod := by
  have h0 : ((P.map (Int.castRingHom ℂ)).roots.map
      fun x => (g.map (Int.castRingHom ℂ)).eval x).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp h
    exact hne x hx hx0
  have := one_le_norm_prod_roots_eval P g hP h0
  simpa only [Multiset.norm_prod, Multiset.map_map, Function.comp_def] using this

private noncomputable def crossProduct (P : ℤ[X]) (p : ℕ) : ℝ :=
  ((P.map (Int.castRingHom ℂ)).roots.map fun x =>
    ‖(P.map (Int.castRingHom ℂ)).eval (x ^ p)‖).prod

private theorem prime_bound {α : ℂ} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hroot : ¬IsOfFinOrder α) {P : ℤ[X]} (hP : P.Monic)
    (hPf : P.map (Int.castRingHom ℚ) = minpoly ℚ α) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ P.natDegree ≤ crossProduct P p := by
  let R := (P.map (Int.castRingHom ℂ)).roots
  have hRdef : (P.map (Int.castRingHom ℂ)).roots = R := rfl
  have hRcard : R.card = P.natDegree := by
    rw [← hRdef, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hP.natDegree_map]
  have hPeval (x : ℂ) : (P.map (Int.castRingHom ℂ)).eval x = aeval x (minpoly ℚ α) := by
    rw [← hPf, ← eval_map_algebraMap, Polynomial.map_map, RingHom.ext_int
      ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  have hRmem (x : ℂ) : x ∈ R ↔ aeval x (minpoly ℚ α) = 0 := by
    rw [← hRdef, mem_roots (hP.map _).ne_zero, IsRoot.def, hPeval]
  have hPxp : ∀ x ∈ R, aeval (x ^ p) (minpoly ℚ α) ≠ 0 := fun x hx =>
    aeval_pow_ne_zero hα0 hroot hα.isIntegral hp.two_le ((hRmem x).mp hx)
  obtain ⟨g, hg⟩ := exists_expand_eq_pow_add P hp
  have hPxp_eval : ∀ x ∈ R, (P.map (Int.castRingHom ℂ)).eval (x ^ p) =
      (p : ℂ) * (g.map (Int.castRingHom ℂ)).eval x := by
    intro x hx
    have h1 : (P.map (Int.castRingHom ℂ)).eval (x ^ p) =
        ((expand ℤ p P).map (Int.castRingHom ℂ)).eval x := by
      rw [map_expand, expand_eval]
    have hx' : (P.map (Int.castRingHom ℂ)).eval x = 0 := by
      rw [hPeval]
      exact (hRmem x).mp hx
    rw [h1, hg, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C,
      eval_add, eval_pow, eval_mul, eval_C, hx', zero_pow hp.ne_zero, zero_add]
    simp
  have hg1 : 1 ≤ (R.map fun x => ‖(g.map (Int.castRingHom ℂ)).eval x‖).prod := by
    have h := one_le_prod_norm_roots_eval P g hP (fun x hx => by
      have hx' : x ∈ R := hRdef ▸ hx
      intro h0
      apply hPxp x hx'
      rw [← hPeval, hPxp_eval x hx', h0, mul_zero])
    rwa [hRdef] at h
  have hA3eq : (R.map fun x => ‖(P.map (Int.castRingHom ℂ)).eval (x ^ p)‖).prod =
      (p : ℝ) ^ P.natDegree * (R.map fun x => ‖(g.map (Int.castRingHom ℂ)).eval x‖).prod := by
    have hmap : (R.map fun x => ‖(P.map (Int.castRingHom ℂ)).eval (x ^ p)‖) =
        R.map fun x => (p : ℝ) * ‖(g.map (Int.castRingHom ℂ)).eval x‖ :=
      Multiset.map_congr rfl fun x hx => by
        rw [hPxp_eval x hx, norm_mul, Complex.norm_natCast]
    rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hRcard]
  rw [crossProduct, hRdef, hA3eq]
  exact le_mul_of_one_le_right (by positivity) hg1

private theorem sum_log_bound {α : ℂ} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hroot : ¬IsOfFinOrder α) {P : ℤ[X]} (hP : P.Monic)
    (hPf : P.map (Int.castRingHom ℚ) = minpoly ℚ α)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    P.natDegree * (∑ p ∈ s, Real.log p) ≤ ∑ p ∈ s, Real.log (crossProduct P p) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← Real.log_pow]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hs p hp).pos
  exact Real.log_le_log (pow_pos hp0 _) (prime_bound hα hα0 hroot hP hPf (hs p hp))

private theorem log_degree_pos {d : ℕ} (hd : 3 ≤ d) : 1 < Real.log d := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_three.trans_le h)

private theorem scale_le_one {d : ℕ} (hd : 3 ≤ d) : dobrowolskiScale d ≤ 1 := by
  have h := log_degree_pos hd
  have h' := zero_lt_one.trans h
  exact pow_le_one₀ (div_nonneg (Real.log_pos h).le h'.le)
    ((div_le_one h').mpr (by linarith [Real.log_le_sub_one_of_pos h']))

private theorem nonmonic_bound {α : ℂ} (hd : 3 ≤ (minpoly ℚ α).natDegree)
    (hm : ¬(positivePrimitiveIntMinpoly α).Monic) :
    1 + dobrowolskiScale (minpoly ℚ α).natDegree ≤ algebraicMahlerMeasure α := by
  have hlc := positivePrimitiveIntMinpoly_leadingCoeff_pos α
  change (positivePrimitiveIntMinpoly α).leadingCoeff ≠ 1 at hm
  have h2 : (2 : ℤ) ≤ (positivePrimitiveIntMinpoly α).leadingCoeff := by omega
  calc
    _ ≤ (2 : ℝ) := by linarith [scale_le_one hd]
    _ ≤ ((positivePrimitiveIntMinpoly α).leadingCoeff : ℝ) := by exact_mod_cast h2
    _ = ‖(positivePrimitiveIntMinpoly α).leadingCoeff‖ := by
      rw [Int.norm_eq_abs, abs_of_pos (by exact_mod_cast hlc)]
    _ ≤ algebraicMahlerMeasure α :=
      Polynomial.leadingCoeff_le_mapMahlerMeasure _ _ Complex.isometry_intCast

private theorem map_eq_minpoly {α : ℂ} (hα : IsAlgebraic ℚ α)
    (hPm : (positivePrimitiveIntMinpoly α).Monic) :
    (positivePrimitiveIntMinpoly α).map (Int.castRingHom ℚ) = minpoly ℚ α := by
  have hPdeg := positivePrimitiveIntMinpoly_natDegree_eq α
  have hint : IsIntegral ℚ α := hα.isIntegral
  have hroot0 : aeval α ((positivePrimitiveIntMinpoly α).map (Int.castRingHom ℚ)) = 0 := by
    have h := positivePrimitiveIntMinpoly_eval₂_at α hα
    rw [aeval_def, eval₂_map]
    convert h using 2
    exact RingHom.ext_int _ _
  have hdvd := minpoly.dvd ℚ α hroot0
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hPm.map _) hdvd
    (by rw [hPm.natDegree_map, hPdeg])

-- Here t is the weight of the original roots, and each prime-power block has weight one.
private def HasPrimeEstimate (α : ℂ) : Prop :=
  let P := positivePrimitiveIntMinpoly α
  let d := P.natDegree
  ∃ (s : Finset ℕ) (t : ℝ), (∀ p ∈ s, Nat.Prime p) ∧ 0 < t ∧
    let A := (t ^ 2 + s.card) * (Real.log (d * (t + s.card)) + 4)
    let B := 2 * (t + s.card) * (t + ∑ p ∈ s, (p : ℝ))
    A + B * dobrowolskiScale d ≤ 2 * t * ∑ p ∈ s, Real.log p ∧
    2 * t * (∑ p ∈ s, Real.log (crossProduct P p)) ≤
      d * (A + B * Real.log (algebraicMahlerMeasure α))

private theorem bound_of_estimate {α : ℂ} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hroot : ¬IsOfFinOrder α) (hd : 3 ≤ (minpoly ℚ α).natDegree)
    (hm : (positivePrimitiveIntMinpoly α).Monic) (he : HasPrimeEstimate α) :
    1 + dobrowolskiScale (minpoly ℚ α).natDegree ≤ algebraicMahlerMeasure α := by
  obtain ⟨s, t, hs, ht, hsize, hupper⟩ := he
  have hlower := sum_log_bound hα hα0 hroot hm (map_eq_minpoly hα hm) s hs
  let d := (positivePrimitiveIntMinpoly α).natDegree
  have hd' : 3 ≤ d := by unfold d; rwa [positivePrimitiveIntMinpoly_natDegree_eq]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let A := (t ^ 2 + s.card) * (Real.log (d * (t + s.card)) + 4)
  let B := 2 * (t + s.card) * (t + ∑ p ∈ s, (p : ℝ))
  have hB : 0 < B := by unfold B; positivity
  have h : (d : ℝ) * (A + B * dobrowolskiScale d) ≤
      d * (A + B * Real.log (algebraicMahlerMeasure α)) := by
    calc
      _ ≤ d * (2 * t * ∑ p ∈ s, Real.log p) := mul_le_mul_of_nonneg_left hsize hd0.le
      _ = 2 * t * (d * ∑ p ∈ s, Real.log p) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ 2 * t)).trans hupper
  have hscale := le_of_mul_le_mul_left (le_of_add_le_add_left
    (le_of_mul_le_mul_left h hd0)) hB
  rw [← positivePrimitiveIntMinpoly_natDegree_eq]
  have hM := zero_lt_one.trans_le (one_le_algebraicMahlerMeasure α)
  linarith [Real.log_le_sub_one_of_pos hM]

private def EventualEstimate : Prop :=
  ∃ D : ℕ, 3 ≤ D ∧ ∀ α : ℂ, IsAlgebraic ℚ α → α ≠ 0 → ¬IsOfFinOrder α →
    D ≤ (minpoly ℚ α).natDegree → (positivePrimitiveIntMinpoly α).Monic →
    HasPrimeEstimate α

private theorem coefficient_of_estimate (he : EventualEstimate) :
    IsAsymptoticDobrowolskiCoefficient 1 := by
  obtain ⟨D, hD, he⟩ := he
  intro ε hε
  refine ⟨D, hD, ?_⟩
  intro α hα hα0 hroot hd
  have hd' := hD.trans hd
  have hscale := dobrowolskiScale_pos hd'
  have hb : 1 + dobrowolskiScale (minpoly ℚ α).natDegree ≤ algebraicMahlerMeasure α := by
    by_cases hm : (positivePrimitiveIntMinpoly α).Monic
    · exact bound_of_estimate hα hα0 hroot hd' hm (he α hα hα0 hroot hd hm)
    · exact nonmonic_bound hd' hm
  linarith [mul_pos hε hscale]

/-! ### A weighted bound for logarithmic distances -/

open scoped ComplexConjugate

-- The logarithmic kernel on the open disk is negative semidefinite.
private theorem disk_energy {ι : Type*} (s : Finset ι) (z : ι → ℂ) (w : ι → ℝ)
    (hz : ∀ i ∈ s, ‖z i‖ < 1) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * Real.log ‖1 - z i * conj (z j)‖) ≤ 0 := by
  have hseries (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      HasSum (fun n : ℕ => w i * w j * ((z i * conj (z j)) ^ n / n).re)
        (-(w i * w j * Real.log ‖1 - z i * conj (z j)‖)) := by
    have h : ‖z i * conj (z j)‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hz j hj).le).trans_lt (hz i hi)
    simpa only [Complex.neg_re, Complex.log_re, mul_neg] using
      (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log h)).mul_left (w i * w j)
  have hs := hasSum_sum (s := s) fun i hi => hasSum_sum (s := s) (hseries i hi)
  simp only [Finset.sum_neg_distrib] at hs
  apply neg_nonneg.mp
  refine hasSum_le (fun n => ?_) hasSum_zero hs
  let u (i : ι) : ℂ := w i * z i ^ n
  have heq : (∑ i ∈ s, ∑ j ∈ s, w i * w j * ((z i * conj (z j)) ^ n / n).re) =
      ((∑ i ∈ s, u i) * conj (∑ i ∈ s, u i) / n).re := by
    rw [map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hr (a : ℝ) (b : ℂ) : a * b.re = ((a : ℂ) * b).re := by simp [Complex.mul_re]
    rw [hr]
    congr 1
    simp only [u, map_mul, Complex.conj_ofReal, map_pow, mul_pow, Complex.ofReal_mul]
    ring
  change 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((z i * conj (z j)) ^ n / n).re
  rw [heq, Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

private theorem kernel_dist (x y : ℂ) (D : ℝ) (hD : 0 < D)
    (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D) :
    ‖x - y‖ ≤ D * ‖1 - x * conj y / (D : ℂ) ^ 2‖ := by
  have h : ‖x - y‖ * D ≤ ‖(D : ℂ) ^ 2 - x * conj y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub]
    have hxy := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg x) hx 2))
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg y) hy 2))
    simp only [map_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD,
      ← Complex.sq_norm, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, sq] at *
    nlinarith only [hxy]
  have hne : (D : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hD.ne')
  rw [← div_self hne, ← sub_div, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hD, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left h hD.le using 1
  ring

private theorem weighted_dist_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℂ)
    (w A : ι → ℝ)
    (hx : Set.InjOn x s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hA : ∀ i ∈ s, 1 ≤ A i) (hxA : ∀ i ∈ s, ‖x i‖ ≤ A i)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ i ∈ s, 1 ≤ (1 - δ) * A i) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j *
      (if i = j then Real.log δ else Real.log ‖x i - x j‖)) ≤
      2 * (∑ i ∈ s, w i) * ∑ i ∈ s, w i * Real.log (A i) := by
  classical
  let z (i : ι) : ℂ := x i / (A i : ℂ) ^ 2
  have hp (i) (hi : i ∈ s) := zero_lt_one.trans_le (hA i hi)
  have hz (i) (hi : i ∈ s) : ‖z i‖ ≤ 1 - δ := by
    have h := hp i hi
    unfold z
    rw [norm_div, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h, div_le_iff₀ (by positivity)]
    rw [sq, ← mul_assoc]
    exact (hxA i hi).trans (le_mul_of_one_le_left h.le (hgap i hi))
  have hz' (i) (hi : i ∈ s) : ‖z i‖ < 1 := (hz i hi).trans_lt (by linarith)
  have hpair (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      (if i = j then Real.log δ else Real.log ‖x i - x j‖) ≤
        Real.log (A i) + Real.log (A j) + Real.log ‖1 - z i * conj (z j)‖ := by
    have hD := mul_pos (hp i hi) (hp j hj)
    have hl : δ ≤ ‖1 - z i * conj (z j)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (z i * conj (z j))
      rw [norm_one, norm_mul, RCLike.norm_conj] at h
      linarith [mul_le_of_le_one_right (norm_nonneg (z i)) (hz' j hj).le, hz i hi]
    split
    · exact (Real.log_le_log hδ hl).trans (le_add_of_nonneg_left
        (add_nonneg (Real.log_nonneg (hA i hi)) (Real.log_nonneg (hA j hj))))
    next hne =>
      rw [← Real.log_mul (hp i hi).ne' (hp j hj).ne',
        ← Real.log_mul hD.ne' (hδ.trans_le hl).ne']
      apply Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (hx hi hj h))))
      have h := kernel_dist (x i) (x j) _ hD
        ((hxA i hi).trans (le_mul_of_one_le_right (hp i hi).le (hA j hj)))
        ((hxA j hj).trans (le_mul_of_one_le_left (hp j hj).le (hA i hi)))
      simpa only [z, map_div₀, map_pow, Complex.conj_ofReal, div_mul_div_comm,
        Complex.ofReal_mul, mul_pow] using h
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j *
        (Real.log (A i) + Real.log (A j) + Real.log ‖1 - z i * conj (z j)‖) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hpair i hi j hj) (mul_nonneg (hw i hi) (hw j hj))
    _ = 2 * (∑ i ∈ s, w i) * (∑ i ∈ s, w i * Real.log (A i)) +
        ∑ i ∈ s, ∑ j ∈ s, w i * w j * Real.log ‖1 - z i * conj (z j)‖ := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [two_mul, add_mul, mul_comm (∑ i ∈ s, w i) (∑ i ∈ s, w i * Real.log (A i))]
      conv_rhs => rhs; rw [mul_comm]
      simp only [Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> rw [Finset.sum_comm] <;>
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;> ring
    _ ≤ _ := add_le_of_nonpos_right (disk_energy s z w hz')

private noncomputable def energy {ι : Type*} (s : Finset ι) (x : ι → ℂ) (w : ι → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * Real.log ‖x i - x j‖

private theorem energy_le {ι : Type*} (s : Finset ι) (x : ι → ℂ) (w : ι → ℝ)
    (hx : Set.InjOn x s) (hw : ∀ i ∈ s, 1 ≤ w i) {W : ℝ} (hW : 2 ≤ W)
    (hs : ∑ i ∈ s, w i = W) :
    energy s x w ≤ (∑ i ∈ s, w i ^ 2) * (Real.log W + 4) +
      2 * W * ∑ i ∈ s, w i * Real.log (max 1 ‖x i‖) := by
  classical
  have hW0 : 0 < W := by linarith
  let c := 1 + 2 / W
  let A (i : ι) := c * max 1 ‖x i‖
  have hc : 1 ≤ c := by unfold c; apply le_add_of_nonneg_right; positivity
  have hc0 := zero_lt_one.trans_le hc
  have hA (i : ι) : max 1 ‖x i‖ ≤ A i :=
    le_mul_of_one_le_left (by positivity) hc
  have hgap (i : ι) : 1 ≤ (1 - W⁻¹) * A i := by
    have h : 1 ≤ (1 - W⁻¹) * c := by
      unfold c
      field_simp
      nlinarith
    rw [show A i = c * max 1 ‖x i‖ from rfl, ← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h (le_max_left _ _)
  have hw0 (i) (hi : i ∈ s) := zero_le_one.trans (hw i hi)
  have h := weighted_dist_bound s x w A hx hw0
    (fun i _ => (le_max_left _ _).trans (hA i)) (fun i _ => (le_max_right _ _).trans (hA i))
    (inv_pos.mpr hW0) (fun i _ => hgap i)
  have hdiag (i) (hi : i ∈ s) :
      (∑ j ∈ s, w i * w j * (if i = j then Real.log W⁻¹ else Real.log ‖x i - x j‖)) =
      (∑ j ∈ s, w i * w j * Real.log ‖x i - x j‖) - w i ^ 2 * Real.log W := by
    rw [sub_eq_add_neg, ← sub_eq_iff_eq_add']
    simp only [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [sq]
    · intro j _ hj
      simp [Ne.symm hj]
  have hsum : (∑ i ∈ s, w i * Real.log (A i)) =
      W * Real.log c + ∑ i ∈ s, w i * Real.log (max 1 ‖x i‖) := by
    have hl (i : ι) := Real.log_mul hc0.ne' (show max 1 ‖x i‖ ≠ 0 by positivity)
    simp only [A, hl,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, hsum] at h
  have hc' : W * Real.log c ≤ 2 := by
    calc
      _ ≤ W * (c - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hc0) hW0.le
      _ = 2 := by unfold c; field_simp; ring
  have hsq : W ≤ ∑ i ∈ s, w i ^ 2 := by
    rw [← hs]
    exact Finset.sum_le_sum fun i hi => by nlinarith [hw i hi]
  unfold energy
  linarith [mul_le_mul_of_nonneg_left hc' hW0.le]

/-! ### Applying the bound to blocks of conjugate powers -/

private noncomputable def nodes (u : ℕ × ℂ) := u.2 ^ u.1

private noncomputable def weight (t : ℝ) (u : ℕ × ℂ) := if u.1 = 1 then t else 1

private theorem block_estimate {α : ℂ} {R : Finset ℂ} {s : Finset ℕ} {t : ℝ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : 1 ≤ t)
    (hd : 3 ≤ R.card)
    (hR : ∑ z ∈ R, Real.log (max 1 ‖z‖) = Real.log (algebraicMahlerMeasure α))
    (hinj : Set.InjOn nodes ↑((insert 1 s) ×ˢ R)) :
    energy ((insert 1 s) ×ˢ R) nodes (weight t) ≤
      R.card * ((t ^ 2 + s.card) * (Real.log (R.card * (t + s.card)) + 4) +
        2 * (t + s.card) * (t + ∑ p ∈ s, (p : ℝ)) * Real.log (algebraicMahlerMeasure α)) := by
  classical
  have h1 : 1 ∉ s := fun h => (hs 1 h).ne_one rfl
  have hw (u : ℕ × ℂ) (_ : u ∈ (insert 1 s) ×ˢ R) : 1 ≤ weight t u := by
    unfold weight
    split <;> first | rfl | exact ht
  have hsum : ∑ u ∈ (insert 1 s) ×ˢ R, weight t u = R.card * (t + s.card) := by
    rw [Finset.sum_product, Finset.sum_insert h1]
    simp only [weight, ite_true, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl
      (g := fun _ : ℕ => (R.card : ℝ)) (fun p hp => by simp [(hs p hp).ne_one])]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hsq : ∑ u ∈ (insert 1 s) ×ˢ R, weight t u ^ 2 = R.card * (t ^ 2 + s.card) := by
    rw [Finset.sum_product, Finset.sum_insert h1]
    simp only [weight, ite_true, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl
      (g := fun _ : ℕ => (R.card : ℝ)) (fun p hp => by simp [(hs p hp).ne_one])]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hm (p : ℕ) (z : ℂ) :
      Real.log (max 1 ‖z ^ p‖) = p * Real.log (max 1 ‖z‖) := by
    rw [norm_pow, ← Real.log_pow]
    rcases le_total ‖z‖ 1 with h | h
    · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) h)]
    · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  have hheight : ∑ u ∈ (insert 1 s) ×ˢ R, weight t u * Real.log (max 1 ‖nodes u‖) =
      (t + ∑ p ∈ s, (p : ℝ)) * Real.log (algebraicMahlerMeasure α) := by
    rw [Finset.sum_product, Finset.sum_insert h1, add_mul, Finset.sum_mul]
    congr 1
    · simp only [nodes, weight, ite_true, pow_one, ← Finset.mul_sum, hR]
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [nodes, weight, (hs p hp).ne_one, ite_false, one_mul, hm, ← Finset.mul_sum, hR]
  have hd' : (3 : ℝ) ≤ R.card := by exact_mod_cast hd
  have hW : 2 ≤ (R.card : ℝ) * (t + s.card) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) s.card]
  have h := energy_le _ _ _ hinj hw hW hsum
  rw [hsq, hheight] at h
  exact h.trans_eq (by ring)

/-- If the `p`-th powers of the conjugates of an algebraic integer `α` are distinct, they are the
complex roots of a monic integer polynomial (the minimal polynomial of `α ^ p` over `ℤ`). -/
private theorem exists_pow_poly (α : ℂ) (hαZ : IsIntegral ℤ α) {p : ℕ}
    (hnodup : (((minpoly ℚ α).aroots ℂ).map (· ^ p)).Nodup) :
    ∃ Q : ℤ[X], Q.Monic ∧
      (Q.map (Int.castRingHom ℂ)).roots = ((minpoly ℚ α).aroots ℂ).map (· ^ p) := by
  have hαQ : IsIntegral ℚ α := hαZ.tower_top
  have hβZ : IsIntegral ℤ (α ^ p) := hαZ.pow p
  refine ⟨minpoly ℤ (α ^ p), minpoly.monic hβZ, ?_⟩
  have hQQ : (minpoly ℤ (α ^ p)).map (algebraMap ℤ ℚ) = minpoly ℚ (α ^ p) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβZ).symm
  have hQC : (minpoly ℤ (α ^ p)).map (Int.castRingHom ℂ) =
      (minpoly ℚ (α ^ p)).map (algebraMap ℚ ℂ) := by
    rw [← hQQ, Polynomial.map_map]
    congr 1
  rw [hQC, ← aroots_def]
  symm
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset hnodup]
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hw
    rw [mem_aroots] at hx ⊢
    refine ⟨minpoly.ne_zero hβZ.tower_top, ?_⟩
    have hdvd : minpoly ℚ α ∣ expand ℚ p (minpoly ℚ (α ^ p)) :=
      minpoly.dvd ℚ α (by rw [expand_aeval]; exact minpoly.aeval ℚ (α ^ p))
    obtain ⟨q, hq⟩ := hdvd
    rw [← expand_aeval, hq, map_mul, hx.2, zero_mul]
  · rw [Multiset.card_map]
    have := IntermediateField.adjoin.finiteDimensional hαQ
    have hmem : α ^ p ∈ IntermediateField.adjoin ℚ {α} :=
      pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) p
    have hdeg := minpoly.natDegree_le (A := ℚ) (⟨α ^ p, hmem⟩ : IntermediateField.adjoin ℚ {α})
    rw [IntermediateField.minpoly_eq, IntermediateField.adjoin.finrank hαQ] at hdeg
    have hsp := IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ ℂ))
    calc ((minpoly ℚ (α ^ p)).aroots ℂ).card
        ≤ ((minpoly ℚ (α ^ p)).map (algebraMap ℚ ℂ)).natDegree := card_roots' _
      _ ≤ (minpoly ℚ (α ^ p)).natDegree := natDegree_map_le
      _ ≤ (minpoly ℚ α).natDegree := hdeg
      _ = ((minpoly ℚ α).aroots ℂ).card := by
          rw [aroots_def, ← hsp.natDegree_eq_card_roots, natDegree_map]

/-! ### Resultants within and between blocks -/

private noncomputable def interaction (R : Finset ℂ) (p q : ℕ) :=
  ∑ x ∈ R, ∑ y ∈ R, Real.log ‖x ^ p - y ^ q‖

private theorem interaction_symm (R : Finset ℂ) (p q : ℕ) :
    interaction R p q = interaction R q p := by
  unfold interaction
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [norm_sub_rev]

private theorem eval_log {R : Finset ℂ} {p : ℕ} {g : ℤ[X]}
    (h : ∀ x ∈ R, (g.map (Int.castRingHom ℂ)).eval (x ^ p) ≠ 0) :
    Real.log ((R.val.map fun x => ‖(g.map (Int.castRingHom ℂ)).eval (x ^ p)‖).prod) =
      ∑ x ∈ R, Real.log ‖(g.map (Int.castRingHom ℂ)).eval (x ^ p)‖ := by
  rw [Finset.prod_map_val, Real.log_prod]
  exact fun x hx => norm_ne_zero_iff.mpr (h x hx)

private theorem interaction_nonneg {R : Finset ℂ} {p q : ℕ} {P Q : ℤ[X]}
    (hP : P.Monic) (hQ : Q.Monic)
    (hp : (P.map (Int.castRingHom ℂ)).roots = R.val.map (· ^ p))
    (hq : (Q.map (Int.castRingHom ℂ)).roots = R.val.map (· ^ q))
    (hinj : ∀ x ∈ R, ∀ y ∈ R, x ^ p = y ^ q → p = q ∧ x = y) :
    0 ≤ interaction R p q := by
  classical
  let g := if p = q then derivative Q else Q
  have hprod : Q.map (Int.castRingHom ℂ) = ∏ y ∈ R, (X - C (y ^ q)) := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hQ.map _), hq, Multiset.map_map]
    rfl
  let T (x : ℂ) := if p = q then R.erase x else R
  have heval (x : ℂ) (hx : x ∈ R) :
      (g.map (Int.castRingHom ℂ)).eval (x ^ p) = ∏ y ∈ T x, (x ^ p - y ^ q) := by
    unfold g T
    split
    next he =>
      rw [← derivative_map, hprod, ← Finset.mul_prod_erase R _ hx, derivative_mul, he]
      simp [eval_prod, -map_pow]
    next => simp [hprod, eval_prod]
  have hne (x : ℂ) (hx : x ∈ R) (y : ℂ) (hy : y ∈ T x) : x ^ p - y ^ q ≠ 0 := by
    apply sub_ne_zero.mpr
    unfold T at hy
    split at hy
    · exact fun h => (Finset.mem_erase.mp hy).1
        (hinj x hx y (Finset.mem_erase.mp hy).2 h).2.symm
    next h => exact fun he => h (hinj x hx y hy he).1
  have h0 (x : ℂ) (hx : x ∈ R) : (g.map (Int.castRingHom ℂ)).eval (x ^ p) ≠ 0 := by
    rw [heval x hx]
    exact Finset.prod_ne_zero_iff.mpr (hne x hx)
  have h := one_le_prod_norm_roots_eval P g hP (by
    rw [hp]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact h0 x hx)
  rw [hp, Multiset.map_map] at h
  have hl := Real.log_nonneg h
  simp only [Function.comp_def, eval_log h0] at hl
  refine hl.trans_eq (Finset.sum_congr rfl fun x hx => ?_)
  rw [heval x hx, norm_prod, Real.log_prod (fun y hy => norm_ne_zero_iff.mpr (hne x hx y hy))]
  unfold T
  split
  next he =>
    rw [Finset.sum_erase_eq_sub (f := fun y => Real.log ‖x ^ p - y ^ q‖) hx, he]
    simp
  next => rfl

private theorem energy_lower {R : Finset ℂ} {s : Finset ℕ} {P : ℤ[X]} {t : ℝ}
    (hP : P.Monic) (hR : (P.map (Int.castRingHom ℂ)).roots = R.val)
    (hs : ∀ p ∈ s, Nat.Prime p)
    (hinj : Set.InjOn nodes ↑((insert 1 s) ×ˢ R))
    (hpol : ∀ p ∈ insert 1 s, ∃ Q : ℤ[X], Q.Monic ∧
      (Q.map (Int.castRingHom ℂ)).roots = R.val.map (· ^ p)) :
    2 * t * (∑ p ∈ s, Real.log (crossProduct P p)) ≤
      energy ((insert 1 s) ×ˢ R) nodes (weight t) := by
  have h1 : 1 ∉ s := fun h => (hs 1 h).ne_one rfl
  have he (p) (hp : p ∈ insert 1 s) (q) (hq : q ∈ insert 1 s)
      (x) (hx : x ∈ R) (y) (hy : y ∈ R) (h : x ^ p = y ^ q) : p = q ∧ x = y :=
    Prod.mk.inj (hinj (x₁ := (p, x)) (x₂ := (q, y)) (Finset.mem_product.mpr ⟨hp, hx⟩)
      (Finset.mem_product.mpr ⟨hq, hy⟩) h)
  have hnn (p) (hp : p ∈ insert 1 s) (q) (hq : q ∈ insert 1 s) :
      0 ≤ interaction R p q := by
    obtain ⟨A, hA, ha⟩ := hpol p hp
    obtain ⟨B, hB, hb⟩ := hpol q hq
    exact interaction_nonneg hA hB ha hb (he p hp q hq)
  have hcross (p) (hp : p ∈ s) : interaction R p 1 = Real.log (crossProduct P p) := by
    have h0 (x) (hx : x ∈ R) : (P.map (Int.castRingHom ℂ)).eval (x ^ p) ≠ 0 := by
      intro h
      have hmem := (mem_roots (hP.map _).ne_zero).mpr h
      rw [hR] at hmem
      exact (hs p hp).ne_one (he p (Finset.mem_insert_of_mem hp) 1
        (Finset.mem_insert_self _ _) x hx _ hmem (pow_one _).symm).1
    rw [crossProduct, hR, eval_log h0]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hprod := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hP.map
      (Int.castRingHom ℂ)) (x ^ p)
    rw [hR, Finset.prod_map_val] at hprod
    rw [hprod, norm_prod, Real.log_prod]
    · simp
    · intro y hy
      exact norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mp (hprod ▸ h0 x hx) y hy)
  let f (p : ℕ) : ℝ := if p = 1 then t else 1
  have hid : energy ((insert 1 s) ×ˢ R) nodes (weight t) =
      ∑ p ∈ insert 1 s, ∑ q ∈ insert 1 s, f p * f q * interaction R p q := by
    unfold energy
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finset.sum_product, interaction, Finset.mul_sum, f, weight, nodes]
    rw [Finset.sum_comm]
  rw [hid, Finset.sum_insert h1, Finset.sum_insert h1]
  have ha : ∑ q ∈ s, f 1 * f q * interaction R 1 q =
      t * ∑ q ∈ s, Real.log (crossProduct P q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [interaction_symm, hcross q hq]
    simp [f, (hs q hq).ne_one]
  rw [ha, two_mul, add_mul]
  apply add_le_add
  · exact le_add_of_nonneg_left (mul_nonneg (mul_self_nonneg _)
      (hnn _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_self _ _)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.sum_insert h1, hcross p hp]
  apply le_add_of_le_of_nonneg
  · simp [f, (hs p hp).ne_one]
  · refine Finset.sum_nonneg fun q hq => mul_nonneg ?_
      (hnn _ (Finset.mem_insert_of_mem hp) _ (Finset.mem_insert_of_mem hq))
    simp [f, (hs p hp).ne_one, (hs q hq).ne_one]

private def Suitable (d : ℕ) (s : Finset ℕ) (t : ℝ) : Prop :=
  (∀ p ∈ s, Nat.Prime p) ∧ 1 ≤ t ∧
  (t ^ 2 + s.card) * (Real.log (d * (t + s.card)) + 4) +
    2 * (t + s.card) * (t + ∑ p ∈ s, (p : ℝ)) * dobrowolskiScale d ≤
      2 * t * ∑ p ∈ s, Real.log p

private theorem estimate_of_suitable {α : ℂ} (hα : IsAlgebraic ℚ α)
    (hm : (positivePrimitiveIntMinpoly α).Monic) (hd : 3 ≤ (minpoly ℚ α).natDegree)
    {s : Finset ℕ} {t : ℝ} (hs : Suitable (minpoly ℚ α).natDegree s t)
    (hinj : Set.InjOn nodes ↑((insert 1 s) ×ˢ ((minpoly ℚ α).aroots ℂ).toFinset)) :
    HasPrimeEstimate α := by
  classical
  let P := positivePrimitiveIntMinpoly α
  let R := ((minpoly ℚ α).aroots ℂ).toFinset
  have hval : R.val = (minpoly ℚ α).aroots ℂ := by
    unfold R
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self]
    exact nodup_roots (minpoly.irreducible hα.isIntegral).separable.map
  have hR : (P.map (Int.castRingHom ℂ)).roots = R.val := by
    rw [hval, aroots_def, ← map_eq_minpoly hα hm, Polynomial.map_map]
    congr 2
  have hcard : R.card = P.natDegree := by
    rw [← Finset.card_val, ← hR, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      show (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree from hm.natDegree_map _]
  have hd' : P.natDegree = (minpoly ℚ α).natDegree := positivePrimitiveIntMinpoly_natDegree_eq α
  have hheight : ∑ z ∈ R, Real.log (max 1 ‖z‖) = Real.log (algebraicMahlerMeasure α) := by
    change _ = Real.log (P.map (Int.castRingHom ℂ)).mahlerMeasure
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hm.map _).leadingCoeff, norm_one,
      one_mul, hR, Finset.prod_map_val, Real.log_prod (fun z _ => by positivity)]
  obtain ⟨hp, ht, hsize⟩ := hs
  have hαZ : IsIntegral ℤ α :=
    ⟨P, hm, by rw [algebraMap_int_eq]; exact positivePrimitiveIntMinpoly_eval₂_at α hα⟩
  have hpol (p) (h : p ∈ insert 1 s) :
      ∃ Q : ℤ[X], Q.Monic ∧ (Q.map (Int.castRingHom ℂ)).roots = R.val.map (· ^ p) := by
    have hn : (R.val.map (· ^ p)).Nodup := by
      refine Multiset.Nodup.map_on ?_ R.nodup
      intro x hx y hy he
      exact (Prod.mk.inj (hinj (x₁ := (p, x)) (x₂ := (p, y))
        (Finset.mem_product.mpr ⟨h, hx⟩) (Finset.mem_product.mpr ⟨h, hy⟩) he)).2
    rw [hval] at hn ⊢
    exact exists_pow_poly α hαZ hn
  have h := (energy_lower hm hR hp hinj hpol (t := t)).trans
    (block_estimate hp ht (by rwa [hcard, hd']) hheight hinj)
  rw [hcard] at h
  refine ⟨s, t, hp, zero_lt_one.trans_le ht, ?_, h⟩
  rwa [positivePrimitiveIntMinpoly_natDegree_eq]

/-! ### Primes that identify distinct conjugates -/

private noncomputable def conjugates (α : ℂ) := ((minpoly ℚ α).aroots ℂ).toFinset

private theorem transfer {α x y z : ℂ} (ha : IsAlgebraic ℚ α)
    (hx : x ∈ conjugates α) (hy : y ∈ conjugates α) (hz : z ∈ conjugates α)
    {p q : ℕ} (he : x ^ p = y ^ q) :
    ∃ w ∈ conjugates α, z ^ p = w ^ q ∧ (x ≠ y → z ≠ w) := by
  let R := conjugates α
  have hmin (a : ℂ) (h : a ∈ R) : minpoly ℚ α = minpoly ℚ a := by
    have hm := (mem_aroots.mp (Multiset.mem_toFinset.mp h)).2
    exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha.isIntegral) hm
      (minpoly.monic ha.isIntegral)
  have hK (a : ℂ) (h : a ∈ R) : IsIntegral ℚ a ∧
      ((minpoly ℚ a).map (algebraMap ℚ ℂ)).Splits := by
    refine ⟨⟨minpoly ℚ α, minpoly.monic ha.isIntegral, ?_⟩, IsAlgClosed.splits _⟩
    rw [← aeval_def]
    exact (mem_aroots.mp (Multiset.mem_toFinset.mp h)).2
  let L := IntermediateField.adjoin ℚ (R : Set ℂ)
  have hxL : x ∈ L := IntermediateField.subset_adjoin ℚ _ hx
  have hyL : y ∈ L := IntermediateField.subset_adjoin ℚ _ hy
  have hxz : aeval z (minpoly ℚ x) = 0 := by
    rw [← hmin x hx, hmin z hz]
    exact minpoly.aeval _ _
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval
    (S := (R : Set ℂ)) hK hxL hxz
  let b : L := ⟨y, hyL⟩
  refine ⟨φ b, Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨minpoly.ne_zero ha.isIntegral, ?_⟩),
    ?_, ?_⟩
  · rw [hmin y hy, ← show minpoly ℚ b = minpoly ℚ y from IntermediateField.minpoly_eq _,
      ← minpoly.algHom_eq φ φ.injective b]
    exact minpoly.aeval _ _
  · have hab : (⟨x, hxL⟩ : L) ^ p = b ^ q := Subtype.ext he
    rw [← hφ, ← map_pow, hab, map_pow]
  · intro h h'
    exact h (congrArg Subtype.val (φ.injective (hφ.trans h')))

private theorem fiber_size {α : ℂ} (ha : IsAlgebraic ℚ α)
    (h0 : ∀ x ∈ conjugates α, x ≠ 0) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬Set.InjOn (fun x : ℂ => x ^ p) (conjugates α))
    (x : ℂ) (hx : x ∈ conjugates α) :
    2 ^ s.card ≤ ((conjugates α).filter fun y => x ^ (∏ p ∈ s, p) = y ^ (∏ p ∈ s, p)).card := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.card_empty, pow_zero]
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  | @insert p s hp ih =>
    obtain ⟨hpp, hn⟩ := hs p (Finset.mem_insert_self _ _)
    unfold Set.InjOn at hn
    push Not at hn
    obtain ⟨a, ha', b, hb, he, hab⟩ := hn
    obtain ⟨z, hz, hxz, hne⟩ := transfer ha ha' hb hx he
    let n := ∏ q ∈ s, q
    have hs' := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hn : x ^ n ≠ z ^ n := by
      intro h
      have hcop : Nat.Coprime p n := hpp.coprime_iff_not_dvd.mpr (by
        intro hd
        obtain ⟨q, hq, hdq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
        exact hp (((Nat.prime_dvd_prime_iff_eq hpp (hs' q hq).1).mp hdq).symm ▸ hq))
      have hdiv (k : ℕ) (hk : x ^ k = z ^ k) : orderOf (x / z) ∣ k := by
        rw [orderOf_dvd_iff_pow_eq_one, div_pow, hk, div_self (pow_ne_zero k (h0 z hz))]
      have h1 : orderOf (x / z) ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (hdiv p hxz) (hdiv n h)
      exact hne hab ((div_eq_one_iff_eq (h0 z hz)).mp (by
        simpa using orderOf_dvd_iff_pow_eq_one.mp h1))
    let F (a : ℂ) := (conjugates α).filter fun y => a ^ n = y ^ n
    have hdis : Disjoint (F x) (F z) := by
      exact Finset.disjoint_left.mpr fun y hy hy' =>
        hn ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hy').2.symm)
    rw [Finset.card_insert_of_notMem hp, pow_succ, mul_two, Finset.prod_insert hp]
    refine (Nat.add_le_add (ih hs' x hx) (ih hs' z hz)).trans ?_
    rw [← Finset.card_union_of_disjoint hdis]
    apply Finset.card_le_card
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy, by rw [mul_comm, pow_mul, pow_mul, he]⟩
    · obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy, by
        rw [pow_mul, hxz, ← pow_mul, mul_comm, pow_mul, pow_mul, he]⟩

private theorem root_data {α : ℂ} (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0)
    (hr : ¬IsOfFinOrder α) (hm : (positivePrimitiveIntMinpoly α).Monic)
    (hd : 3 ≤ (minpoly ℚ α).natDegree) :
    (conjugates α).card = (minpoly ℚ α).natDegree ∧
    (∀ x ∈ conjugates α, x ≠ 0) ∧ ∃ z ∈ conjugates α, 1 < ‖z‖ ∧
      ∀ x ∈ conjugates α, ‖x‖ ≤ ‖z‖ := by
  classical
  let R := conjugates α
  have hval : R.val = (minpoly ℚ α).aroots ℂ := by
    unfold R conjugates
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self]
    exact nodup_roots (minpoly.irreducible ha.isIntegral).separable.map
  have hcard : R.card = (minpoly ℚ α).natDegree := by
    rw [← Finset.card_val, hval, aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      natDegree_map]
  refine ⟨hcard, ?_, ?_⟩
  · intro x hx h0
    have h := (mem_aroots.mp (Multiset.mem_toFinset.mp hx)).2
    rw [h0] at h
    have hX := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha.isIntegral) h
      (minpoly.monic ha.isIntegral)
    have hα := minpoly.aeval ℚ α
    rw [hX, minpoly.zero, aeval_X] at hα
    exact ha0 hα
  obtain ⟨z, hz, hmax⟩ := R.exists_max_image (fun x => ‖x‖)
    (Finset.card_pos.mp (by omega))
  refine ⟨z, hz, ?_, hmax⟩
  by_contra! h
  have hm' : algebraicMahlerMeasure α = 1 := by
    have hR : ((positivePrimitiveIntMinpoly α).map (Int.castRingHom ℂ)).roots = R.val := by
      rw [hval, aroots_def, ← map_eq_minpoly ha hm, Polynomial.map_map]
      congr 2
    unfold algebraicMahlerMeasure mapMahlerMeasure
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hm.map _).leadingCoeff, norm_one,
      one_mul, hR, Finset.prod_map_val]
    exact Finset.prod_eq_one fun x hx => max_eq_left ((hmax x hx).trans h)
  have hb := stewart_degreeBound α ha ha0 hr (by omega)
  have hl := zero_lt_one.trans (log_degree_pos hd)
  rw [hm'] at hb
  exact (not_lt_of_ge (le_add_of_nonneg_right (by positivity))) hb

private theorem nodes_inj {α : ℂ} (ha : IsAlgebraic ℚ α)
    (hm : ∃ z ∈ conjugates α, 1 < ‖z‖ ∧ ∀ x ∈ conjugates α, ‖x‖ ≤ ‖z‖)
    {s : Finset ℕ} (hs : ∀ p ∈ s, Set.InjOn (fun x : ℂ => x ^ p) (conjugates α)) :
    Set.InjOn nodes ↑((insert 1 s) ×ˢ conjugates α) := by
  obtain ⟨z, hz, hz1, hmax⟩ := hm
  have hle (x y : ℂ) (hx : x ∈ conjugates α) (hy : y ∈ conjugates α)
      (p q : ℕ) (he : x ^ p = y ^ q) : p ≤ q := by
    obtain ⟨w, hw, he', _⟩ := transfer ha hx hy hz he
    apply (pow_right_strictMono₀ hz1).le_iff_le.mp
    rw [← norm_pow, he', norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax w hw) _
  rintro ⟨p, x⟩ hpx ⟨q, y⟩ hqy he
  obtain ⟨hp, hx⟩ := Finset.mem_product.mp hpx
  obtain ⟨_, hy⟩ := Finset.mem_product.mp hqy
  change x ^ p = y ^ q at he
  have hpq := le_antisymm (hle x y hx hy p q he) (hle y x hy hx q p he.symm)
  subst q
  congr 1
  rcases Finset.mem_insert.mp hp with h | h
  · simpa [show p = 1 from h] using he
  · exact hs p h hx hy he

/-! ### Selecting the primes and comparing the bounds -/

-- Write L = log d, l = log L and t = L / l. Only coarse bounds are needed
-- once l is sufficiently large.
private structure Parameters (d : ℕ) (L l t : ℝ) : Prop where
  degree : 3 ≤ d
  log_degree : L = Real.log d
  iterated : l = Real.log L
  ratio : t * l = L
  large : 1000000000 ≤ l
  growth : 100000 * l ≤ t
  log_bound : Real.log l ≤ l / 1000

private theorem eventually_parameters :
    ∃ D : ℕ, 3 ≤ D ∧ ∀ d : ℕ, D ≤ d → ∃ L l t : ℝ, Parameters d L l t := by
  obtain ⟨D, hD⟩ := exists_nat_gt (Real.exp (Real.exp 1000000000))
  refine ⟨max 3 D, le_max_left _ _, fun d hd => ?_⟩
  have hd3 := (le_max_left 3 D).trans hd
  have hL := zero_lt_one.trans (log_degree_pos hd3)
  let L := Real.log d
  let l := Real.log L
  have hl : 1000000000 ≤ l := by
    have h : Real.exp (Real.exp 1000000000) < d :=
      hD.trans_le (by exact_mod_cast (le_max_right 3 D).trans hd)
    exact ((Real.lt_log_iff_exp_lt hL).mpr
      ((Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < d)).mpr h)).le
  have hl0 : 0 < l := by linarith
  have hlog : Real.log l ≤ l / 1000 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < l / 10000 by positivity)
    rw [Real.log_div hl0.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000)]
  refine ⟨L, l, L / l, hd3, rfl, rfl, div_mul_cancel₀ _ hl0.ne', hl, ?_, hlog⟩
  apply (Real.log_le_log_iff (by positivity) (div_pos hL hl0)).mp
  rw [Real.log_mul (by norm_num) hl0.ne', Real.log_div hL.ne' hl0.ne']
  change Real.log 100000 + Real.log l ≤ l - Real.log l
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100000)]

private theorem many_primes {d i : ℕ} {L l t : ℝ} (h : Parameters d L l t)
    (hi : (i : ℝ) ≤ t ^ 2 / 2) :
    ∃ n : ℕ, (n : ℝ) ≤ 3 * l * (i + t ^ 2 / 1000) ∧
      i + t ^ 2 / 1000 ≤ ((Nat.primesLE n).card : ℝ) := by
  have hl := h.large
  have ht := h.growth
  have ht0 : 100000 ≤ t := by linarith
  have hL : 0 < L := h.log_degree.symm ▸ zero_lt_one.trans (log_degree_pos h.degree)
  let b := (i : ℝ) + t ^ 2 / 1000
  have hb : 1 ≤ b := by unfold b; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  let n := ⌊3 * l * b⌋₊
  have hn : (n : ℝ) ≤ 3 * l * b := Nat.floor_le (by positivity)
  have hn' : 3 * l * b < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn4 : (4 : ℝ) ≤ n := by nlinarith
  have hlog : Real.log n ≤ 2 * l := by
    have hsmall : (n : ℝ) ≤ L ^ 2 := by
      rw [← h.ratio, mul_pow]
      have hb' : b ≤ t ^ 2 := by unfold b; nlinarith
      refine hn.trans ((mul_le_mul_of_nonneg_left hb' (by positivity)).trans ?_)
      rw [mul_comm (3 * l)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have hh := Real.log_le_log (by linarith : (0 : ℝ) < n) hsmall
    rw [Real.log_pow, ← h.iterated, Nat.cast_ofNat] at hh
    exact hh
  refine ⟨n, hn, ?_⟩
  rw [Nat.primesLE_card_eq_primeCounting]
  refine le_trans ?_ (Chebyshev.pi_ge_of_four_le (n := n) (by exact_mod_cast hn4))
  rw [le_div_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < n))]
  change b * Real.log n ≤ _
  have h2 : (68 : ℝ) / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ b by linarith)]

private theorem large_prime_log {d p : ℕ} {L l t : ℝ} (h : Parameters d L l t)
    (hp : t ^ 2 / 10000 ≤ (p : ℝ)) : 199 / 100 * l ≤ Real.log p := by
  have hl := h.large
  have ht : 0 < t := by linarith [h.growth]
  have hl0 : 0 < l := by linarith
  have he : l = Real.log t + Real.log l := by
    exact h.iterated.trans (by rw [← h.ratio, Real.log_mul ht.ne' hl0.ne'])
  refine le_trans ?_ (Real.log_le_log (by positivity) hp)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Nat.cast_ofNat]
  linarith [h.log_bound, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000)]

private theorem choose_prime {α : ℂ} (ha : IsAlgebraic ℚ α)
    (h0 : ∀ x ∈ conjugates α, x ≠ 0)
    {d : ℕ} (hc : (conjugates α).card = d) {L l t : ℝ} (h : Parameters d L l t)
    (s : Finset ℕ) (hi : (s.card : ℝ) ≤ t ^ 2 / 2) :
    ∃ p : ℕ, p ∉ s ∧ Nat.Prime p ∧ Set.InjOn (fun x : ℂ => x ^ p) (conjugates α) ∧
      199 / 100 * l ≤ Real.log p ∧ (p : ℝ) ≤ 3 * l * (s.card + t ^ 2 / 1000) := by
  classical
  obtain ⟨n, hn, hcount⟩ := many_primes h hi
  let B := (Nat.primesLE n).filter fun p => ¬Set.InjOn (fun x : ℂ => x ^ p) (conjugates α)
  have hbad : (B.card : ℝ) ≤ 2 * L := by
    have hd := h.degree
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (conjugates α).card by omega)
    have hb : 2 ^ B.card ≤ d := by
      rw [← hc]
      refine (fiber_size ha h0 B ?_ x hx).trans (Finset.card_filter_le _ _)
      intro p hp
      obtain ⟨hp, hb⟩ := Finset.mem_filter.mp hp
      exact ⟨(Nat.mem_primesLE.mp hp).2, hb⟩
    have hb' : (2 : ℝ) ^ B.card ≤ d := by exact_mod_cast hb
    have hlog := Real.log_le_log (by positivity) hb'
    rw [Real.log_pow, ← h.log_degree] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) B.card]
  let m := ⌊t ^ 2 / 10000⌋₊
  have hm : (m : ℝ) ≤ t ^ 2 / 10000 := Nat.floor_le (by positivity)
  have hcard : (s ∪ B ∪ Finset.range (m + 1)).card < (Nat.primesLE n).card := by
    have hu := (Finset.card_union_le (s ∪ B) (Finset.range (m + 1))).trans
      (Nat.add_le_add_right (Finset.card_union_le s B) _)
    rw [Finset.card_range] at hu
    refine hu.trans_lt ?_
    have ht : 100000 ≤ t := by linarith [h.large, h.growth]
    have hlt : (s.card : ℝ) + B.card + (m + 1) < (Nat.primesLE n).card := by
      nlinarith [h.ratio, h.growth, mul_le_mul_of_nonneg_right h.growth (by positivity : 0 ≤ t)]
    exact_mod_cast hlt
  obtain ⟨p, hp, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.mp hp
  simp only [Finset.mem_union, Finset.mem_range, not_or] at hnot
  refine ⟨p, hnot.1.1, hpp, ?_, large_prime_log h ?_, (Nat.cast_le.mpr hpn).trans hn⟩
  · by_contra hh
    exact hnot.1.2 (Finset.mem_filter.mpr ⟨hp, hh⟩)
  · have hm' : (m : ℝ) + 1 ≤ p := by exact_mod_cast le_of_not_gt hnot.2
    exact (Nat.lt_floor_add_one _).le.trans hm'

private theorem choose_primes {α : ℂ} (ha : IsAlgebraic ℚ α)
    (h0 : ∀ x ∈ conjugates α, x ≠ 0)
    {d : ℕ} (hc : (conjugates α).card = d) {L l t : ℝ} (h : Parameters d L l t)
    (k : ℕ) (hk : (k : ℝ) ≤ t ^ 2 / 2) :
    ∃ s : Finset ℕ, s.card = k ∧ (∀ p ∈ s, Nat.Prime p) ∧
      (∀ p ∈ s, Set.InjOn (fun x : ℂ => x ^ p) (conjugates α)) ∧
      k * (199 / 100 * l) ≤ ∑ p ∈ s, Real.log p ∧
      (∑ p ∈ s, (p : ℝ)) ≤ 3 * l * (k ^ 2 / 2 + k * (t ^ 2 / 1000)) := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    push_cast at hk
    obtain ⟨s, hs, hp, hi, hlog, hsum⟩ := ih (by linarith)
    obtain ⟨p, hps, hpp, hpi, hpl, hpu⟩ := choose_prime ha h0 hc h s (by rw [hs]; linarith)
    refine ⟨insert p s, by rw [Finset.card_insert_of_notMem hps, hs],
      ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpp
      · exact hp q hq
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpi
      · exact hi q hq
    · rw [Finset.sum_insert hps, Nat.cast_succ]
      linarith
    · rw [hs] at hpu
      rw [Finset.sum_insert hps, Nat.cast_succ]
      linarith [h.large]

private theorem numerical_bound {d : ℕ} {L l t : ℝ} (h : Parameters d L l t)
    {k S H : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ t ^ 2 / 2) (hk' : t ^ 2 / 2 < k + 1)
    (hs : S ≤ 3 * l * (k ^ 2 / 2 + k * (t ^ 2 / 1000)))
    (hh : k * (199 / 100 * l) ≤ H) :
    (t ^ 2 + k) * (Real.log (d * (t + k)) + 4) +
      2 * (t + k) * (t + S) * dobrowolskiScale d ≤ 2 * t * H := by
  have hl := h.large
  have ht : 100000 ≤ t := by linarith [h.growth]
  have hL : 0 < L := h.log_degree.symm ▸ zero_lt_one.trans (log_degree_pos h.degree)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by have := h.degree; omega)
  have htk : t + k ≤ 51 / 100 * t ^ 2 := by nlinarith
  have hlog : Real.log (d * (t + k)) + 4 ≤ 101 / 100 * (t * l) := by
    have htl : t ≤ L := by nlinarith [h.ratio]
    have htk' : t + k ≤ L ^ 2 := by nlinarith
    have h1 := Real.log_le_log (by positivity : 0 < t + k) htk'
    rw [Real.log_pow, ← h.iterated, Nat.cast_ofNat] at h1
    rw [Real.log_mul hd0.ne' (by positivity), ← h.log_degree]
    nlinarith [h.ratio]
  have hA : (t ^ 2 + k) * (Real.log (d * (t + k)) + 4) ≤
      3 / 2 * t ^ 2 * (101 / 100 * (t * l)) := by
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hS : t + S ≤ 38 / 100 * t ^ 4 * l := by
    have h1 : k ^ 2 / 2 + k * (t ^ 2 / 1000) ≤
        (t ^ 2 / 2) ^ 2 / 2 + t ^ 2 / 2 * (t ^ 2 / 1000) := by gcongr
    have h2 := hs.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h3 : t ^ 2 ≤ t ^ 4 * l := by
      have h4 : 1 ≤ t ^ 2 * l := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith)) (by linarith)
      convert le_mul_of_one_le_right (sq_nonneg t) h4 using 1
      ring
    linarith [show 1000 * t ≤ t ^ 2 by nlinarith]
  have hscale : dobrowolskiScale d = 1 / t ^ 3 := by
    unfold dobrowolskiScale
    rw [← h.log_degree, ← h.iterated, ← h.ratio]
    field_simp
  have hB : 2 * (t + k) * (t + S) * dobrowolskiScale d ≤
      2 * (51 / 100 * t ^ 2) * (38 / 100 * t ^ 4 * l) / t ^ 3 := by
    rw [hscale, ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hB' : 2 * (t + k) * (t + S) * dobrowolskiScale d ≤ 39 / 100 * t ^ 3 * l := by
    refine hB.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ t ^ 6 * l by positivity]
  have hk'' : 49 / 100 * t ^ 2 ≤ k := by nlinarith
  have hH := (mul_le_mul_of_nonneg_right hk'' (by positivity)).trans hh
  linarith [mul_le_mul_of_nonneg_left hH (show 0 ≤ t by positivity),
    show 0 ≤ t ^ 3 * l by positivity]

private theorem eventual_estimate : EventualEstimate := by
  obtain ⟨D, hD, h⟩ := eventually_parameters
  refine ⟨D, hD, ?_⟩
  intro α ha ha0 hr hd hm
  obtain ⟨L, l, t, h⟩ := h _ hd
  obtain ⟨hc, h0, hmax⟩ := root_data ha ha0 hr hm h.degree
  let k := ⌊t ^ 2 / 2⌋₊
  have hk : (k : ℝ) ≤ t ^ 2 / 2 := Nat.floor_le (by positivity)
  obtain ⟨s, hs, hp, hi, hlog, hsum⟩ := choose_primes ha h0 hc h k hk
  refine estimate_of_suitable ha hm h.degree (t := t) ⟨hp, ?_, ?_⟩ (nodes_inj ha hmax hi)
  · linarith [h.growth, h.large]
  · rw [hs]
    exact numerical_bound h (Nat.cast_nonneg _) hk (Nat.lt_floor_add_one _) hsum hlog

end Helpers

/-- **Dobrowolski's lower bound for the asymptotic Dobrowolski constant.** The asymptotic
Dobrowolski constant is at least $1$, as an extended real number.

Source: Dobrowolski (1979), as reported by Voutier, coefficient `1`. -/
public theorem dobrowolski_one_le_asymptoticConstant :
    (1 : EReal) ≤ asymptoticDobrowolskiConstant
    := by
  exact coe_le_asymptoticDobrowolskiConstant (coefficient_of_estimate eventual_estimate)

end MathlibExt.NumberTheory.AsymptoticDobrowolski
