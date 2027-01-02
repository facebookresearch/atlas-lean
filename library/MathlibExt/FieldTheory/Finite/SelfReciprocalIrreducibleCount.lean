/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Basic
import MathlibExt.FieldTheory.Finite.NormOneCount

/-!
# Counting self-reciprocal irreducible polynomials over finite fields

In $\mathbb{F}_{q^{2m}}$, the elements $x\ne\pm1$ with norm one down to
$\mathbb{F}_{q^m}$, i.e. $x^{q^m+1}=1$, belong to Frobenius orbits of length $2e$
where $m/e$ is odd. Their minimal polynomials over $\mathbb{F}_q$ are exactly the monic
self-reciprocal irreducibles of those degrees. Inverting the count over odd divisors gives the formula.
-/

namespace Polynomial.RecipCount

open Module _root_.Polynomial

private theorem pow_fix_iff (K : Type*) {L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (x : L) (k : ℕ) :
    x ^ (Nat.card K ^ k) = x ↔ (minpoly K x).natDegree ∣ k := by
  have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) x)
  rw [hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, minpoly.dvd_iff]
  simp only [map_sub, map_pow, aeval_X, sub_eq_zero]

private theorem conj_iff_frob (K : Type*) {L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (x y : L) :
    IsConjRoot K x y ↔ ∃ i : ℕ, x ^ (Nat.card K ^ i) = y := by
  let := Fintype.ofFinite K
  have : Finite L := Module.finite_of_finite K
  have hpow (i : ℕ) : (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ i) x =
      x ^ (Nat.card K ^ i) := by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Fintype.card_eq_nat_card]
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := (IsConjRoot.symm h).exists_algEquiv
    obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 σ
    exact ⟨i.val, (hpow i.val).symm.trans hσ⟩
  · rintro ⟨i, rfl⟩
    rw [← hpow i]
    exact isConjRoot_of_algEquiv x _

private theorem reverse_iff_conj (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (x : L) (hx : x ≠ 0) (hx1 : x ≠ 1) :
    (minpoly K x).reverse = minpoly K x ↔ IsConjRoot K x x⁻¹ := by
  let f := minpoly K x
  have hi : IsIntegral K x := .of_finite K x
  let : Invertible x := invertibleOfNonzero hx
  have hr : aeval x⁻¹ f.reverse = 0 := by
    simpa only [invOf_eq_inv, ← aeval_def] using
      (eval₂_reverse_eq_zero_iff (algebraMap K L) x f).2 (minpoly.aeval K x)
  change f.reverse = f ↔ _
  constructor
  · intro h
    rw [h] at hr
    exact isConjRoot_of_aeval_eq_zero hi hr
  · intro h
    have hd : f ∣ f.reverse := by
      change minpoly K x ∣ f.reverse
      rw [show minpoly K x = minpoly K x⁻¹ from h]
      exact minpoly.dvd K x⁻¹ hr
    have hs := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hi) hd f.reverse_natDegree_le
    have hn : f.eval 1 ≠ 0 := by
      intro hz
      exact hx1 (by simpa only [map_one] using (minpoly.root hi (y := 1) hz).symm)
    have he : f.reverse.eval 1 = f.eval 1 := by
      let : Invertible (1 : K) := invertibleOfNonzero one_ne_zero
      simpa only [invOf_one, one_pow, mul_one, eval₂_id] using
        eval₂_reverse_mul_pow (RingHom.id K) (1 : K) f
    have hc : f.reverse.leadingCoeff = 1 := by
      apply mul_right_cancel₀ hn
      calc
        f.reverse.leadingCoeff * f.eval 1 = f.reverse.eval 1 := by
          simpa only [eval_mul, eval_C] using congrArg (eval 1) hs.symm
        _ = 1 * f.eval 1 := by simpa only [one_mul] using he
    simpa only [hc, C_1, one_mul] using hs

private theorem nonexceptional_of_degree (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] (x : L) (h : 1 < (minpoly K x).natDegree) :
    x ≠ 0 ∧ x ^ 2 ≠ 1 := by
  have hout : x ∉ (algebraMap K L).range := fun hm =>
    h.ne' (minpoly.natDegree_eq_one_iff.mpr hm)
  constructor
  · rintro rfl
    exact hout ⟨0, map_zero _⟩
  · intro hs
    rcases sq_eq_one_iff.mp hs with hp | hm
    · exact hout ⟨1, (map_one _).trans hp.symm⟩
    · exact hout ⟨-1, by simp [hm]⟩

private theorem inverse_orbit_iff {L : Type*} [Field L] (q u : ℕ) (hu : 0 < u)
    (x : L) (hx : x ≠ 0) (hx2 : x ^ 2 ≠ 1)
    (hper : ∀ k : ℕ, x ^ (q ^ k) = x ↔ u ∣ k) (m : ℕ) :
    x ^ (q ^ m) = x⁻¹ ↔ (∃ i : ℕ, x ^ (q ^ i) = x⁻¹) ∧
      ∃ e : ℕ, u = 2 * e ∧ e ∣ m ∧ Odd (m / e) := by
  have shift (a b : ℕ) (ha : u ∣ a) : x ^ (q ^ (a + b)) = x ^ (q ^ b) := by
    rw [pow_add, pow_mul, (hper a).2 ha]
  have reduce (k : ℕ) : x ^ (q ^ k) = x ^ (q ^ (k % u)) := by
    have h := shift (u * (k / u)) (k % u) (dvd_mul_right u _)
    rwa [Nat.add_comm, Nat.mod_add_div] at h
  -- A shift to the inverse is not zero modulo u, but twice the shift is zero.
  have halfway (k : ℕ) (hk : x ^ (q ^ k) = x⁻¹) : u = 2 * (k % u) := by
    let j := k % u
    have hj : x ^ (q ^ j) = x⁻¹ := (reduce k).symm.trans hk
    have hj0 : j ≠ 0 := by
      intro hz
      have heq : x = x⁻¹ := by simpa [hz] using hj
      exact hx2 (by calc
        x ^ 2 = x * x⁻¹ := by rw [pow_two, ← heq]
        _ = 1 := mul_inv_cancel₀ hx)
    have hd : u ∣ j + j := (hper _).1 (by rw [pow_add, pow_mul, hj, inv_pow, hj, inv_inv])
    have hjlt : j < u := Nat.mod_lt k hu
    have hlo := Nat.le_of_dvd (show 0 < j + j by omega) hd
    change u = 2 * j
    by_contra hne
    have hd' : u ∣ j + j - u := Nat.dvd_sub hd (dvd_refl u)
    have := Nat.le_of_dvd (show 0 < j + j - u by omega) hd'
    omega
  have splitOdd (e t : ℕ) (he : u = 2 * e) : e * (2 * t + 1) = u * t + e := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm e 2, ← he]
  constructor
  · intro hm
    let e := m % u
    have he : u = 2 * e := halfway m hm
    have hepos : 0 < e := by omega
    have hmul : m = e * (2 * (m / u) + 1) := by
      rw [splitOdd e _ he, Nat.add_comm]
      exact (Nat.mod_add_div m u).symm
    refine ⟨⟨m, hm⟩, e, he, ⟨_, hmul⟩, m / u, ?_⟩
    conv_lhs => arg 1; rw [hmul]
    exact Nat.mul_div_cancel_left _ hepos
  · rintro ⟨⟨i, hi⟩, e, he, hd, t, ht⟩
    have hre : i % u = e := by have := halfway i hi; omega
    have hm : m = u * t + e := calc
      m = e * (m / e) := (Nat.mul_div_cancel' hd).symm
      _ = u * t + e := by rw [ht, splitOdd e t he]
    rw [hm, shift _ _ (dvd_mul_right u t), ← hre]
    exact (reduce i).symm.trans hi

private theorem torus_count (L : Type*) [Field L] [Finite L] (Q : ℕ)
    (hL : Nat.card L = Q ^ 2) :
    Nat.card {x : L // x ^ (Q + 1) = 1 ∧ x ^ 2 ≠ 1} =
      Q - (if Odd Q then 1 else 0) := by
  classical
  let _ := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card] at hL
  let s := Finset.univ.filter fun x : L => x ^ (Q + 1) = 1
  have hs : s.card = Q + 1 := FiniteField.card_pow_add_one_eq_one_of_card_eq_sq hL
  have hsplit : (s.filter fun x => x ^ 2 = 1).card + (s.filter fun x => x ^ 2 ≠ 1).card =
      Q + 1 := (s.card_filter_add_card_filter_not (fun x => x ^ 2 = 1)).trans hs
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.filter_filter]
  change (s.filter fun x => x ^ 2 ≠ 1).card = _
  by_cases hQ : Odd Q
  · have hne : (-1 : L) ≠ 1 := by
      apply Ring.neg_one_ne_one_of_char_ne_two
      intro hchar
      have heven := FiniteField.even_card_of_char_two hchar
      rw [hL] at heven
      exact (Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr heven)) hQ.pow
    have he : Even (Q + 1) := hQ.add_odd odd_one
    have hbad : s.filter (fun x => x ^ 2 = 1) = {1, -1} := by
      ext x
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_one_iff,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
      rcases hx with rfl | rfl <;> simp [he.neg_one_pow]
    rw [hbad, Finset.card_pair hne.symm] at hsplit
    simp only [ite_eq_left hQ]
    omega
  · have ho : Odd (Q + 1) := (Nat.not_odd_iff_even.mp hQ).add_odd odd_one
    have hbad : s.filter (fun x => x ^ 2 = 1) = {1} := by
      ext x
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_one_iff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · simpa only [ho.neg_one_pow] using hx
      · rintro rfl
        exact ⟨one_pow _, Or.inl rfl⟩
    rw [hbad, Finset.card_singleton] at hsplit
    simp only [ite_eq_right hQ, Nat.sub_zero]
    omega

private def oddPart (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if Odd n then f n else 0, by simp⟩

private theorem oddPart_mul (f g : ArithmeticFunction ℤ) :
    oddPart f * oddPart g = oddPart (f * g) := by
  ext n
  change (∑ p ∈ n.divisorsAntidiagonal,
    (if Odd p.1 then f p.1 else 0) * (if Odd p.2 then g p.2 else 0)) =
      if Odd n then (f * g) n else 0
  rw [ArithmeticFunction.mul_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1]
  by_cases h₁ : Odd p.1 <;> by_cases h₂ : Odd p.2 <;> simp [Nat.odd_mul, h₁, h₂]

private theorem oddPart_one : oddPart 1 = 1 := by
  ext n
  by_cases h : n = 1 <;> simp [oddPart, ArithmeticFunction.one_apply, h]

private theorem oddPart_mul_apply (f g : ArithmeticFunction ℤ) (n : ℕ) :
    (oddPart f * g) n = ∑ d ∈ n.divisors with Odd d, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => oddPart f d * g e),
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun d _ => by by_cases hd : Odd d <;> simp [oddPart, hd]

private theorem odd_invert (F G : ℕ → ℤ)
    (h : ∀ n : ℕ, 0 < n → F n = ∑ d ∈ n.divisors with Odd d, G (n / d))
    (n : ℕ) (hn : 0 < n) :
    G n = ∑ d ∈ n.divisors with Odd d, ArithmeticFunction.moebius d * F (n / d) := by
  let lift (H : ℕ → ℤ) : ArithmeticFunction ℤ :=
    ⟨fun k => if k = 0 then 0 else H k, by simp⟩
  let Z : ArithmeticFunction ℤ := ArithmeticFunction.zeta
  have hF : lift F = oddPart Z * lift G := by
    ext k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    rw [oddPart_mul_apply]
    change (if k = 0 then 0 else F k) = _
    rw [ite_eq_right hk.ne', h k hk]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := (Finset.mem_filter.mp hd).1
    have hq := Nat.div_pos (Nat.divisor_le hd') (Nat.pos_of_mem_divisors hd')
    simp [Z, ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd').ne', lift, hq.ne']
  have hG : oddPart ArithmeticFunction.moebius * lift F = lift G := by
    rw [hF, ← mul_assoc, oddPart_mul, ArithmeticFunction.moebius_mul_coe_zeta, oddPart_one, one_mul]
  calc
    G n = (lift G) n := by simp [lift, hn.ne']
    _ = (oddPart ArithmeticFunction.moebius * lift F) n := by rw [hG]
    _ = _ := by
      rw [oddPart_mul_apply]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' := (Finset.mem_filter.mp hd).1
      have hq := Nat.div_pos (Nat.divisor_le hd') (Nat.pos_of_mem_divisors hd')
      simp [lift, hq.ne']

private theorem sum_odd_cofactor {A : Type*} [AddCommMonoid A] (G : ℕ → A) (n : ℕ) :
    (∑ e ∈ n.divisors with Odd (n / e), G e) = ∑ d ∈ n.divisors with Odd d, G (n / d) := by
  simp only [Finset.sum_filter]
  let f := fun (d e : ℕ) => if Odd d then G e else 0
  exact (Nat.sum_divisorsAntidiagonal' (n := n) f).symm.trans (Nat.sum_divisorsAntidiagonal f)

private theorem minpoly_fiber (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (f : K[X]) (hm : f.Monic) (hi : Irreducible f)
    (hd : f.natDegree ∣ Module.finrank K L) :
    Nat.card {x : L // minpoly K x = f} = f.natDegree := by
  have : Finite L := Module.finite_of_finite K
  let := Fintype.ofFinite L
  have hdiv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card] at hdiv
  have hs : (f.map (algebraMap K L)).Splits :=
    (FiniteField.isSplittingField_sub L K).splits.of_dvd
      (map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card)) (map_dvd _ hdiv)
  calc
    Nat.card {x : L // minpoly K x = f} = Nat.card (f.rootSet L) := by
      apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
      intro x
      rw [mem_rootSet_of_ne hi.ne_zero]
      exact ⟨fun h => h ▸ minpoly.aeval K x,
        fun h => (minpoly.eq_of_irreducible_of_monic hi h hm).symm⟩
    _ = f.natDegree := Nat.card_eq_fintype_card.trans
      (card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) hs)

private abbrev Srim (K : Type*) [Field K] (e : ℕ) :=
  {f : K[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = 2 * e ∧ f.reverse = f}

private theorem finite_srim (K : Type*) [Field K] [Finite K] (e : ℕ) : Finite (Srim K e) := by
  let E := (monicEquivDegreeLT (R := K) (2 * e)).trans (degreeLTEquiv K (2 * e)).toEquiv
  have := Finite.of_equiv (Fin (2 * e) → K) E.symm
  let tag (f : Srim K e) : {g : K[X] // g.Monic ∧ g.natDegree = 2 * e} :=
    ⟨f.val, f.prop.1, f.prop.2.2.1⟩
  exact Finite.of_injective tag fun f g h => Subtype.ext
    (congrArg (fun z : {g : K[X] // g.Monic ∧ g.natDegree = 2 * e} => z.val) h)

private theorem root_criterion (K : Type*) {L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (x : L) (m : ℕ) (hm : 0 < m) :
    (x ^ (Nat.card K ^ m + 1) = 1 ∧ x ^ 2 ≠ 1) ↔
      (minpoly K x).reverse = minpoly K x ∧ ∃ e ∈ m.divisors,
        Odd (m / e) ∧ (minpoly K x).natDegree = 2 * e := by
  let q := Nat.card K
  let f := minpoly K x
  have hf : 0 < f.natDegree := minpoly.natDegree_pos (.of_finite K x)
  have step (hx : x ≠ 0) (hx₂ : x ^ 2 ≠ 1) :
      x ^ (q ^ m + 1) = 1 ↔ f.reverse = f ∧ ∃ e, f.natDegree = 2 * e ∧ e ∣ m ∧ Odd (m / e) := by
    have hx₁ : x ≠ 1 := fun h => hx₂ (by simp [h])
    rw [pow_succ, mul_eq_one_iff_eq_inv₀ hx, reverse_iff_conj K x hx hx₁, conj_iff_frob]
    exact inverse_orbit_iff q f.natDegree hf x hx hx₂ (pow_fix_iff K x) m
  constructor
  · rintro ⟨hz, hx₂⟩
    have hx : x ≠ 0 := by rintro rfl; simp at hz
    obtain ⟨hs, e, he, hdiv, ho⟩ := (step hx hx₂).mp hz
    exact ⟨hs, e, Nat.mem_divisors.mpr ⟨hdiv, hm.ne'⟩, ho, he⟩
  · rintro ⟨hs, e, he, ho, hd⟩
    have hepos := Nat.pos_of_mem_divisors he
    have hn : 1 < (minpoly K x).natDegree := by omega
    obtain ⟨hx, hx₂⟩ := nonexceptional_of_degree K x hn
    exact ⟨(step hx hx₂).mpr ⟨hs, e, hd, Nat.dvd_of_mem_divisors he, ho⟩, hx₂⟩

private theorem fiber_sum (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (m : ℕ) (hm : 0 < m) (hL : Module.finrank K L = 2 * m) :
    Nat.card {x : L // x ^ (Nat.card K ^ m + 1) = 1 ∧ x ^ 2 ≠ 1} =
      ∑ e ∈ m.divisors with Odd (m / e), (2 * e) * Nat.card (Srim K e) := by
  classical
  let D := m.divisors.filter fun e => Odd (m / e)
  let U := {x : L // x ^ (Nat.card K ^ m + 1) = 1 ∧ x ^ 2 ≠ 1}
  let T := Σ d : ↥D, Σ f : Srim K d.val, {x : L // minpoly K x = f.val}
  let forget : T → U := fun ⟨d, f, x⟩ => ⟨x.val, (root_criterion K x.val m hm).mpr (by
    rw [x.prop]
    have hd := Finset.mem_filter.mp d.prop
    exact ⟨f.prop.2.2.2, d.val, hd.1, hd.2, f.prop.2.2.1⟩)⟩
  have bij : Function.Bijective forget := by
    constructor
    · rintro ⟨⟨d, hd⟩, ⟨f, hf, hi, hdeg, hr⟩, x, hx⟩ ⟨⟨e, he⟩, ⟨g, hg, hj, hdeg', hs⟩, y, hy⟩ h
      obtain rfl : x = y := congrArg (fun z : U => z.val) h
      change minpoly K x = f at hx
      change minpoly K x = g at hy
      subst f
      subst g
      change (minpoly K x).natDegree = 2 * d at hdeg
      change (minpoly K x).natDegree = 2 * e at hdeg'
      obtain rfl : d = e := by omega
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨hr, e, he, ho, hd⟩ := (root_criterion K x m hm).mp hx
      exact ⟨⟨⟨e, Finset.mem_filter.mpr ⟨he, ho⟩⟩, ⟨minpoly K x, minpoly.monic (.of_finite K x),
        minpoly.irreducible (.of_finite K x), hd, hr⟩, x, rfl⟩, rfl⟩
  let e := (Equiv.ofBijective forget bij).symm
  have : Finite L := Module.finite_of_finite K
  let (d : ℕ) : Fintype (Srim K d) := @Fintype.ofFinite _ (finite_srim K d)
  rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort D]
  apply Finset.sum_congr rfl
  intro d _
  have hdiv : 2 * d.val ∣ Module.finrank K L := hL ▸
    Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp d.prop).1)
  have hf (f : Srim K d.val) : Nat.card {x : L // minpoly K x = f.val} = 2 * d.val :=
    (minpoly_fiber K L f.val f.prop.1 f.prop.2.1 (by rw [f.prop.2.2.1]; exact hdiv)).trans
      f.prop.2.2.1
  rw [Nat.card_sigma]
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

end Polynomial.RecipCount

namespace Polynomial

open RecipCount

/-- **Counting monic self-reciprocal irreducible polynomials of even degree.** Let $K$ be a finite
field of $q$ elements and let $m\ge1$. A polynomial $f$ is self-reciprocal when $X^{\deg
f}f(1/X)=f(X)$ exactly, not merely up to a nonzero scalar. If $S_q(2m)$ is the number of monic
irreducible self-reciprocal polynomials of degree $2m$, then

$$2m S_q(2m)=\sum_{d\mid m,\ d\text{ odd}}\mu(d)(q^{m/d}-\mathbf1_{q\text{ odd}}).$$

The degree-one polynomial $X+1$ is outside this count.

Source: S. Mattarei and M. Pizzato, *Generalizations of self-reciprocal polynomials*, Finite
Fields and Their Applications 48 (2017), 271–288, [DOI](https://doi.org/10.1016/j.ffa.2017.08.004),
read in [arXiv:1609.07677v2](https://arxiv.org/pdf/1609.07677v2), §1, (1), p. 1, and
Theorem 4, p. 7, at $\sigma=1$. They attribute the count to Carlitz [Car67] and simpler proofs
to Cohen [Coh69] and Meyn [Mey90]; they identify the norm-one factorization with Meyn’s
Theorem 1 on p. 9. The single integer sum is an equivalent form of their piecewise count. -/
public theorem natCard_monic_irreducible_selfReciprocal (K : Type*) [Field K] [Finite K]
    (m : ℕ) (hm : 0 < m) :
    (2 * m : ℤ) * (Nat.card {f : K[X] // f.Monic ∧ Irreducible f ∧
      f.natDegree = 2 * m ∧ f.reverse = f} : ℤ) =
        ∑ d ∈ m.divisors with Odd d, ArithmeticFunction.moebius d *
          ((Nat.card K : ℤ) ^ (m / d) - if Odd (Nat.card K) then 1 else 0) := by
  classical
  let q := Nat.card K
  let G (e : ℕ) : ℤ := (2 * e : ℤ) * (Nat.card (Srim K e) : ℤ)
  let F (i : ℕ) : ℤ := (q : ℤ) ^ i - if Odd q then 1 else 0
  have h (i : ℕ) (hi : 0 < i) : F i = ∑ d ∈ i.divisors with Odd d, G (i / d) := by
    obtain ⟨p, hp⟩ := CharP.exists K
    let _ : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
    let _ : NeZero (2 * i) := ⟨by omega⟩
    let L := FiniteField.Extension K p (2 * i)
    have hsize : Nat.card L = (q ^ i) ^ 2 := by
      rw [FiniteField.natCard_extension, ← pow_mul]; congr 1; omega
    have ht := torus_count L (q ^ i) hsize
    have hs := fiber_sum K L i hi (FiniteField.finrank_extension K p (2 * i))
    have he := ht.symm.trans hs
    simp only [Nat.odd_pow_iff hi.ne'] at he
    have cz := congrArg (Nat.cast : ℕ → ℤ) he
    have hpq : 0 < q ^ i := Nat.pow_pos (Nat.card_pos (α := K))
    have hcor : (if Odd q then 1 else 0) ≤ q ^ i := by split <;> omega
    push_cast [Nat.cast_sub hcor] at cz
    change _ = ∑ d ∈ i.divisors with Odd d, G (i / d)
    rw [← sum_odd_cofactor]
    simpa only [F, G, q, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using cz
  exact odd_invert F G h m hm

end Polynomial
