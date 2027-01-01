/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.Burgess.SplitTrace
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# Local character correlations

Factor the four-shift correlation at coprime moduli. At a prime power,
primitivity gives cancellation on the last layer of principal units.
-/

open Finset
open scoped ComplexConjugate

namespace DirichletCharacter

variable {m n q : ℕ}

/-- The complete correlation for four integer shifts of a Dirichlet character.
The last pair of factors is conjugated. -/
@[expose] public noncomputable def fourShiftSum [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b c d : ℤ) : ℂ :=
  ∑ x : ZMod q, χ (x + a) * χ (x + b) * conj (χ (x + c) * χ (x + d))

/-- For a primitive character of level `m * n` with `m,n` positive and coprime,
there are primitive characters at the two levels whose product, evaluated on
the two projections, recovers the original character including its zero values. -/
public theorem IsPrimitive.exists_coprime_factors [NeZero m] [NeZero n]
    {χ : DirichletCharacter ℂ (m * n)} (hχ : χ.IsPrimitive) (h : m.Coprime n) :
    ∃ ψ : DirichletCharacter ℂ m, ∃ ξ : DirichletCharacter ℂ n,
      ψ.IsPrimitive ∧ ξ.IsPrimitive ∧
      ∀ x, χ x = ψ (ZMod.chineseRemainder h x).1 * ξ (ZMod.chineseRemainder h x).2 := by
  let e := ZMod.chineseRemainder h
  let ψ : DirichletCharacter ℂ m := {
    toFun := fun x => χ (e.symm (x, 1))
    map_one' := by change χ (e.symm 1) = 1; simp
    map_mul' := fun x y => by
      rw [← map_mul, ← map_mul]
      simp
    map_nonunit' := fun x hx => χ.map_nonunit fun hu => hx (by
      simpa using (hu.map e).map (MonoidHom.fst _ _)) }
  let ξ : DirichletCharacter ℂ n := {
    toFun := fun y => χ (e.symm (1, y))
    map_one' := by change χ (e.symm 1) = 1; simp
    map_mul' := fun x y => by
      rw [← map_mul, ← map_mul]
      simp
    map_nonunit' := fun y hy => χ.map_nonunit fun hu => hy (by
      simpa using (hu.map e).map (MonoidHom.snd _ _)) }
  have he (x) : χ x = ψ (e x).1 * ξ (e x).2 := by
    change χ x = χ (e.symm ((e x).1, 1)) * χ (e.symm (1, (e x).2))
    rw [← map_mul, ← map_mul]
    simp
  have heq : χ = changeLevel (dvd_mul_right m n) ψ * changeLevel (dvd_mul_left n m) ξ := by
    apply MulChar.ext
    intro x
    rw [he, MulChar.mul_apply, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd]
    generalize x.val = z
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    rw [map_intCast, ZMod.cast_intCast (dvd_mul_right m n), ZMod.cast_intCast (dvd_mul_left n m)]
    rfl
  have hd : m * n ∣ ψ.conductor * ξ.conductor := by
    have hd := conductor_mul_dvd_lcm_conductor (changeLevel (dvd_mul_right m n) ψ)
      (changeLevel (dvd_mul_left n m) ξ)
    rw [← heq, conductor_changeLevel, conductor_changeLevel, (isPrimitive_def _).mp hχ] at hd
    exact hd.trans (Nat.lcm_dvd_mul _ _)
  refine ⟨ψ, ξ, ?_, ?_, he⟩
  · exact Nat.dvd_antisymm ψ.conductor_dvd_level
      ((h.of_dvd_right ξ.conductor_dvd_level).dvd_mul_right.mp ((dvd_mul_right m n).trans hd))
  · exact Nat.dvd_antisymm ξ.conductor_dvd_level
      ((h.symm.of_dvd_right ψ.conductor_dvd_level).dvd_mul_left.mp ((dvd_mul_left n m).trans hd))

/-- Complete four-shift correlations of primitive characters factor at any
coprime decomposition into positive levels, with the same two primitive
characters for every choice of shifts. -/
public theorem IsPrimitive.fourShiftSum_mul [NeZero m] [NeZero n]
    {χ : DirichletCharacter ℂ (m * n)} (hχ : χ.IsPrimitive) (h : m.Coprime n) :
    ∃ ψ : DirichletCharacter ℂ m, ∃ ξ : DirichletCharacter ℂ n,
      ψ.IsPrimitive ∧ ξ.IsPrimitive ∧ ∀ a b c d,
      χ.fourShiftSum a b c d = ψ.fourShiftSum a b c d * ξ.fourShiftSum a b c d := by
  obtain ⟨ψ, ξ, hp, hx, he⟩ := hχ.exists_coprime_factors h
  refine ⟨ψ, ξ, hp, hx, fun a b c d => ?_⟩
  unfold fourShiftSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv
  intro x
  simp only [he, map_add, map_intCast, Prod.fst_add, Prod.snd_add, Prod.fst_intCast,
    Prod.snd_intCast, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, map_mul]
  ring

variable [NeZero q] {χ : DirichletCharacter ℂ q}

/-- A primitive character sums to zero over any complete progression with
nonzero step modulo the level. Terms are indexed by all residues, counting
repetitions if the step is a nonunit. -/
public theorem IsPrimitive.sum_add_mul_eq_zero (hχ : χ.IsPrimitive) {a : ZMod q}
    (ha : a ≠ 0) (b : ZMod q) : ∑ t : ZMod q, χ (b + a * t) = 0 := by
  by_contra hs
  let d := a.val.gcd q
  have hd : d ∣ q := Nat.gcd_dvd_right _ _
  have hf : χ.FactorsThrough d := by
    rw [factorsThrough_iff_ker_unitsMap hd]
    intro u hu
    rw [MonoidHom.mem_ker, ← Units.val_inj, Units.val_one, ZMod.unitsMap_def, Units.coe_map] at hu
    have hval : ((u.val.val : ℤ) : ZMod d) = 1 := by
      simpa using hu
    have hdvd : (d : ℤ) ∣ (u.val.val : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hval, sub_self]
    obtain ⟨v, hv⟩ := hdvd
    have he : u.val - 1 = a * (a⁻¹ * v) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hv
      simpa [← mul_assoc, ZMod.mul_inv_eq_gcd, d] using h
    rw [MonoidHom.mem_ker, ← Units.val_inj, Units.val_one, MulChar.coe_toUnitHom]
    apply mul_right_cancel₀ hs
    rw [one_mul, Finset.mul_sum]
    let e := (Equiv.addLeft (a⁻¹ * v * b)).bijective.comp u.mulLeft_bijective
    refine Eq.trans (sum_congr rfl (fun t _ => ?_)) (e.sum_comp fun t => χ (b + a * t))
    rw [← map_mul]
    apply congrArg χ
    change u.val * (b + a * t) = b + a * (a⁻¹ * v * b + u.val * t)
    linear_combination b * he
  have h := χ.conductor_dvd_of_mem_conductorSet hf
  rw [(isPrimitive_def χ).mp hχ] at h
  exact ha ((ZMod.natCast_zmod_val a).symm.trans
    ((ZMod.natCast_eq_zero_iff _ _).mpr (h.trans (Nat.gcd_dvd_left _ _))))

/-- The trivial complete correlation bound, valid at every positive level
and for all four shifts, including coincidences. -/
public theorem norm_fourShiftSum_le (χ : DirichletCharacter ℂ q) (a b c d : ℤ) :
    ‖χ.fourShiftSum a b c d‖ ≤ q := by
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (sum_le_card_nsmul _ _ (1 : ℝ) ?_)
  · simp [ZMod.card]
  intro x _
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul]
  calc
    _ ≤ (1 : ℝ) * 1 * (1 * 1) := by gcongr <;> apply norm_le_one
    _ = 1 := by norm_num

private lemma card_annihilator_mul_le {p : ℕ} (hp : p.Prime) {u : ZMod q}
    (hu : u ≠ 0) (hpu : (p : ZMod q) * u = 0) :
    #(univ.filter fun t : ZMod q => t * u = 0) * p ≤ q := by
  have := Fact.mk hp
  have ho : addOrderOf u = p := addOrderOf_eq_prime (by rw [nsmul_eq_mul, hpu]) hu
  rw [← card_range p, ← card_product]
  apply le_trans _ (card_univ.trans (ZMod.card q)).le
  apply card_le_card_of_injOn (fun z => z.1 + (z.2 : ZMod q)) (fun _ _ => mem_univ _)
  rintro ⟨x, i⟩ hx ⟨y, j⟩ hy he
  obtain ⟨hx, hi⟩ := mem_product.mp hx
  obtain ⟨hy, hj⟩ := mem_product.mp hy
  change x + (i : ZMod q) = y + (j : ZMod q) at he
  have hij := congrArg (· * u) he
  rw [add_mul, add_mul, (mem_filter.mp hx).2, (mem_filter.mp hy).2, zero_add, zero_add,
    ← nsmul_eq_mul, ← nsmul_eq_mul, nsmul_eq_nsmul_iff_modEq, ho] at hij
  obtain rfl := hij.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  exact Prod.ext (add_right_cancel he) rfl

/-- For a primitive character, the complete sum of `χ (1 + a*t + b*t²)` vanishes
if there is a residue `s` with `s*a ≠ 0` and `s*a² = s*b = 0`. Translation by a
multiple of `s` leaves a nonconstant linear twist. -/
public theorem IsPrimitive.sum_quadratic_eq_zero (hχ : χ.IsPrimitive)
    {a b s : ZMod q} (ha : s * a ≠ 0) (ha₂ : s * a ^ 2 = 0) (hb : s * b = 0) :
    ∑ t : ZMod q, χ (1 + a * t + b * t ^ 2) = 0 := by
  let f (t : ZMod q) := χ (1 + a * t + b * t ^ 2)
  have he (v : ZMod q) : χ (1 + s * a * v) * (∑ t, f t) = ∑ t, f t := by
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft (s * v))
    intro t
    unfold f
    rw [← map_mul]
    apply congrArg χ
    change _ = 1 + a * (s * v + t) + b * (s * v + t) ^ 2
    linear_combination v * t * ha₂ + (a * v * t ^ 2 - s * v ^ 2 - 2 * v * t) * hb
  have h := congrArg (fun z : ℂ => z * ∑ t, f t) (hχ.sum_add_mul_eq_zero ha 1)
  simp only [Finset.sum_mul, he, sum_const, card_univ, ZMod.card, nsmul_eq_mul, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast NeZero.ne q)

/-- For a primitive character modulo `q`, suppose `a² = ab = b² = 0` modulo
`q` and `2b` has prime additive order `p`. The complete quadratic phase sum
has absolute value at most `q / √p`. -/
public theorem IsPrimitive.norm_sum_quadratic_mul_sqrt_le (hχ : χ.IsPrimitive)
    {p : ℕ} (hp : p.Prime) {a b : ZMod q} (ha : a ^ 2 = 0) (hab : a * b = 0)
    (hb : b ^ 2 = 0) (h₂ : 2 * b ≠ 0) (hpb : (p : ZMod q) * (2 * b) = 0) :
    ‖∑ t : ZMod q, χ (1 + a * t + b * t ^ 2)‖ * Real.sqrt p ≤ q := by
  let f (t : ZMod q) := χ (1 + a * t + b * t ^ 2)
  let G (h : ZMod q) := ∑ t : ZMod q, f (t + h) * conj (f t)
  let s := univ.filter fun h : ZMod q => h * (2 * b) = 0
  have hz (h : ZMod q) (hh : h * (2 * b) ≠ 0) : G h = 0 := by
    refine Eq.trans ?_ (hχ.sum_add_mul_eq_zero hh (1 + a * h + b * h ^ 2))
    apply sum_congr rfl
    intro t _
    have ht : IsNilpotent (a * t + b * t ^ 2) := by
      refine ⟨2, ?_⟩
      linear_combination t ^ 2 * ha + 2 * t ^ 3 * hab + t ^ 4 * hb
    have hn : ‖f t‖ = 1 := by
      unfold f
      rw [add_assoc]
      exact χ.unit_norm_eq_one ht.isUnit_one_add.unit
    have he : f (t + h) = χ (1 + a * h + b * h ^ 2 + h * (2 * b) * t) * f t := by
      unfold f
      rw [← map_mul]
      apply congrArg χ
      linear_combination -h * t * ha - (3 * h * t ^ 2 + h ^ 2 * t) * hab -
        (h ^ 2 * t ^ 2 + 2 * h * t ^ 3) * hb
    rw [he, mul_assoc, Complex.mul_conj', hn]
    simp
  have he : (∑ t, f t) * conj (∑ t, f t) = ∑ h ∈ s, G h := by
    rw [sum_filter_of_ne (fun h _ hne => by_contra fun hh => hne (hz h hh)), map_sum,
      Finset.mul_sum]
    unfold G
    rw [sum_comm (s := univ) (t := univ) (f := fun h t => f (t + h) * conj (f t))]
    apply sum_congr rfl
    intro t _
    rw [← Finset.sum_mul, ← Equiv.sum_comp (Equiv.addLeft t) f]
    rfl
  have hnorm : ‖∑ t, f t‖ ^ 2 ≤ (s.card : ℝ) * q := by
    rw [sq]
    have he' := congrArg norm he
    rw [norm_mul, Complex.norm_conj] at he'
    rw [he']
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro h _
    apply (norm_sum_le _ _).trans
    have hone (t) : ‖f (t + h) * conj (f t)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul (χ.norm_le_one _) (χ.norm_le_one _) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    simpa [ZMod.card] using sum_le_card_nsmul univ _ 1 (fun t _ => hone t)
  apply le_of_sq_le_sq _ (Nat.cast_nonneg q)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hc : (s.card : ℝ) * p ≤ q := by exact_mod_cast card_annihilator_mul_le hp h₂ hpb
  exact (mul_le_mul_of_nonneg_right hnorm (Nat.cast_nonneg p)).trans (by
    rw [mul_right_comm, sq]; gcongr)

end DirichletCharacter
