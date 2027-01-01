/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.GaussSum
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import MathlibExt.NumberTheory.FunctionField.Multiplicity
import MathlibExt.NumberTheory.HasseDavenport

/-!
# A product of Gauss sums over the characters of prime order

Let `F` be a finite field and `L` a field of characteristic zero. Let `q` be a prime, `β` a
multiplicative character of `F` of order `q` and `α` one with `α ^ (q - 1) = 1`, both with values in
`L`, and let `G` denote Gauss sums for a primitive additive character. Then the product of
`G(α * β ^ i) / G(β ^ i)` over `1 ≤ i < q` is `(α q)⁻¹` (`gauss_product_prime`). This is a case of
the Hasse–Davenport product relation.

For `α ≠ 1`, let `ζ ∈ F` be a primitive `q`-th root of unity and give a function `f` on `F` the
weight `∏ i, α (f (ζ ^ i))`, or `0` when `f 0 = 0`. The recurrence
`HasseDavenport.monic_sum_recurrence` for the sums of this weight over the monic polynomials of a
given degree has the power sums of the Jacobi sums `J(β ^ i, α)`, up to signs, as coefficients. By
Newton's identities the product of these Jacobi sums is the weight sum in degree `q`, which is
computed directly.
-/

noncomputable section

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

open Polynomial Finset Module

variable {F L : Type} [Field F] [Fintype F] [Field L] [CharZero L]

-- Newton's identities: in characteristic zero the recurrence with the power sums of the `x i`
-- determines their elementary symmetric functions, the last of which is their product.
private lemma last_of_recurrence {ι : Type} [Fintype ι] (x : ι → L) (A : ℕ → L)
    (h0 : A 0 = 1) (h : ∀ n : ℕ, (n : L) * A n =
      ∑ k ∈ Icc 1 n, (∑ i, -(-x i)^k) * A (n-k)) :
    A (Fintype.card ι) = ∏ i, x i := by
  classical
  let e (n : ℕ) : L := MvPolynomial.aeval x (MvPolynomial.esymm ι L n)
  have he (n : ℕ) : A n = e n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [e, h0]
      have hN := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum ι L n)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hN
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : L) ≠ 0)
      rw [h, hN, Finset.mul_sum]
      refine sum_nbij' (fun k => (n - k, k)) Prod.snd ?_ ?_ ?_ ?_ ?_
      · intro k hk
        have := mem_Icc.mp hk
        simp only [mem_filter, mem_antidiagonal]
        omega
      · rintro ⟨a, b⟩ hab
        simp only [mem_filter, mem_antidiagonal] at hab
        exact mem_Icc.mpr (by omega)
      · exact fun _ _ => rfl
      · rintro ⟨a, b⟩ hab
        simp only [mem_filter, mem_antidiagonal] at hab
        exact Prod.ext (by change n - b = a; omega) rfl
      · intro k hk
        have hk' := mem_Icc.mp hk
        rw [ih _ (by omega), MvPolynomial.psum, map_sum]
        have hs : (-1 : L) ^ (n + 1) * (-1) ^ (n - k) = -(-1) ^ k := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'.2
          rw [Nat.add_sub_cancel_left, ← pow_add,
            show k + m + 1 + m = k + 1 + 2 * m by ring, pow_add, pow_mul, neg_one_sq, one_pow,
            mul_one, pow_succ, mul_neg_one]
        have hp : (∑ i, -(-x i) ^ k) = -(-1) ^ k * ∑ i, x i ^ k := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun i _ => by rw [neg_pow]; ring
        rw [hp, ← hs]
        simp only [map_pow, MvPolynomial.aeval_X, e]
        ring
  rw [he]
  simp only [e, MvPolynomial.esymm, ← card_univ, powersetCard_self, sum_singleton, map_prod,
    MvPolynomial.aeval_X]

section CharacterFiber

open scoped Classical in
private def fiber (q : ℕ) (α : MulChar F L) (t : F) : L :=
  ∑ v : Fin q → F, if (∑ i, v i) = t then ∏ i, α (v i) else 0

omit [CharZero L] in
private lemma fiber_mul {q : ℕ} (α : MulChar F L) (ha : α ^ q = α) (t : F) (a : Fˣ) :
    fiber q α (a * t) = α a * fiber q α t := by
  classical
  unfold fiber
  rw [Finset.mul_sum]
  symm
  let e : (Fin q → F) ≃ (Fin q → F) := Equiv.piCongrRight fun _ => Equiv.mulLeft₀ a.val a.ne_zero
  refine Fintype.sum_equiv e _ _ fun v => ?_
  have hpow : (α a) ^ q = α a := by rw [← MulChar.pow_apply_coe, ha]
  have he (i : Fin q) : e v i = a * v i := rfl
  simp only [he, ← Finset.mul_sum,
    mul_right_inj' a.ne_zero, map_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    hpow, mul_ite, mul_zero]

omit [CharZero L] in
private lemma fiber_eq {q : ℕ} (α : MulChar F L) (ha : α ^ q = α) (hne : α ≠ 1) (t : F) :
    fiber q α t = α t * fiber q α 1 := by
  by_cases ht : t = 0
  · subst t
    have hex : ∃ a : Fˣ, α a ≠ 1 := by
      by_contra! hh
      exact hne (MulChar.ext fun a => by rw [hh, MulChar.one_apply_coe])
    obtain ⟨a, h⟩ := hex
    have h0 := fiber_mul α ha 0 a
    rw [mul_zero] at h0
    rw [MulChar.map_zero, zero_mul]
    by_contra hn
    exact h (mul_right_cancel₀ hn (h0.symm.trans (one_mul _).symm))
  simpa using fiber_mul α ha 1 (Units.mk0 t ht)

omit [CharZero L] [Fintype F] in
private lemma sum_character (ψ : AddChar F L) {ι : Type} (v : ι → F) (s : Finset ι) :
    ψ (∑ i ∈ s, v i) = ∏ i ∈ s, ψ (v i) := by
  change ψ.toMonoidHom (Multiplicative.ofAdd (∑ i ∈ s, v i)) = _
  rw [ofAdd_sum, map_prod]
  rfl

private lemma fiber_eval {q : ℕ} (hq : 0 < q) (α : MulChar F L) (ha : α ^ q = α) (hne : α ≠ 1)
    (ψ : AddChar F L) (hψ : ψ.IsPrimitive) (t : F) :
    fiber q α t = α t * gaussSum α ψ ^ (q-1) := by
  classical
  rw [fiber_eq α ha hne]
  congr 1
  apply mul_right_cancel₀ (gaussSum_ne_zero_of_nontrivial (NeZero.ne _) hne hψ)
  rw [← pow_succ, Nat.sub_add_cancel hq]
  let w (v : Fin q → F) := (∏ i, α (v i)) * ψ (∑ i, v i)
  have hp : gaussSum α ψ ^ q = ∑ v, w v := by
    have hh := Fintype.prod_sum (κ := fun _ : Fin q => F) (fun _ x => α x * ψ x)
    simpa only [prod_const, card_univ, Fintype.card_fin, gaussSum, w, prod_mul_distrib,
      sum_character] using hh
  rw [hp, ← sum_fiberwise _ (fun v : Fin q → F => ∑ i, v i), gaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, ← mul_assoc, ← fiber_eq α ha hne a, fiber, ← sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [w, (mem_filter.mp hv).2]

end CharacterFiber

section Evaluation

variable {q : ℕ} {ζ : F}

omit [Fintype F] in
private lemma root_sum [NeZero q] (hζ : IsPrimitiveRoot ζ q) (j : Fin q) (hj : j ≠ 0) :
    (∑ i : Fin q, (ζ ^ i.val) ^ j.val) = 0 := by
  have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
  have hn := sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hj' j.isLt)
  simp_rw [← pow_mul, mul_comm _ j.val, pow_mul]
  rw [Fin.sum_univ_eq_sum_range]
  apply mul_right_cancel₀ hn
  rw [zero_mul, geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

-- The monic polynomial function of degree `n` with lower coefficients `v`.
private def monicFn {n : ℕ} (v : Fin n → F) (t : F) : F := t ^ n + ∑ j, v j * t ^ j.val

-- Its values at the powers of a primitive `q`-th root `ζ`, when `n = q`.
private def values (ζ : F) (v : Fin q → F) (i : Fin q) : F := monicFn v (ζ ^ i.val)

omit [Fintype F] in
private lemma values_eq (hζ : IsPrimitiveRoot ζ q) (v : Fin q → F) (i : Fin q) :
    values ζ v i = 1 + ∑ j : Fin q, v j * (ζ ^ i.val) ^ j.val := by
  rw [values, monicFn, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

omit [Fintype F] in
private lemma values_sum [NeZero q] (hζ : IsPrimitiveRoot ζ q) (v : Fin q → F) :
    (∑ i, values ζ v i) = (q : F) + v 0 * q := by
  simp_rw [values_eq hζ]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j : Fin q => v j * (ζ ^ i.val) ^ j.val),
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    add_right_inj, sum_eq_single (0 : Fin q)]
  · simp [mul_comm]
  · intro j _ hj
    rw [← Finset.mul_sum, root_sum hζ j hj, mul_zero]
  · simp

omit [Fintype F] in
private lemma values_bijective [Finite F] (hζ : IsPrimitiveRoot ζ q) :
    Function.Bijective (values (q := q) ζ) := by
  classical
  refine Finite.injective_iff_bijective.mp fun v w h => ?_
  have hdet : (Matrix.vandermonde fun i : Fin q => ζ ^ i.val).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij => Fin.ext (hζ.pow_inj i.isLt j.isLt hij)
  apply Matrix.mulVec_injective_of_det_ne_zero hdet
  funext i
  have e := congrFun h i
  rw [values_eq hζ, values_eq hζ, add_right_inj] at e
  simpa only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using e

open scoped Classical in
-- The multiplicative weight `f ↦ ∏ i, α (f (ζ ^ i))` on functions, zero when `f 0 = 0`.
private def weight (q : ℕ) (ζ : F) (α : MulChar F L) : (F → F) →* L where
  toFun f := if f 0 = 0 then 0 else ∏ i : Fin q, α (f (ζ ^ i.val))
  map_one' := by simp
  map_mul' f g := by
    simp only [Pi.mul_apply, mul_eq_zero, map_mul, prod_mul_distrib]
    split_ifs <;> simp_all

private lemma weight_top [NeZero q] (hζ : IsPrimitiveRoot ζ q) (hq : (q : F) ≠ 0)
    (α : MulChar F L) (ha : α ^ q = α) (hne : α ≠ 1) (ψ : AddChar F L) (hψ : ψ.IsPrimitive) :
    (∑ v : Fin q → F, weight q ζ α (monicFn v)) = -(α q * gaussSum α ψ ^ (q-1)) := by
  classical
  rw [← fiber_eval (NeZero.pos q) α ha hne ψ hψ, eq_neg_iff_add_eq_zero]
  have ht : (∑ w : Fin q → F, ∏ i, α (w i)) = 0 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin q => F) (fun _ a => α a)]
    simp [MulChar.sum_eq_zero_of_ne_one hne, NeZero.ne q]
  refine Eq.trans ?_ ht
  rw [fiber, ← (Equiv.ofBijective _ (values_bijective hζ)).sum_comp
    (fun w : Fin q → F => if (∑ i, w i) = (q : F) then ∏ i, α (w i) else 0),
    ← sum_add_distrib, ← (Equiv.ofBijective _ (values_bijective hζ)).sum_comp
      (fun w : Fin q → F => ∏ i, α (w i))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : monicFn v 0 = v 0 := by
    rw [monicFn, zero_pow (NeZero.ne q), zero_add, sum_eq_single (0 : Fin q)]
    · simp
    · intro j _ hj
      rw [zero_pow (fun h => hj (Fin.ext h)), mul_zero]
    · simp
  have hw : weight q ζ α (monicFn v) = if v 0 = 0 then 0 else ∏ i, α (values ζ v i) := by
    rw [← hv]
    rfl
  simp only [Equiv.ofBijective_apply, values_sum hζ, hw, add_eq_left, mul_eq_zero, hq, or_false]
  split <;> simp

end Evaluation

section Lift

variable {E : Type} [Field E] [Fintype E] [Algebra F E]

omit [Fintype E] [Fintype F] [Algebra F E] in
private theorem root_product {q : ℕ} [NeZero q] (x : E) {ζ : E}
    (hζ : IsPrimitiveRoot ζ q) (ho : Odd q) :
    (∏ i : Fin q, (ζ ^ i.val - x)) = 1 - x ^ q := by
  classical
  have eq : (univ.image (fun i : Fin q => ζ ^ i.val)) = nthRootsFinset q (1 : E) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      rw [mem_nthRootsFinset (NeZero.pos q), ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, card_image_of_injective _ (show Function.Injective
        (fun i : Fin q => ζ ^ i.val) from fun a b h => Fin.ext (hζ.pow_inj a.isLt b.isLt h)),
        card_univ, Fintype.card_fin]
  have h := congrArg (eval x) (X_pow_sub_one_eq_prod (NeZero.pos q) hζ)
  rw [eval_sub, eval_pow, eval_X, eval_one, eval_prod, ← eq, prod_image (by
    intro i _ j _ hij; exact Fin.ext (hζ.pow_inj i.isLt j.isLt hij))] at h
  simp only [eval_sub, eval_X, eval_C] at h
  simp_rw [← neg_sub x (ζ ^ _)]
  rw [prod_neg, card_univ, Fintype.card_fin, ho.neg_one_pow, ← h, neg_one_mul, neg_sub]

open scoped Classical in
omit [CharZero L] [Fintype F] [Fintype E] in
private theorem weight_norm [Finite E] {q : ℕ} [NeZero q] (α : MulChar F L) (x : E)
    {ζ : F} (hζ : IsPrimitiveRoot ζ q) (ho : Odd q) :
    weight q ζ α (fun t => Algebra.norm F (algebraMap F E t - x)) =
      if x = 0 then 0 else α (Algebra.norm F (1 - x ^ q)) := by
  have hz : Algebra.norm F (algebraMap F E 0 - x) = 0 ↔ x = 0 := by
    rw [map_zero, zero_sub, Algebra.norm_eq_zero_iff, neg_eq_zero]
  change (if Algebra.norm F (algebraMap F E 0 - x) = 0 then (0 : L) else
    ∏ i : Fin q, α (Algebra.norm F (algebraMap F E (ζ ^ i.val) - x))) = _
  simp only [hz]
  rw [← map_prod, ← map_prod]
  simp_rw [map_pow]
  rw [root_product x (hζ.map_of_injective (algebraMap F E).injective) ho]

omit [CharZero L] [Fintype F] [Fintype E] in
private theorem char_kernel [Finite F] [Finite E] {q : ℕ} (β : MulChar F L) (hb : orderOf β = q)
    (y : E) (hy : y ≠ 0) : β (Algebra.norm F y) = 1 ↔ ∃ x : E, x ^ q = y := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hn : Algebra.norm F y ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hy
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Eˣ)
    obtain ⟨a, ha⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (Units.mk0 y hy))
    have hy' : (g.val) ^ a = y := by rw [← Units.val_pow_eq_pow_val, ha]; rfl
    have he : β ^ a = 1 := by
      apply MulChar.ext
      intro u
      obtain ⟨w, hw⟩ := FiniteField.norm_surjective F E u.val
      have hw' : w ≠ 0 := fun h0 => u.ne_zero (hw.symm.trans (Algebra.norm_eq_zero_iff.mpr h0))
      obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (Units.mk0 w hw'))
      have hwj : g.val ^ j = w := by rw [← Units.val_pow_eq_pow_val, hj]; rfl
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← hw, ← hwj, map_pow, map_pow,
        ← pow_mul, mul_comm, pow_mul, ← map_pow β _ a, ← map_pow (Algebra.norm F) _ a, hy', h,
        one_pow]
    obtain ⟨c, hc⟩ := show q ∣ a by rw [← hb]; exact orderOf_dvd_of_pow_eq_one he
    exact ⟨g.val ^ c, by rw [← pow_mul, mul_comm, ← hc, hy']⟩
  · rintro ⟨x, rfl⟩
    have hqn : q ≠ 0 := by
      have hd := MulChar.orderOf_dvd_card_sub_one F β
      rw [hb] at hd
      exact ne_zero_of_dvd_ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne' hd
    have hnx : IsUnit (Algebra.norm F x) := by
      rw [map_pow] at hn
      exact isUnit_iff_ne_zero.mpr (fun h => hn (by rw [h, zero_pow hqn]))
    rw [map_pow, map_pow, ← MulChar.pow_apply' _ hqn,
      show β ^ q = 1 by rw [← hb, pow_orderOf_eq_one], MulChar.one_apply hnx]

open scoped Classical in
omit [Fintype F] [Algebra F E] [CharZero L] in
private lemma power_count {q : ℕ} [NeZero q] {ζ : E} (hζ : IsPrimitiveRoot ζ q)
    {y : E} (hy : y ≠ 0) :
    ((univ.filter (fun x : E => x ^ q = y)).card : L) =
      if ∃ x : E, x ^ q = y then (q : L) else 0 := by
  classical
  split
  next h =>
    obtain ⟨x, rfl⟩ := h
    have hx : x ≠ 0 := fun h => hy (by rw [h, zero_pow (NeZero.ne q)])
    have hc : (univ.filter (fun t : E => t ^ q = x ^ q)).card = (nthRootsFinset q (1 : E)).card :=
        by
      symm
      refine card_bij (fun a _ => a * x) (fun a ha => ?_) (fun _ _ _ _ h => mul_right_cancel₀ hx h)
        (fun a ha => ?_)
      · rw [mem_nthRootsFinset (NeZero.pos q)] at ha
        simp [mul_pow, ha]
      · refine ⟨a / x, ?_, div_mul_cancel₀ _ hx⟩
        rw [mem_nthRootsFinset (NeZero.pos q), div_pow, (mem_filter.mp ha).2, div_self hy]
    rw [hc, hζ.card_nthRootsFinset]
  next h =>
    push Not at h
    simp [h]

open scoped Classical in
omit [CharZero L] [Fintype F] in
private lemma char_count [Finite F] {q : ℕ} [Fact q.Prime] (β : MulChar F L) (hb : orderOf β = q)
    {ζ : F} (hζ : IsPrimitiveRoot ζ q) (y : E) (hy : y ≠ 0) :
    (∑ i : ZMod q, ((β ^ i.val).normLift E) y) =
      ((univ.filter (fun x : E => x ^ q = y)).card : L) := by
  classical
  let t := Algebra.norm F y
  have hu : IsUnit t := isUnit_iff_ne_zero.mpr (mt Algebra.norm_eq_zero_iff.mp hy)
  have hv (i : ZMod q) : ((β ^ i.val).normLift E) y = β t ^ i.val :=
    MulChar.pow_apply_coe _ _ hu.unit
  have hpow : β t ^ q = 1 := by
    rw [← MulChar.pow_apply' _ (NeZero.ne q), show β ^ q = 1 by rw [← hb, pow_orderOf_eq_one],
      MulChar.one_apply hu]
  have hg : (∑ i : ZMod q, ((β ^ i.val).normLift E) y) = ∑ i ∈ range q, β t ^ i := by
    refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
      (fun _ _ _ _ h => ZMod.val_injective q h) ?_ (fun i _ => hv i)
    intro i hi
    exact ⟨i, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  rw [hg, power_count (hζ.map_of_injective (algebraMap F E).injective) hy]
  by_cases h : β t = 1
  · rw [ite_eq_left ((char_kernel β hb y hy).mp h)]
    simp [h]
  · rw [ite_eq_right (mt (char_kernel β hb y hy).mpr h)]
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum_mul, hpow, sub_self, zero_mul]

omit [CharZero L] in
private lemma lift_weight {q : ℕ} [Fact q.Prime] (α β : MulChar F L) (ζ : F)
    (hζ : IsPrimitiveRoot ζ q) (hb : orderOf β = q) (hne : α ≠ 1) (ho : Odd q) :
    (∑ i : ZMod q, -(-jacobiSum (β ^ i.val) α)^finrank F E) =
      ∑ x : E, weight q ζ α (fun t => Algebra.norm F (algebraMap F E t - x)) := by
  classical
  simp_rw [← jacobiSum_hasseDavenport E _ α (Or.inr hne), neg_neg, jacobiSum]
  rw [Finset.sum_comm, ← sum_fiberwise univ (fun x : E => x ^ q)
    (fun x => weight q ζ α (fun t => Algebra.norm F (algebraMap F E t - x)))]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y = 0
  · subst y
    apply Eq.trans (b := (0 : L))
    · refine sum_eq_zero fun i _ => ?_
      rw [MulChar.normLift_apply, Algebra.norm_eq_zero_iff.mpr rfl, MulChar.map_zero, zero_mul]
    · symm
      refine sum_eq_zero fun x hx => ?_
      have hx' := (pow_eq_zero_iff (NeZero.ne q)).mp (mem_filter.mp hx).2
      rw [weight_norm α x hζ ho, ite_eq_left hx']
  rw [← Finset.sum_mul, char_count β hb hζ y hy]
  have he (x : E) (hx : x ∈ univ.filter (fun x : E => x ^ q = y)) :
      weight q ζ α (fun t => Algebra.norm F (algebraMap F E t - x)) = α.normLift E (1 - y) := by
    have h := (mem_filter.mp hx).2
    have h0 : x ≠ 0 := fun he => hy (by rw [← h, he, zero_pow (NeZero.ne q)])
    rw [weight_norm α x hζ ho, ite_eq_right h0, h, MulChar.normLift_apply]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]

end Lift

omit [CharZero L] in
private lemma sum_fixedDegreeMonic [DecidableEq F] (W : (F → F) →* L) (n : ℕ) :
    ∑ p ∈ MetaMathlibExt.fixedDegreeMonic F n, W (fun t => p.eval t) =
      ∑ v : Fin n → F, W (monicFn v) := by
  rw [MetaMathlibExt.fixedDegreeMonic, sum_image]
  · refine sum_congr rfl fun v _ => congrArg W (funext fun t => ?_)
    simp [monicFn, eval_finsetSum]
  · intro v _ w _ h
    funext j
    have hj := congrArg (fun p : F[X] => p.coeff j.val) h
    simp only [coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul, add_right_inj] at hj
    simpa [Fin.val_inj] using hj

omit [CharZero L] in
-- Main's recurrence for a multiplicative weight, with its coefficients read off in extensions.
private lemma monic_recurrence (W : (F → F) →* L) (B : ℕ → L)
    (hB : ∀ (E : Type) [Field E] [Fintype E] [Algebra F E], B (finrank F E) =
      ∑ x : E, W (fun t => Algebra.norm F (algebraMap F E t - x))) (n : ℕ) :
    (n : L) * ∑ v : Fin n → F, W (monicFn v) =
      ∑ k ∈ Icc 1 n, B k * ∑ v : Fin (n-k) → F, W (monicFn v) := by
  classical
  obtain ⟨C, h, hE⟩ := HasseDavenport.monic_sum_recurrence.{0, 0, 0} W
    (MetaMathlibExt.fixedDegreeMonic F) fun _ _ => MetaMathlibExt.mem_fixedDegreeMonic
  have hn := h n
  simp only [sum_fixedDegreeMonic] at hn
  rw [hn]
  refine sum_congr rfl fun k hk => congrArg (· * _) ?_
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hk).1⟩
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let _ : Fintype (FiniteField.Extension F (ringChar F) k) := Fintype.ofFinite _
  have hC := (hE (FiniteField.Extension F (ringChar F) k)).trans (hB _).symm
  rwa [FiniteField.finrank_extension] at hC

omit [CharZero L] [Fintype F] in
private lemma cast_ne_zero_of_order [Finite F] {q : ℕ} (β : MulChar F L) (hb : orderOf β = q) :
    (q : F) ≠ 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨m, hm⟩ : q ∣ Fintype.card F - 1 := hb ▸ MulChar.orderOf_dvd_card_sub_one F β
  have e := congrArg (fun n : ℕ => (n : F)) hm
  simp only [Nat.cast_sub Fintype.card_pos, Nat.cast_one, FiniteField.cast_card_eq_zero,
    Nat.cast_mul] at e
  intro h
  rw [h, zero_mul, zero_sub, neg_eq_zero] at e
  exact one_ne_zero e

omit [CharZero L] in
private lemma prod₀ {q : ℕ} [Fact q.Prime] (f : ZMod q → L) :
    ∏ i, f i = f 0 * ∏ i : (ZMod q)ˣ, f i.val := by
  classical
  rw [← Finset.mul_prod_erase univ _ (mem_univ (0 : ZMod q))]
  congr 1
  symm
  refine Finset.prod_bij (fun a _ => a.val) (fun a _ => ?_) (fun _ _ _ _ h => Units.ext h)
    (fun a ha => ?_) (fun _ _ => rfl)
  · simp [a.ne_zero]
  · exact ⟨Units.mk0 a (mem_erase.mp ha).1, mem_univ _, rfl⟩

private lemma jacobi_product_prime {q : ℕ} [Fact q.Prime] (α β : MulChar F L)
    (ψ : AddChar F L) (hψ : ψ.IsPrimitive) (hb : orderOf β = q) (ha : α ^ (q - 1) = 1)
    (hne : α ≠ 1) :
    (∏ i : (ZMod q)ˣ, jacobiSum (β ^ i.val.val) α) = α q * gaussSum α ψ ^ (q-1) := by
  classical
  have hq : q.Prime := Fact.out
  have hd : q ∣ Fintype.card F - 1 := hb ▸ MulChar.orderOf_dvd_card_sub_one F β
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := Fˣ)
  have ho : orderOf (z : F) = Fintype.card F - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hz, Nat.card_eq_fintype_card,
      Fintype.card_units]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : F, IsPrimitiveRoot ζ q := by
    rw [← ho] at hd
    have h := orderOf_pow_orderOf_div (x := (z : F)) (by rw [ho]; exact
      (Nat.sub_pos_of_lt Fintype.one_lt_card).ne') hd
    exact ⟨_, h ▸ IsPrimitiveRoot.orderOf _⟩
  have hn := cast_ne_zero_of_order β hb
  have hα : α ^ q = α := by
    calc
      _ = α ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq.pos]
      _ = _ := by rw [pow_succ, ha, one_mul]
  have h0 : ∑ v : Fin 0 → F, weight q ζ α (monicFn v) = 1 := by
    rw [Fintype.sum_unique, show monicFn _ = (1 : F → F) from funext fun t => by simp [monicFn],
      map_one]
  have hodd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by
    rintro rfl
    exact hne (by simpa using ha)))
  have h := last_of_recurrence (fun i : ZMod q => jacobiSum (β ^ i.val) α)
    (fun n => ∑ v : Fin n → F, weight q ζ α (monicFn v)) h0
    (monic_recurrence (weight q ζ α) (fun k => ∑ i : ZMod q, -(-jacobiSum (β ^ i.val) α)^k)
      fun E _ _ _ => lift_weight (E := E) α β ζ hζ hb hne hodd)
  rw [ZMod.card, prod₀, ZMod.val_zero, pow_zero, jacobiSum_one_nontrivial hne, neg_one_mul] at h
  exact neg_injective (h.symm.trans (weight_top hζ hn α hα hne ψ hψ))

-- The Hasse–Davenport product relation for the characters `β ^ i` when `α ^ (q - 1) = 1`.
public theorem gauss_product_prime (q : ℕ) [Fact q.Prime] (α β : MulChar F L)
    (ψ : AddChar F L) (hψ : ψ.IsPrimitive) (hb : orderOf β = q) (ha : α ^ (q - 1) = 1) :
    (∏ i : (ZMod q)ˣ, gaussSum (α * β ^ i.val.val) ψ / gaussSum (β ^ i.val.val) ψ) =
      (α q)⁻¹ := by
  classical
  have hq : q.Prime := Fact.out
  have hf : (Fintype.card F : L) ≠ 0 := NeZero.ne _
  have hunit (i : (ZMod q)ˣ) : β ^ i.val.val ≠ 1 := by
    intro hi
    have h := orderOf_dvd_of_pow_eq_one hi
    rw [hb] at h
    have h0 : i.val.val ≠ 0 := by simp [ZMod.val_eq_zero]
    exact (ZMod.val_lt i.val).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
  by_cases hne : α = 1
  · subst α
    have hv := cast_ne_zero_of_order β hb
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hv), inv_one]
    exact Finset.prod_eq_one fun i _ => by
      rw [one_mul, div_self (gaussSum_ne_zero_of_nontrivial hf (hunit i) hψ)]
  have hprod (i : (ZMod q)ˣ) : α * β ^ i.val.val ≠ 1 := by
    intro hh
    have he : (β ^ i.val.val) ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, show β ^ q = 1 by rw [← hb, pow_orderOf_eq_one], one_pow]
    have hα := congrArg (· ^ q) hh
    rw [mul_pow, he, mul_one, one_pow] at hα
    exact hne (by
      calc
        _ = α ^ (q-1) * α := by rw [ha, one_mul]
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hq.pos, hα])
  have hGa := gaussSum_ne_zero_of_nontrivial hf hne hψ
  apply eq_inv_of_mul_eq_one_left
  apply mul_right_cancel₀ (pow_ne_zero (q-1) hGa)
  rw [one_mul, mul_assoc, ← jacobi_product_prime α β ψ hψ hb ha hne, ← prod_mul_distrib]
  conv_rhs => rw [← ZMod.card_units q, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_mul_eq_mul_div, jacobiSum_comm, jacobiSum_mul_nontrivial (hprod i) ψ,
    mul_div_cancel_right₀ _ (gaussSum_ne_zero_of_nontrivial hf (hunit i) hψ)]

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
