/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.FieldTheory.KummerPolynomial
public import MathlibExt.NumberTheory.NumberField.ResidueMapIndexObstruction
import Mathlib.Tactic

/-!
# Three is a common index divisor in the biquadratic field of seven and ten

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 2-6.
-/

open Polynomial IntermediateField Module Algebra
open scoped NumberField IntermediateField
namespace NumberField
private def signed {R : Type*} [Ring R] (b : Bool) (x : R) :=
  if b then x else -x

private abbrev J :=
  Bool × Bool

private def elem {R : Type*} [CommRing R] (x y : R) (i : J) :=
  (1 + signed i.1 x) * (1 + signed i.2 y)

private lemma quad {K : Type*} [Field K] [NumberField K] (z : K) (n : ℕ) (hz : z ^ 2 = n)
    (hn : ¬IsSquare (n : ℚ)) : finrank ℚ ℚ⟮z⟯ = 2 ∧ Algebra.trace ℚ K z = 0 := by
  let f := (X ^ 2 - C (n : ℚ) : ℚ[X])
  have irr : Irreducible f :=
    (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr
      (by intro b h; exact hn ⟨b, by simpa [pow_two] using h.symm⟩)
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have root : aeval z f = 0 := by simp [f, hz]
  have mp := minpoly.eq_of_irreducible_of_monic irr root mon
  rw [adjoin.finrank ⟨f, mon, root⟩, ← mp, trace_eq_finrank_mul_minpoly_nextCoeff, ← mp]
  have deg : f.natDegree = 2 := natDegree_X_pow_sub_C _
  refine ⟨deg, ?_⟩
  have coeff : f.nextCoeff = 0 := by rw [nextCoeff, deg]; simp [f, coeff_X_pow]
  rw [coeff]; ring

private lemma table {R : Type*} [CommRing R] [CharP R 3] {x y : R} (hx : x ^ 2 = 1)
    (hy : y ^ 2 = 1) :
    (∑ i : J, elem x y i) = 1 ∧
      ∀ i j : J, elem x y i * elem x y j = if i = j then elem x y i else 0 := by
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  have pair (z : R) (h : z ^ 2 = 1) (a b : Bool) :
    (1 + signed a z) * (1 + signed b z) = if a = b then 2 * (1 + signed a z) else 0 := by
    cases a <;> cases b <;> simp [signed] <;> linear_combination (norm := ring_nf) h <;>
      linear_combination -2 * h
  constructor
  · simp [Fintype.sum_prod_type, elem, signed]; linear_combination h3
  · rintro ⟨a, b⟩ ⟨c, d⟩
    unfold elem; dsimp only
    rw [mul_mul_mul_comm, pair _ hx, pair _ hy]
    by_cases ac : a = c <;> by_cases bd : b = d <;> simp [ac, bd]
    linear_combination ((1 + signed c x) * (1 + signed d y)) * h3

private lemma iso {R : Type*} [CommRing R] [CharP R 3] [Finite R]
    (e : J → R) (hn : ∀ i, e i ≠ 0) (one : ∑ i, e i = 1)
    (mul : ∀ i j, e i * e j = if i = j then e i else 0) (card : Nat.card R ≤ 81) :
    ∃ E : R ≃+* (J → ZMod 3), ∀ i, E (e i) = Pi.single i 1 := by
  let c := ZMod.castHom (n := 3) (dvd_refl 3) R
  let f (v : J → ZMod 3) := ∑ i, c (v i) * e i
  have proj (v : J → ZMod 3) (j) : f v * e j = c (v j) * e j := by
    simp [f, Finset.sum_mul, mul_assoc, mul, mul_ite]
  let F : (J → ZMod 3) →+* R :=
    { toFun := f
      map_one' := by simpa [f] using one
      map_zero' := by simp [f]
      map_add' := by intro a b; simp [f, add_mul, Finset.sum_add_distrib]
      map_mul' := by
        intro a b; change f (a * b) = f a * ∑ i, c (b i) * e i
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        change c (a i * b i) * _ = _; rw [map_mul, mul_left_comm, proj]; ring }
  have inj : Function.Injective F := by
    intro a b h; funext i; by_contra ne
    have eq := congrArg (· * e i) h; change f a * _ = f b * _ at eq; rw [proj, proj] at eq
    have un := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map c
    apply hn i; apply un.mul_right_inj.mp; simp [map_sub, sub_mul, eq]
  have bij := inj.bijective_of_nat_card_le (by simpa [Nat.card_fun, J] using card)
  let E := RingEquiv.ofBijective F bij
  refine ⟨E.symm, fun i => E.symm_apply_eq.mpr ?_⟩
  change e i = ∑ j, c ((Pi.single i 1 : J → ZMod 3) j) * e j
  simp [Pi.single_apply, apply_ite c]

/-- A surjection onto $\mathbb F_3^4$ gives four distinct residue maps, so
`Algebra.prime_dvd_adjoin_index_of_residue_maps` applies. -/
private lemma divides {R : Type*} [CommRing R] [inst : Algebra ℤ R] (h : R →+* (J → ZMod 3))
    (onto : Function.Surjective h) (z : R) :
    3 ∣ (Algebra.adjoin ℤ { z }).toSubmodule.toAddSubgroup.index := by
  let e : Fin (3 + 1) ≃ J := Fintype.equivOfCardEq (by simp [J])
  let f : Fin (3 + 1) → R →+* ZMod 3 := fun k => (Pi.evalRingHom _ (e k)).comp h
  have inj : Function.Injective f := by
    intro k l hkl
    obtain ⟨v, hv⟩ := onto (Pi.single (e k) 1)
    have := congrArg (fun g : R →+* ZMod 3 => g v) hkl
    simp only [f, RingHom.comp_apply, Pi.evalRingHom_apply, hv, Pi.single_eq_same] at this
    by_contra ne
    have ne' : e l ≠ e k := fun h' => ne (e.injective h').symm
    rw [Pi.single_eq_of_ne ne'] at this
    exact one_ne_zero this
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3 := Algebra.prime_dvd_adjoin_index_of_residue_maps f inj z
  rwa [Subsingleton.elim inst (Ring.toIntAlgebra R)]

/-- **Three divides every power-order index in the biquadratic field of seven and ten.**
Let $K=\mathbb Q(\sqrt7,\sqrt{10})$, so that $\mathcal O_K/3\mathcal O_K\cong\mathbb F_3^4$. The
four products $(1\pm\sqrt7)(1\pm\sqrt{10})$ reduce, up to units, to the four coordinate idempotents.
A generator's image takes at most three values on four coordinates, so no power order can be the
full ring of integers.

Source: posed as an exercise in J. S. Milne,
[*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08, Exercise 2-6,
pp. 44–45, with Milne's solution on p. 154. The decomposition of $\mathcal O_K/3\mathcal O_K$ is
the complete splitting of 3 noted in Milne's solution; the index divisibility follows from that
solution's factorization argument together with Milne's Remark 3.43, p. 63.
-/
public theorem biquadratic_seven_ten_common_index_three (K : Type*) [Field K]
    [NumberField K] (x y : 𝓞 K) (hx : x ^ 2 = 7) (hy : y ^ 2 = 10)
    (gen : ℚ⟮(x : K)⟯ ⊔ ℚ⟮(y : K)⟯ = ⊤) :
    let I := Ideal.span {(3 : 𝓞 K)}
    (∃ E : ((𝓞 K) ⧸ I) ≃+* ((Bool × Bool) → ZMod 3),
        ∀ i : Bool × Bool,
          E
              (Ideal.Quotient.mk I
                ((1 + (if i.1 then x else -x)) * (1 + (if i.2 then y else -y)))) =
            Pi.single i 1) ∧
      (∀ t : (𝓞 K) ⧸ I, Algebra.adjoin ℤ { t } ≠ ⊤) ∧
        ∀ z : 𝓞 K,
          3 ∣ (Algebra.adjoin ℤ { z }).toSubmodule.toAddSubgroup.index ∧
            Algebra.adjoin ℤ { z } ≠ ⊤ := by
  intro I; let R := (𝓞 K) ⧸ I; let q := Ideal.Quotient.mk I
  have sx : (x : K) ^ 2 = 7 := congrArg Subtype.val hx
  have sy : (y : K) ^ 2 = 10 := congrArg Subtype.val hy
  obtain ⟨dx, tx⟩ := quad (x : K) 7 (by simpa using sx) (by norm_num)
  obtain ⟨dy, ty⟩ := quad (y : K) 10 (by simpa using sy) (by norm_num)
  obtain ⟨_, txy⟩ :=
    quad ((x : K) * y) 70 (by rw [mul_pow, sx, sy]; norm_num) (by norm_num)
  have le := IntermediateField.finrank_sup_le ℚ⟮(x : K)⟯ ℚ⟮(y : K)⟯
  rw [gen, IntermediateField.finrank_top', dx, dy] at le
  have even := finrank_mul_finrank ℚ ℚ⟮(x : K)⟯ K; rw [dx] at even
  have pos := Module.finrank_pos (R := ℚ) (M := K)
  have dims : finrank ℚ K = 2 ∨ finrank ℚ K = 4 := by omega
  let inf : Infinite (𝓞 K) :=
    Infinite.of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
  have card : Nat.card R = 3 ^ (finrank ℚ K) := by
    have h := Ideal.absNorm_span_natCast (S := 𝓞 K) 3
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply, RingOfIntegers.rank] at h
  let finite : Finite R := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ (by decide))
  let nt : Nontrivial R := by
    by_contra! sub; have co : Nat.card R = 1 := Nat.card_unique
    rcases dims with e | e <;> rw [card, e] at co <;> norm_num at co
  have zero : (3 : R) = 0 := by
    change q 3 = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let cp : CharP R 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr zero
  have mapped (i) : q (elem x y i) = elem (q x) (q y) i := by
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> simp [elem, signed]
  have tr (i) : Algebra.trace ℤ (𝓞 K) (elem x y i) = finrank ℚ K := by
    apply (Int.cast_injective (α := ℚ)); rw [Algebra.coe_trace_int]
    have one : Algebra.trace ℚ K 1 = finrank ℚ K := by
      simpa using Algebra.trace_algebraMap (R := ℚ) (S := K) 1
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> simp [elem, signed, add_mul, mul_add, tx, ty, txy, one]
  have nz (i : J) : elem (q x) (q y) i ≠ 0 := by
    rw [← mapped]; intro h
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have zt := congrArg (Algebra.trace ℤ (𝓞 K)) ha
    rw [tr, show (3 : 𝓞 K) * a = (3 : ℤ) • a by simp, LinearMap.map_smul] at zt
    rcases dims with e | e <;> rw [e] at zt <;> simp at zt <;> omega
  have x1 : (q x) ^ 2 = 1 := by rw [← map_pow, hx, map_ofNat]; linear_combination 2 * zero
  have y1 : (q y) ^ 2 = 1 := by rw [← map_pow, hy, map_ofNat]; linear_combination 3 * zero
  obtain ⟨one, mul⟩ := table x1 y1
  obtain ⟨E, e⟩ :=
    iso _ nz one mul (by rcases dims with d | d <;> rw [card, d] <;> decide)
  refine ⟨⟨E, fun i => (congrArg E (mapped i)).trans (e i)⟩, ?_, ?_⟩
  · intro t ht
    have de := divides E.toRingHom E.surjective t
    rw [ht] at de; change 3 ∣ (⊤ : AddSubgroup R).index at de; simp at de
  intro z
  have d :=
    divides (E.toRingHom.comp q) (E.surjective.comp Ideal.Quotient.mk_surjective) z
  refine ⟨d, fun h => ?_⟩; rw [h] at d; change 3 ∣ (⊤ : AddSubgroup (𝓞 K)).index at d
  simp at d


end NumberField
