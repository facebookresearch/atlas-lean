/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.GDifferenceBases
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.ZModDifferenceBasis

/-!
# Square-root bound for difference bases of finite fields

Every element of a finite field is a difference of two elements of a subset of size at most
a hundred times the square root of the field size.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem exists_min_groupDiffBasis_one (G : Type*) [AddCommGroup G] [Finite G]
    [DecidableEq G] :
    ∃ B : Finset G, B.card = groupDiffBasisNumber 1 G ∧ ∀ x, 1 ≤ subRepCount B x := by
  have := Fintype.ofFinite G
  apply Nat.sInf_mem (s := {k | ∃ B : Finset G, B.card = k ∧ ∀ x, 1 ≤ subRepCount B x})
  exact ⟨_, Finset.univ, rfl, fun x => Finset.card_pos.mpr ⟨(x, 0), by simp⟩⟩

private theorem groupDiffBasisNumber_one_prod_le (G H : Type*) [AddCommGroup G]
    [AddCommGroup H] [Finite G] [Finite H] [DecidableEq G] [DecidableEq H] :
    groupDiffBasisNumber 1 (G × H) ≤
      groupDiffBasisNumber 1 G * groupDiffBasisNumber 1 H := by
  obtain ⟨B₁, hB₁card, hB₁⟩ := exists_min_groupDiffBasis_one G
  obtain ⟨B₂, hB₂card, hB₂⟩ := exists_min_groupDiffBasis_one H
  apply Nat.sInf_le
  refine ⟨B₁ ×ˢ B₂, ?_, fun x => ?_⟩
  · rw [Finset.card_product, hB₁card, hB₂card]
  · have h := subRepCount_prod_ge 1 1 B₁ B₂ hB₁ hB₂ x
    simpa using h

private theorem groupDiffBasisNumber_one_prod_le_add (G H : Type*) [AddCommGroup G]
    [AddCommGroup H] [Finite G] [Finite H] [DecidableEq G] [DecidableEq H] :
    groupDiffBasisNumber 1 (G × H) ≤ Nat.card G + Nat.card H := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  let A : Finset (G × H) := (Finset.univ ×ˢ ({0} : Finset H)) ∪ (({0} : Finset G) ×ˢ Finset.univ)
  have hAcard : A.card ≤ Nat.card G + Nat.card H := by
    calc A.card
        ≤ (Finset.univ ×ˢ ({0} : Finset H)).card + ((({0} : Finset G) ×ˢ Finset.univ)).card :=
          Finset.card_union_le _ _
      _ = Nat.card G + Nat.card H := by
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
            Finset.card_singleton, Finset.card_singleton, Nat.card_eq_fintype_card,
            Nat.card_eq_fintype_card, mul_one, one_mul]
  have hAbasis : ∀ x : G × H, 1 ≤ subRepCount A x := by
    rintro ⟨x, y⟩
    apply Finset.card_pos.mpr
    refine ⟨((x, 0), (0, -y)), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_univ x, Finset.mem_singleton_self (0 : H)⟩),
         Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_singleton_self (0 : G), Finset.mem_univ (-y)⟩)⟩
    · exact Prod.ext (sub_zero x) (by simp)
  calc groupDiffBasisNumber 1 (G × H) ≤ A.card := Nat.sInf_le ⟨A, rfl, hAbasis⟩
    _ ≤ Nat.card G + Nat.card H := hAcard

/-- For a prime `p`, finite `ZMod p`-modules `G` and `H` with equally many elements satisfy
`groupDiffBasisNumber 1 G ≤ groupDiffBasisNumber 1 H`. -/
private theorem groupDiffBasisNumber_one_le_of_natCard_eq (p : ℕ) [Fact p.Prime] {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [Module (ZMod p) G] [Module (ZMod p) H] [Finite G]
    [Finite H] [DecidableEq G] [DecidableEq H] (hcard : Nat.card G = Nat.card H) :
    groupDiffBasisNumber 1 G ≤ groupDiffBasisNumber 1 H := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := G),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := H), Nat.card_zmod] at hcard
  let e : H ≃ₗ[ZMod p] G := LinearEquiv.ofFinrankEq _ _
    (Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard).symm
  obtain ⟨B, hBcard, hB⟩ := exists_min_groupDiffBasis_one H
  rw [← hBcard, ← Finset.card_map e.toEquiv.toEmbedding]
  refine Nat.sInf_le ⟨_, rfl, fun x => ?_⟩
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (hB (e.symm x))
  obtain ⟨hmem, hsub⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
  refine Finset.card_pos.mpr ⟨(e a, e b), Finset.mem_filter.mpr ⟨Finset.mk_mem_product
    (Finset.mem_map_of_mem e.toEquiv.toEmbedding ha)
    (Finset.mem_map_of_mem e.toEquiv.toEmbedding hb), ?_⟩⟩
  exact (map_sub e a b).symm.trans ((congrArg e hsub).trans (e.apply_symm_apply x))

/-- **Square-root bound for difference bases of finite fields.** For every finite field $K$ with
$q$ elements, the least size $\eta_1(K)$ of a set $A \subseteq K$ such that every element of $K$
is a difference $a - a'$ of two elements of $A$ satisfies $\eta_1(K) \le 100 \sqrt{q}$.

Source: Eric Schmutz and Michael Tait, *Cardinalities of g-Difference Sets*, INTEGERS 25
(2025), Article A77, Lemma 7 (`integers-2025-A77-lem-7`). -/
public theorem groupDiffBasisNumber_le_hundred_sqrt {K : Type*} [Field K] [Finite K]
    [DecidableEq K] :
    (groupDiffBasisNumber 1 K : ℝ) ≤ 100 * Real.sqrt (Nat.card K)
    := by
  obtain ⟨p, _⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  obtain ⟨n, hcard⟩ : ∃ n, Nat.card K = p ^ n :=
    ⟨_, by rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]⟩
  obtain ⟨k, hn⟩ := Nat.even_or_odd' n
  have hV : Nat.card (Fin k → ZMod p) = p ^ k := by simp
  -- The union of the two coordinate axes is a difference basis of the square of `𝔽_p ^ k`.
  have hsq := groupDiffBasisNumber_one_prod_le_add (Fin k → ZMod p) (Fin k → ZMod p)
  rw [hV] at hsq
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ k := by positivity
  rcases hn with rfl | rfl
  · have hle := (groupDiffBasisNumber_one_le_of_natCard_eq p (G := K)
      (H := (Fin k → ZMod p) × (Fin k → ZMod p))
      (by rw [Nat.card_prod, hV, hcard]; ring)).trans hsq
    have hle' : (groupDiffBasisNumber 1 K : ℝ) ≤ p ^ k + p ^ k := by exact_mod_cast hle
    rw [hcard, Nat.cast_pow, mul_comm 2 k, pow_mul, Real.sqrt_sq hq]
    linarith
  · have hle := (groupDiffBasisNumber_one_le_of_natCard_eq p (G := K)
      (H := ZMod p × ((Fin k → ZMod p) × (Fin k → ZMod p)))
      (by rw [Nat.card_prod, Nat.card_prod, hV, Nat.card_zmod, hcard]; ring)).trans
      ((groupDiffBasisNumber_one_prod_le _ _).trans
        (Nat.mul_le_mul (groupDiffBasisNumber_zmod_le p) hsq))
    have hle' : (groupDiffBasisNumber 1 K : ℝ) ≤ 2 * ⌈√(p : ℝ)⌉₊ * (p ^ k + p ^ k) := by
      exact_mod_cast hle
    have hceil := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (p : ℝ))).le
    have hone : 1 ≤ √(p : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)
    rw [hcard, Nat.cast_pow, pow_succ, mul_comm 2 k, pow_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hq]
    nlinarith [mul_le_mul_of_nonneg_right hceil hq, mul_le_mul_of_nonneg_right hone hq]

end

end MetaMathlibExt
