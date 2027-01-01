/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Primitive points on cubic field lines

The four elements $1, ω, γ, ωγ$ are linearly dependent in a cubic extension. Solving a
relation for $γ$ gives the line representatives without choosing a minimal polynomial.
-/

namespace FiniteField

open IntermediateField UniqueFactorizationMonoid

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

local notation "ι" => algebraMap F E

private lemma generator_ne_scalar (hdeg : Module.finrank F E = 3) {γ : E}
    (hγ : adjoin F {γ} = ⊤) (a : F) : γ ≠ ι a := by
  intro heq
  have hbot : adjoin F {γ} = ⊥ := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨a, heq.symm⟩)
  have hone := bot_eq_top_iff_finrank_eq_one.mp (hbot.symm.trans hγ)
  omega

-- Solve A + Bω + Cγ + Dωγ = 0. A constant denominator gives the representative ω;
-- otherwise division by the leading coefficient gives a denominator ω + u.
private lemma cubic_line_representative (hdeg : Module.finrank F E = 3)
    {ω γ : E} (hω : adjoin F {ω} = ⊤) :
    ∃ (d : E) (b c : F), (d = ω⁻¹ ∨ ∃ u : F, d = ω + ι u) ∧ γ = ι c + ι b * d⁻¹ := by
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have hdep : ¬LinearIndependent F ![1, ω, γ, ω * γ] := by
    intro h
    have hle := h.fintype_card_le_finrank
    simp [hdeg] at hle
  obtain ⟨f, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hf : ι (f 0) + (ι (f 1) * ω + (ι (f 2) * γ + ι (f 3) * (ω * γ))) = 0 := by
    simpa [Fin.sum_univ_succ, Algebra.smul_def] using hsum
  by_cases hd : f 3 = 0
  · rw [hd, map_zero, zero_mul, add_zero] at hf
    have hc : f 2 ≠ 0 := by
      intro hc
      rw [hc, map_zero, zero_mul, add_zero] at hf
      have hb : f 1 = 0 := by
        by_contra hb
        apply generator_ne_scalar hdeg hω (-f 0 / f 1)
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero_iff ι (algebraMap F E).injective).mpr hb)]
        linear_combination hf
      rw [hb, map_zero, zero_mul, add_zero] at hf
      have ha := (map_eq_zero_iff ι (algebraMap F E).injective).mp hf
      fin_cases i <;> simp_all
    refine ⟨ω⁻¹, -f 1 / f 2, -f 0 / f 2, .inl rfl, ?_⟩
    have hc' : ι (f 2) ≠ 0 := (map_ne_zero_iff ι (algebraMap F E).injective).mpr hc
    simp only [map_div₀, map_neg, inv_inv]
    field_simp
    linear_combination hf
  · let u := f 2 / f 3
    have hu : ω + ι u ≠ 0 := by
      rw [Ne, add_eq_zero_iff_eq_neg, ← map_neg]
      exact generator_ne_scalar hdeg hω (-u)
    have hd' : ι (f 3) ≠ 0 := (map_ne_zero_iff ι (algebraMap F E).injective).mpr hd
    refine ⟨ω + ι u, (f 1 * u - f 0) / f 3, -f 1 / f 3, .inr ⟨u, rfl⟩, ?_⟩
    simp only [map_div₀, map_sub, map_mul, map_neg]
    have hu' : ι u * ι (f 3) = ι (f 2) := by
      rw [← map_mul, div_mul_cancel₀ _ hd]
    field_simp
    linear_combination hf + γ * hu'

-- Reduce the exponent of the multiplier modulo the radical. A primitive multiplier
-- works at a = 0, so only the other residues need testing.
private lemma lift_reduced_search {N : ℕ} (hN : 0 < N) {ω : E} (hω : IsPrimitiveRoot ω N)
    (hpow : ∀ x : E, x ≠ 0 → ∃ i : ℕ, ω ^ i = x) (d : E)
    (htest : ∀ k < radical N, 1 < k.gcd (radical N) →
      ∃ a : F, a ≠ 0 ∧ IsPrimitiveRoot (ω ^ k * (1 + ι a * d)) N)
    (x : E) (hx : x ≠ 0) : ∃ a : F, IsPrimitiveRoot (x * (1 + ι a * d)) N := by
  have hprim (j : ℕ) : IsPrimitiveRoot (ω ^ j) N ↔ j.gcd (radical N) = 1 := by
    rw [hω.pow_iff_coprime hN, ← Nat.coprime_iff_gcd_eq_one]
    exact ⟨fun h => h.of_dvd_right radical_dvd_self,
      fun h => (h.pow_right N).of_dvd_right (Nat.dvd_radical_pow_self hN.ne')⟩
  obtain ⟨i, rfl⟩ := hpow x hx
  have hmod := Nat.mod_modEq i (radical N)
  by_cases hi : i.gcd (radical N) = 1
  · exact ⟨0, by simpa using (hprim i).mpr hi⟩
  have hg := Nat.gcd_pos_of_pos_right i (Nat.radical_pos N)
  obtain ⟨a, -, ha⟩ := htest (i % radical N) (Nat.mod_lt _ (Nat.radical_pos N))
    (by rw [hmod.gcd_eq]; omega)
  have hne := right_ne_zero_of_mul (ha.ne_zero hN.ne')
  obtain ⟨j, hj⟩ := hpow _ hne
  refine ⟨a, ?_⟩
  rw [← hj, ← pow_add, hprim, (hmod.add_right j).gcd_eq] at ha
  rwa [← hj, ← pow_add, hprim]

/-- Let $E/F$ be a cubic extension of finite fields, with $q$ elements in $F$, and fix
$\omega$ of multiplicative order $q^3-1$ in $E$. Call a point primitive if it has this order.
Let $R$ be the product of the distinct prime factors of $q^3-1$. Then every line
$\beta(\gamma+F)$ with $F(\gamma)=E$ and $\beta$ nonzero in $E$ contains a primitive point
if and only if for each integer $0 \le k < R$ with $\gcd(k,R)>1$ and each $d$ equal to
$\omega^{-1}$ or $\omega+u$ for some $u \in F$, there is a nonzero $a \in F$ such that
$\omega^k(1+ad)$ is primitive.

Source: [G. Bailey, S. D. Cohen, N. Sutherland and T. Trudgian, *Existence results for
primitive elements in cubic and quartic extensions of a finite field* (arXiv v2, §4,
pp. 6–8, Algorithm 2 and footnote 3)][bailey2018primitivev2];
[journal edition (Mathematics of Computation 88 (2019), 931–947)][bailey2019primitive]
(not read; unverified). -/
public theorem cubic_line_iff_reduced_search [Finite E] (hdeg : Module.finrank F E = 3)
    {ω : E} (hω : orderOf ω = Nat.card E - 1) :
    let R := radical (Nat.card E - 1)
    (∀ γ : E, adjoin F {γ} = ⊤ → ∀ β : E, β ≠ 0 →
      ∃ a : F, orderOf (β * (γ + ι a)) = Nat.card E - 1) ↔
    ∀ k < R, 1 < k.gcd R → ∀ d : E, (d = ω⁻¹ ∨ ∃ u : F, d = ω + ι u) →
      ∃ a : F, a ≠ 0 ∧ orderOf (ω ^ k * (1 + ι a * d)) = Nat.card E - 1 := by
  simp only [← IsPrimitiveRoot.iff_orderOf] at hω ⊢
  let := Fintype.ofFinite E
  have hN : 0 < Nat.card E - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have hpow (x : E) (hx : x ≠ 0) : ∃ i : ℕ, ω ^ i = x := by
    let : NeZero (Nat.card E - 1) := ⟨hN.ne'⟩
    obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one (ξ := x)
      (by rw [Nat.card_eq_fintype_card]; exact pow_card_sub_one_eq_one x hx)
    exact ⟨i, hi⟩
  have hgen : adjoin F {ω} = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x = 0
    · exact hx.symm ▸ (adjoin F {ω}).zero_mem
    obtain ⟨i, rfl⟩ := hpow x hx
    exact pow_mem (mem_adjoin_simple_self F ω) i
  have hdir (d : E) (hd : d = ω⁻¹ ∨ ∃ u : F, d = ω + ι u) : adjoin F {d⁻¹} = ⊤ := by
    rcases hd with rfl | ⟨u, rfl⟩
    · rwa [inv_inv]
    apply top_unique
    rw [← hgen, ← adjoin_simple_add_algebraMap ω u, adjoin_simple_le_iff]
    simpa using (adjoin F {(ω + ι u)⁻¹}).inv_mem (mem_adjoin_simple_self F (ω + ι u)⁻¹)
  have hne (d : E) (hd : d = ω⁻¹ ∨ ∃ u : F, d = ω + ι u) : d ≠ 0 := by
    intro heq
    exact generator_ne_scalar hdeg (hdir d hd) 0 (by simp [heq])
  constructor
  · intro h k _ hk d hd
    have hd0 := hne d hd
    obtain ⟨a, ha⟩ := h _ (hdir d hd) (ω ^ k * d) (mul_ne_zero (pow_ne_zero _
      (hω.ne_zero hN.ne')) hd0)
    rw [show ω ^ k * d * (d⁻¹ + ι a) = ω ^ k * (1 + ι a * d) by field_simp] at ha
    refine ⟨a, ?_, ha⟩
    rintro rfl
    simp only [map_zero, zero_mul, add_zero, mul_one, hω.pow_iff_coprime hN] at ha
    exact hk.ne' (ha.of_dvd_right radical_dvd_self).gcd_eq_one
  · intro h γ hγ β hβ
    obtain ⟨d, b, c, hd, heq⟩ := cubic_line_representative (γ := γ) hdeg hgen
    have hd0 := hne d hd
    have hb : ι b ≠ 0 := fun hb => generator_ne_scalar hdeg hγ c (by simpa [hb] using heq)
    obtain ⟨a, ha⟩ := lift_reduced_search (F := F) hN hω hpow d (fun k hk hg => h k hk hg d hd)
      (β * ι b * d⁻¹) (mul_ne_zero (mul_ne_zero hβ hb) (inv_ne_zero hd0))
    refine ⟨b * a - c, ?_⟩
    convert ha using 1
    rw [heq, map_sub, map_mul]
    field_simp
    ring

end FiniteField
