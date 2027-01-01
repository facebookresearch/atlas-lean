/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.IdealFactors
public import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An upper bound for the contribution of one split divisor

Divide a principal ideal by a chosen factor of the rational prime.
The bound for the total number of ideals may depend on the field.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Filter Finset NumberField
open scoped nonZeroDivisors

namespace Imaginary

variable {p q : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

/-- If a split prime q divides the norm of a nonzero ideal in `E`, with p
prime, then one of the two chosen ideals above q divides that ideal. -/
theorem split_dvd (hq : Split p q) (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    q ∣ Ideal.absNorm I →
      ((E.pair q).1 : Ideal (𝓞 K)) ∣ I ∨ ((E.pair q).2 : Ideal (𝓞 K)) ∣ I := by
  refine E.factor_induction I hI (C := fun A => q ∣ Ideal.absNorm A →
    ((E.pair q).1 : Ideal (𝓞 K)) ∣ A ∨ ((E.pair q).2 : Ideal (𝓞 K)) ∣ A) ?_ ?_ ?_
  · rw [map_one]
    exact fun h => (hq.1.not_dvd_one h).elim
  · intro A B ha hb h
    rw [map_mul, hq.1.dvd_mul] at h
    rcases h with h | h
    · exact (ha h).imp (fun d => dvd_mul_of_dvd_left d _) (fun d => dvd_mul_of_dvd_left d _)
    · exact (hb h).imp (fun d => dvd_mul_of_dvd_right d _) (fun d => dvd_mul_of_dvd_right d _)
  · intro r hr _ b h
    rw [E.norm_factor hr, localNorm] at h
    have hd : q ∣ r := by
      split at h
      · exact h
      · exact hq.1.dvd_of_dvd_pow h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq.1 hr).mp hd
    rw [E.factor_split hq b]
    cases b <;> simp

private theorem ideal_count (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (Nat.card {I : (Ideal (𝓞 K))⁰ //
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ n} : ℝ) ≤ C * n := by
  obtain ⟨c, hc⟩ := ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).bddAbove_range
  refine ⟨max 1 c, lt_max_of_lt_left zero_lt_one, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    have : IsEmpty {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 0} :=
      ⟨fun I => (Nat.not_le.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.1)) I.2⟩
    rw [Nat.card_of_isEmpty]
    simp
  have he := hc (Set.mem_range_self n)
  simp only [Function.comp_apply, Nat.cast_le] at he
  exact (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mp (he.trans (le_max_right _ _))

private theorem count_multiples {C : ℝ} (hc : 0 < C)
    (h : ∀ n : ℕ, (Nat.card {I : (Ideal (𝓞 K))⁰ //
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ n} : ℝ) ≤ C * n)
    {P : Ideal (𝓞 K)} (hp : Ideal.absNorm P = q) (hq : 0 < q)
    (N : ℕ) (s : Finset (ℕ × ℕ)) (hs : ∀ a ∈ s, E.point a ≠ 0 ∧
      Ideal.absNorm (E.point a) ≤ N ∧ P ∣ E.point a) :
    (#s : ℝ) ≤ C * N / q := by
  let U := {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N / q}
  have hfin : Finite U :=
    (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) (N / q)).to_subtype
  have hdiv (a : s) : ∃ I : U, E.point a = P * (I.1 : Ideal (𝓞 K)) := by
    obtain ⟨hn, hl, J, hj⟩ := hs _ a.2
    have h0 : J ≠ 0 := by
      intro hJ
      exact hn (by rw [hj, hJ, mul_zero])
    rw [hj, map_mul, hp, mul_comm] at hl
    exact ⟨⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩,
      (Nat.le_div_iff_mul_le hq).mpr hl⟩, hj⟩
  choose f hf using hdiv
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply E.point_injective
    rw [hf a, he, ← hf b]
  have hs' : #s ≤ Nat.card U := by simpa using Nat.card_le_card_of_injective f hi
  refine (Nat.cast_le.mpr hs').trans ((h (N / q)).trans ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le hc.le

/-- For fixed `E` with p prime there is a positive C such that in any finite
set of natural lattice points of positive norm at most N, the number whose
norm is divisible by a given split prime q is at most C N/q. The constant
uses `NumberField.Ideal.tendsto_norm_le_div_atTop₀`. -/
theorem count_split_divisors :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s : Finset (ℕ × ℕ)),
      (∀ a ∈ s, E.point a ≠ 0 ∧ Ideal.absNorm (E.point a) ≤ N) →
      ∀ q, Split p q → (#{a ∈ s | q ∣ Ideal.absNorm (E.point a)} : ℝ) ≤ C * N / q := by
  classical
  obtain ⟨C, hC, h⟩ := ideal_count K
  refine ⟨2 * C, by positivity, ?_⟩
  intro N s hs q hq
  let t (P : Ideal (𝓞 K)) := s.filter fun a => P ∣ E.point a
  have ht (P : Ideal (𝓞 K)) (hp : Ideal.absNorm P = q) : (#(t P) : ℝ) ≤ C * N / q := by
    refine E.count_multiples hC h hp hq.1.pos N (t P) ?_
    intro a ha
    obtain ⟨ha', hd⟩ := mem_filter.mp ha
    exact ⟨(hs a ha').1, (hs a ha').2, hd⟩
  have hs' : {a ∈ s | q ∣ Ideal.absNorm (E.point a)} ⊆
      t (E.pair q).1 ∪ t (E.pair q).2 := by
    intro a ha
    obtain ⟨ha', hd⟩ := mem_filter.mp ha
    refine mem_union.mpr ((E.split_dvd hq _ (hs a ha').1 hd).imp ?_ ?_) <;>
      exact fun h => mem_filter.mpr ⟨ha', h⟩
  refine (Nat.cast_le.mpr ((card_le_card hs').trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  obtain ⟨-, h₁, h₂⟩ := E.pair_spec hq
  exact (add_le_add (ht _ h₁) (ht _ h₂)).trans_eq (by ring)

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
