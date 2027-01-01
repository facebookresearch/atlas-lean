/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.SplitDivisors
public import MathlibExt.NumberTheory.SquarefullSums.ReciprocalSets
import MathlibExt.NumberTheory.SquarefullSums.QuadraticSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A principal ideal avoiding a sparse set of split primes

Sieve a finite initial set over a full period, with x ≡ 1 and y ≡ p + 1
modulo 2p. A bound for each individual split divisor controls the rest.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open NumberField Finset Real

namespace Imaginary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

private def xy (p : ℕ) (z : (_i : ℕ) × ℕ) : ℕ × ℕ :=
  (1 + 2 * p * z.2, p + 1 + 2 * p * z.1)

private theorem xy_injective (p : ℕ) [Fact p.Prime] : Function.Injective (xy p) := by
  have h : 0 < 2 * p := Nat.mul_pos (by decide) (Fact.out : p.Prime).pos
  rintro ⟨i, j⟩ ⟨u, v⟩ he
  obtain ⟨hj, hi⟩ := Prod.mk.inj he
  obtain rfl : j = v := Nat.mul_left_cancel h (Nat.add_left_cancel hj)
  obtain rfl : i = u := Nat.mul_left_cancel h (Nat.add_left_cancel hi)
  rfl

private def points (p L : ℕ) (s : Finset ℕ) :=
  ((range L).sigma fun i => survivors s L 1 (2 * p) (p * (p + 1 + 2 * p * i) ^ 2)).image (xy p)

private def scale (p : ℕ) := (p + 1) * (2 * p) ^ 2

private theorem points_lower {s : Finset ℕ} (hs : ∀ q ∈ s, Split p q) {M : ℝ}
    (hm : ∑ q ∈ s, (q : ℝ)⁻¹ ≤ M) (L : ℕ) (hL : L = ∏ q ∈ s, q) :
    exp (-6 * M) * (L : ℝ) ^ 2 ≤ #(points p L s) := by
  have hf (q : ℕ) (hq : q ∈ s) : q.Prime ∧ q ≠ 2 ∧ ¬q ∣ 2 * p := by
    obtain ⟨hq', h2, hp, -⟩ := hs q hq
    refine ⟨hq', h2, ?_⟩
    rwa [hq'.dvd_mul, Nat.prime_dvd_prime_iff_eq hq' Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq' Fact.out, not_or, and_iff_right h2]
  rw [points, card_image_of_injective _ (xy_injective p), card_sigma, Nat.cast_sum]
  calc
    _ = ∑ _i ∈ range L, exp (-6 * M) * (L : ℝ) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      subst L
      exact sum_le_sum fun i _ => survivors_lower s 1 (2 * p) _ hf hm

private theorem points_spec {s : Finset ℕ} {L : ℕ} {a : ℕ × ℕ}
    (ha : a ∈ points p L s) :
    E.point a ≠ 0 ∧ Ideal.absNorm (E.point a) ≤ scale p * L ^ 2 ∧
    ((a.1 : ZMod p) = 1 ∧ (a.2 : ZMod p) = 1) ∧
    (∀ q ∈ s, ¬q ∣ Ideal.absNorm (E.point a)) ∧ ∃ i j, a = (1 + 2 * p * j, p + 1 + 2 * p * i) := by
  obtain ⟨⟨i, j⟩, hz, rfl⟩ := mem_image.mp ha
  obtain ⟨hi, hj⟩ := mem_sigma.mp hz
  obtain ⟨hj, ht⟩ := mem_filter.mp hj
  have hi' : i + 1 ≤ L := mem_range.mp hi
  have hj' : j + 1 ≤ L := mem_range.mp hj
  have hp := (Fact.out : p.Prime).pos
  have hx : 1 + 2 * p * j ≤ 2 * p * L := by
    have h := Nat.mul_le_mul_left (2 * p) hj'
    rw [Nat.mul_succ] at h
    omega
  have hy : p + 1 + 2 * p * i ≤ 2 * p * L := by
    have h := Nat.mul_le_mul_left (2 * p) hi'
    rw [Nat.mul_succ] at h
    omega
  refine ⟨?_, ?_, ?_, fun q hq => ?_, i, j, rfl⟩
  · have hn : 0 < Ideal.absNorm (E.point (xy p ⟨i, j⟩)) := by
      rw [E.norm_point]
      dsimp [xy]
      positivity
    exact fun h => hn.ne' (by rw [h, map_zero])
  · rw [E.norm_point]
    dsimp [xy, scale]
    calc
      _ ≤ (2 * p * L) ^ 2 + p * (2 * p * L) ^ 2 := by gcongr
      _ = _ := by ring
  · simp [xy]
  · rw [E.norm_point]
    exact ht q hq

private theorem tail_bound {s : Finset ℕ} {L : ℕ} {C : ℝ}
    (hc : ∀ (N : ℕ) (u : Finset (ℕ × ℕ)),
      (∀ a ∈ u, E.point a ≠ 0 ∧ Ideal.absNorm (E.point a) ≤ N) →
      ∀ q, Split p q → (#{a ∈ u | q ∣ Ideal.absNorm (E.point a)} : ℝ) ≤ C * N / q)
    (t : Finset ℕ) (ht : ∀ q ∈ t, Split p q)
    (hbad : ∀ a ∈ points p L s, ∃ q ∈ t, q ∣ Ideal.absNorm (E.point a)) :
    (#(points p L s) : ℝ) ≤ C * scale p * (L : ℝ) ^ 2 * ∑ q ∈ t, (q : ℝ)⁻¹ := by
  let A := points p L s
  let bad q := {a ∈ A | q ∣ Ideal.absNorm (E.point a)}
  have hsub : A ⊆ t.biUnion bad := by
    intro a ha
    obtain ⟨q, hq, hd⟩ := hbad a ha
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨ha, hd⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro q hq
  have hs (a) (ha : a ∈ A) : E.point a ≠ 0 ∧ Ideal.absNorm (E.point a) ≤ scale p * L ^ 2 :=
    ⟨(E.points_spec ha).1, (E.points_spec ha).2.1⟩
  refine (hc _ A hs q (ht q hq)).trans_eq ?_
  push_cast
  rw [div_eq_mul_inv, ← mul_assoc]

private theorem good_point {S : Set ℕ} (hs : ∀ q ∈ S, Split p q) (h : ¬Rich S) :
    ∃ i j : ℕ, ∀ q ∈ S, ¬q ∣ Ideal.absNorm (E.point (1 + 2 * p * j, p + 1 + 2 * p * i)) := by
  classical
  obtain ⟨C, hC, hc⟩ := E.count_split_divisors
  obtain ⟨M, hm, htail⟩ := reciprocal_tail h
  have hp := (Fact.out : p.Prime).pos
  have hd : 0 < C * (scale p : ℝ) := by unfold scale; positivity
  obtain ⟨s, hs', hsmall⟩ := htail (exp (-6 * M) / (C * scale p)) (by positivity)
  let L := ∏ q ∈ s, q
  have hL : 0 < L := prod_pos fun q hq => (hs q (hs' hq)).1.pos
  have hl := points_lower (fun q hq => hs q (hs' hq)) (hm s hs') L rfl
  by_contra! hbad
  let t := {q ∈ range (scale p * L ^ 2 + 1) | q ∈ S ∧ q ∉ s}
  have hsub : (t : Set ℕ) ⊆ S := fun _ hq => (mem_filter.mp hq).2.1
  have ht := hsmall t hsub (disjoint_left.mpr fun _ hq hqt => (mem_filter.mp hqt).2.2 hq)
  have hbad' (a) (ha : a ∈ points p L s) : ∃ q ∈ t, q ∣ Ideal.absNorm (E.point a) := by
    obtain ⟨hn, hu, -, he, i, j, rfl⟩ := E.points_spec ha
    obtain ⟨q, hq, hdiv⟩ := hbad i j
    have hq' := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn)) hdiv
    exact ⟨q, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hq'.trans hu)),
      hq, fun hq'' => he q hq'' hdiv⟩, hdiv⟩
  have hle := hl.trans (E.tail_bound hc t (fun q hq => hs q (hsub hq)) hbad')
  rw [lt_div_iff₀ hd, mul_comm] at ht
  rw [mul_right_comm (C * (scale p : ℝ))] at hle
  exact hle.not_gt (mul_lt_mul_of_pos_right ht (by positivity))

/-- For an odd prime p and the field `E` of discriminant −4p, any set S of
split primes with bounded reciprocal sums can be avoided by the norm of a
principal ideal of slope one. The norm is also coprime to 2p. -/
theorem avoiding_principal (hp : p ≠ 2) {S : Set ℕ} (hs : ∀ q ∈ S, Split p q)
    (h : ¬Rich S) : ∃ I : away p (𝓞 K), idealClass p (𝓞 K) I = 1 ∧
      slope E.coord I = 1 ∧ ¬2 ∣ Ideal.absNorm (I : Ideal (𝓞 K)) ∧
      ∀ q ∈ S, ¬q ∣ Ideal.absNorm (I : Ideal (𝓞 K)) := by
  obtain ⟨i, j, hi⟩ := E.good_point hs h
  let a := (1 + 2 * p * j, p + 1 + 2 * p * i)
  have hn : (Ideal.absNorm (E.point a) : ZMod p) ≠ 0 := by
    simp [E.norm_point, a]
  let I : away p (𝓞 K) := ⟨E.point a, hn⟩
  have hspan : (I : Ideal (𝓞 K)) = Ideal.span {E.coord.symm ⟨a.1, a.2⟩} := rfl
  refine ⟨I, ?_, ?_, ?_, hi⟩
  · rw [idealClass_eq_one, hspan]
    infer_instance
  · rw [slope_eq E.coord hspan, RingEquiv.apply_symm_apply]
    simp [a]
  · change ¬2 ∣ Ideal.absNorm (E.point a)
    have hp' : (p : ZMod 2) = 1 := by
      obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
      rw [hk]
      simp [show (2 : ZMod 2) = 0 by decide]
    rw [E.norm_point, ← ZMod.natCast_eq_zero_iff]
    simp [a, hp', show (2 : ZMod 2) = 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
