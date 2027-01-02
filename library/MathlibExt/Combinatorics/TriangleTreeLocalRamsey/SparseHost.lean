/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleTreeLocalRamsey.Exposure
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Zify

/-!
# A sparse host for monochromatic rings

We forbid *all* small edge sets with too small an exponent, not just unions of rings.
Group witnesses by their number of endpoints. On a given set of `v` tagged vertices
there are at most `2^(v²)` possible edge sets, a factor independent of the part size.
-/

open Finset Filter

namespace MathlibExt.Combinatorics.TriangleTreeLocalRamsey

variable {n a b w t M : ℕ}

/-- The integer `av+(b-a)e` assigned to a configuration of `v` vertices and `e` edges. -/
@[expose] public def score (a b v e : ℕ) : ℤ :=
  (a : ℤ) * v + ((b : ℤ) - a) * e

private def supportSize (S : Finset (Fin n × Fin n)) := (ends (S.image cross)).card

private def forbidden (n a b w : ℕ) :=
  univ.filter fun S : Finset (Fin n × Fin n) => S.Nonempty ∧ S.card ≤ w ∧ supportSize S ≤ w ∧
    score a b (supportSize S) S.card < (a : ℤ) + b

private def overhead (w : ℕ) := (w + 1) * (2 ^ w * 2 ^ (w ^ 2))

private theorem support_count (B : Finset (Finset (Fin n × Fin n))) (v : ℕ) :
    (B.filter fun S => supportSize S = v).card ≤ (2 * n) ^ v * 2 ^ (v ^ 2) := by
  let sets := (univ : Finset (Fin n ⊕ Fin n)).powersetCard v
  let inside (U : Finset (Fin n ⊕ Fin n)) :=
    univ.filter fun p : Fin n × Fin n => Sum.inl p.1 ∈ U ∧ Sum.inr p.2 ∈ U
  have sub : (B.filter fun S => supportSize S = v) ⊆ sets.biUnion fun U => (inside U).powerset := by
    intro S hS
    refine mem_biUnion.mpr ⟨ends (S.image cross), mem_powersetCard.mpr
      ⟨subset_univ _, (mem_filter.mp hS).2⟩, mem_powerset.mpr ?_⟩
    intro p hp
    have h : (cross p).toFinset ⊆ ends (S.image cross) :=
      fun _ hx => mem_biUnion.mpr ⟨_, mem_image_of_mem _ hp, hx⟩
    exact mem_filter.mpr ⟨mem_univ _, h (by simp [cross]), h (by simp [cross])⟩
  refine (card_le_card sub).trans ?_
  have bound (U) (hU : U ∈ sets) : (inside U).powerset.card ≤ 2 ^ (v ^ 2) := by
    rw [card_powerset]
    apply Nat.pow_le_pow_right (by decide)
    have hu := (mem_powersetCard.mp hU).2
    rw [sq, ← hu, ← card_product]
    apply card_le_card_of_injOn (fun p => (Sum.inl p.1, Sum.inr p.2))
    · exact fun _ hp => mem_product.mpr (mem_filter.mp hp).2
    · intro p _ q _ h
      simpa [Prod.ext_iff] using h
  refine (card_biUnion_le_card_mul _ _ _ bound).trans (Nat.mul_le_mul_right _ ?_)
  rw [show sets = _ from rfl, card_powersetCard, card_univ, Fintype.card_sum, Fintype.card_fin,
    ← two_mul]
  exact Nat.choose_le_pow _ _

private theorem weight_one (ht : 0 < t) (hn : n = t ^ a) (hm : M = t ^ (a + b))
    {S : Finset (Fin n × Fin n)} (he : S.card ≤ M)
    (hbad : score a b (supportSize S) S.card < (a : ℤ) + b) :
    n ^ supportSize S * (M ^ S.card * (n ^ 2) ^ (M - S.card)) * t ≤ M * (n ^ 2) ^ M := by
  have exp : a * supportSize S + ((a + b) * S.card + a * 2 * (M - S.card)) + 1 ≤
      a + b + a * 2 * M := by
    zify [he]
    unfold score at hbad
    linarith
  have h := Nat.pow_le_pow_right ht exp
  rw [pow_add _ _ 1, pow_one, pow_add _ (a * supportSize S), pow_add _ ((a + b) * S.card),
    pow_add _ (a + b), pow_mul _ a (supportSize S), pow_mul _ (a + b) S.card,
    pow_mul _ (a * 2) (M - S.card), pow_mul _ (a * 2) M, pow_mul _ a 2, ← hn, ← hm] at h
  exact h

private theorem total_weight (ht : 16 * overhead w < t) (hn : n = t ^ a)
    (hm : M = t ^ (a + b)) (hw : w ≤ M) {q : ℕ} (hq : M = 4 * q) (hM : 0 < M) :
    4 * (∑ S ∈ forbidden n a b w, M ^ S.card * (n ^ 2) ^ (M - S.card)) < q * (n ^ 2) ^ M := by
  let B := forbidden n a b w
  let F (S : Finset (Fin n × Fin n)) := M ^ S.card * (n ^ 2) ^ (M - S.card)
  let X := M * (n ^ 2) ^ M
  have ht' : 0 < t := by omega
  have hn' : 0 < n := hn.symm ▸ Nat.pow_pos ht'
  have hv (S) (hS : S ∈ B) : supportSize S ∈ range (w + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2.2.2.1)
  have bound (v : ℕ) (h : v ∈ range (w + 1)) :
      (∑ S ∈ B.filter fun S => supportSize S = v, F S) * t ≤ 2 ^ w * 2 ^ (w ^ 2) * X := by
    have hle := Nat.le_of_lt_succ (mem_range.mp h)
    let A := B.filter fun S => supportSize S = v
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn' : 0 < n ^ v)
    calc
      _ = ∑ S ∈ A, n ^ v * (F S * t) := by rw [sum_mul, mul_sum]
      _ ≤ ∑ _ ∈ A, X := by
        apply sum_le_sum
        intro S hS
        obtain ⟨hs, eq⟩ := mem_filter.mp hS
        obtain ⟨_, he, _, bad⟩ := (mem_filter.mp hs).2
        rw [← eq, ← mul_assoc]
        exact weight_one ht' hn hm (he.trans hw) bad
      _ = A.card * X := by simp
      _ ≤ (2 * n) ^ v * 2 ^ (v ^ 2) * X := Nat.mul_le_mul_right _ (support_count B v)
      _ = n ^ v * (2 ^ v * 2 ^ (v ^ 2) * X) := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hle)
          (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hle _))))
  have all : (∑ S ∈ B, F S) * t ≤ overhead w * X := by
    rw [← sum_fiberwise_of_maps_to hv F, sum_mul]
    exact (sum_le_sum bound).trans_eq (by simp [overhead, mul_assoc])
  have hi := Nat.mul_lt_mul_of_pos_right ht (show 0 < X by unfold X; positivity)
  change 4 * (∑ S ∈ B, F S) < q * (n ^ 2) ^ M
  apply Nat.lt_of_mul_lt_mul_right (a := t)
  have hx : X = 4 * (q * (n ^ 2) ^ M) := by unfold X; rw [← mul_assoc, ← hq]
  linarith only [Nat.mul_le_mul_left 16 all, hi, congrArg (t * ·) hx]

private theorem monochromatic {W : Finset (Fin n × Fin n)} {L : ℕ}
    {T : Finset (Finset (Fin n × Fin n))}
    (cov : ∀ I : Finset (Fin n × Fin n), (∀ A ⊆ I.image cross, ¬ IsRing L A) →
      ∃ Y ∈ T, I ⊆ Y) (esc : ∀ X ∈ T, ∀ Y ∈ T, ¬ W ⊆ X ∪ Y)
    (χ : Sym2 (Fin n ⊕ Fin n) → Fin 2) :
    ∃ A ⊆ W.image cross, IsRing L A ∧ ∃ c, ∀ e ∈ A, χ e = c := by
  by_contra h
  let I (c : Fin 2) := W.filter fun e => χ (cross e) = c
  have hole (c : Fin 2) : ∃ Y ∈ T, I c ⊆ Y := by
    apply cov
    intro A ha hring
    refine h ⟨A, ha.trans (image_subset_image (filter_subset _ _)), hring, c, ?_⟩
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (ha he)
    exact (mem_filter.mp hp).2
  obtain ⟨X, hx, hx'⟩ := hole 0
  obtain ⟨Y, hy, hy'⟩ := hole 1
  apply esc X hx Y hy
  intro p hp
  rcases show χ (cross p) = 0 ∨ χ (cross p) = 1 by omega with h | h
  · exact mem_union_left _ (hx' (mem_filter.mpr ⟨hp, h⟩))
  · exact mem_union_right _ (hy' (mem_filter.mpr ⟨hp, h⟩))

/-- For `L = 2d ≥ 3`, `h > 0`, `a = (L-1)h` and `b = h+1`, there are arbitrarily large
finite hosts forcing a monochromatic ring of length `L` in every two-coloring of unordered
pairs. Every nonempty subset of host edges with at most `w` edges and at most `w` endpoints
has score at least `a+b`. -/
public theorem sparse_host (d h a b w k : ℕ) (hd : 3 ≤ 2 * d) (hh : 0 < h)
    (ha : a = (2 * d - 1) * h) (hb : b = h + 1) :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (H : Finset (Sym2 V)),
      k ≤ Fintype.card V ∧
      (∀ S ⊆ H, S.Nonempty → S.card ≤ w → (ends S).card ≤ w →
        (a : ℤ) + b ≤ score a b (ends S).card S.card) ∧
      ∀ χ : Sym2 V → Fin 2, ∃ A ⊆ H, IsRing (2 * d) A ∧ ∃ c, ∀ e ∈ A, χ e = c := by
  obtain ⟨K, n₀, cover⟩ := ring_containers d hd
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (pair_decay a K)
  let t := 4 * (t₀ + n₀ + k + w + 16 * overhead w + 1)
  let n := t ^ a
  let Q := t ^ (a + h)
  let M := t ^ (a + b)
  let s := t ^ ((2 * d - 2) * h)
  have ht : 0 < t := by unfold t; omega
  have hn : t ≤ n := Nat.le_self_pow (by rw [ha]; exact Nat.mul_ne_zero (by omega) hh.ne') _
  have hM : t ≤ M := Nat.le_self_pow (by omega : a + b ≠ 0) _
  have hq : 4 ∣ Q := dvd_trans (by unfold t; exact dvd_mul_right _ _) (dvd_pow_self t (by omega))
  obtain ⟨q, hq⟩ := hq
  have hpos : 0 < q := by
    have hp : 0 < Q := by unfold Q; positivity
    omega
  have hm : M = 4 * (t * q) := by
    calc
      M = t * Q := by unfold M Q; rw [hb, ← add_assoc, pow_succ']
      _ = _ := by rw [hq]; ring
  have hscale : n ^ (2 * d - 2) = s ^ (2 * d - 1) := by
    unfold n s
    rw [ha, ← pow_mul, ← pow_mul]
    ring_nf
  have hQ : Q * s = n ^ 2 := by
    unfold Q s n
    rw [← pow_add, ← pow_mul, ha]
    congr 1
    have he : 2 * d - 1 = 2 * d - 2 + 1 := by omega
    rw [he]
    ring
  obtain ⟨T, hT, small, cov⟩ := cover n s Q (by unfold t at *; omega) (by unfold s; positivity)
    hQ hscale
  have hp : (T.card : ℝ) ^ 2 * (81 / 128 : ℝ) ^ (t * q) < 1 / 4 := by
    have hle : (T.card : ℝ) ≤ ((t : ℝ) ^ (2 * a)) ^ (K * (4 * q)) := by
      rw [← hq, mul_comm 2 a, pow_mul (t : ℝ) a 2]
      unfold n at hT
      exact_mod_cast hT
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2)
      (by positivity)) (ht₀ t (by unfold t; omega) q hpos)
  have hw : w ≤ M := by unfold t at hM; omega
  have hwgt := total_weight (by unfold t; omega : 16 * overhead w < t) (rfl : n = t ^ a)
    (rfl : M = t ^ (a + b)) hw hm (ht.trans_le hM)
  obtain ⟨W, safe, esc⟩ := sample (forbidden n a b w) T (by simp [sq]) (by positivity) hm
    small hp (fun _ hs => (mem_filter.mp hs).2.1) hwgt
  refine ⟨Fin n ⊕ Fin n, inferInstance, inferInstance, W.image cross, ?_, ?_, monochromatic cov esc⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    unfold t at hn
    omega
  intro S hS hne he hv
  obtain ⟨R, hr, rfl⟩ := subset_image_iff.mp hS
  rw [card_image_of_injective _ cross_injective] at he ⊢
  exact le_of_not_gt fun bad => safe R (mem_filter.mpr
    ⟨mem_univ _, hne.of_image, he, hv, bad⟩) hr

end MathlibExt.Combinatorics.TriangleTreeLocalRamsey
