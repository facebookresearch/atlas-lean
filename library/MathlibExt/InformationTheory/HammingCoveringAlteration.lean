/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.HammingBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

/-! # Finite Hamming covers by averaging and repairing missed words -/

namespace InformationTheory

open scoped BigOperators

-- Each point has exactly V choices of a center that cover it. Repetition is
-- allowed in the initial list; it is removed when the final set is formed.
private theorem repair_regular {W : Type*} [Fintype W] [Nonempty W]
    (B : W → Finset W) (V : ℕ) (hself : ∀ x, x ∈ B x)
    (hsize : ∀ x, (B x).card = V) (m : ℕ) :
    let N := Fintype.card W
    ∃ C : Finset W, (∀ x, ∃ c ∈ C, c ∈ B x) ∧
      C.card ≤ m + N * (N - V) ^ m / N ^ m := by
  classical
  intro N
  let miss := fun b : Fin m → W =>
    Finset.univ.filter fun x : W => ∀ j, b j ∉ B x
  have badLists (x : W) :
      (Finset.univ.filter fun b : Fin m → W => ∀ j, b j ∉ B x).card = (N - V) ^ m := by
    have he :
        (Finset.univ.filter fun b : Fin m → W => ∀ j, b j ∉ B x) =
          Fintype.piFinset (fun _ : Fin m => (B x)ᶜ) := by
      ext b
      simp [Fintype.mem_piFinset]
    rw [he, Fintype.card_piFinset]
    simp [Finset.card_compl, hsize, N]
  have census : (∑ b : Fin m → W, (miss b).card) = N * (N - V) ^ m := by
    calc
      _ = ∑ b : Fin m → W, ∑ x : W, if ∀ j, b j ∉ B x then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [miss, Finset.sum_boole]
      _ = ∑ x : W, ∑ b : Fin m → W, if ∀ j, b j ∉ B x then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = _ := by simp [Finset.sum_boole, badLists, N]
  obtain ⟨b, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m → W))
    (fun u => (miss u).card) Finset.univ_nonempty
  have hNp : 0 < N := Fintype.card_pos
  have hmiss : (miss b).card ≤ N * (N - V) ^ m / N ^ m := by
    apply (Nat.le_div_iff_mul_le (pow_pos hNp _)).mpr
    calc
      (miss b).card * N ^ m = ∑ _u : Fin m → W, (miss b).card := by
        simp [N, Nat.mul_comm]
      _ ≤ ∑ u : Fin m → W, (miss u).card :=
        Finset.sum_le_sum fun u hu => hmin u hu
      _ = _ := census
  let initial := Finset.univ.image b
  refine ⟨initial ∪ miss b, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ miss b
    · exact ⟨x, Finset.mem_union.mpr (Or.inr hx), hself x⟩
    · have hh : ∃ j, b j ∈ B x := by
        by_contra! h
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨j, hj⟩ := hh
      exact ⟨b j, Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)), hj⟩
  · have hinit : initial.card ≤ m := by
      simpa [initial] using
        (Finset.card_image_le : (Finset.univ.image b).card ≤ (Finset.univ : Finset (Fin m)).card)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hinit hmiss)

-- A batch of floor(N/V)+1 independent choices at least halves the expected miss count.
private theorem halve_power {N V : ℕ} (hv : 0 < V) (hvN : V ≤ N) :
    2 * (N - V) ^ (N / V + 1) ≤ N ^ (N / V + 1) := by
  let a := N - V
  let q := N / V
  have hadd : a + V = N := Nat.sub_add_cancel hvN
  have hgap : a ≤ (q + 1) * V := by
    have h : N < V * (N / V + 1) := Nat.lt_mul_div_succ N hv
    exact (Nat.sub_le N V).trans (by simpa [q, Nat.mul_comm] using h.le)
  have hbern : a ^ (q + 1) + ((q + 1) * V) * a ^ q ≤ (a + V) ^ (q + 1) := by
    have h := pow_add_mul_le_add_pow (R := ℕ) (a := a) (b := V)
      (Nat.zero_le _) (Nat.zero_le _) (q + 1)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  calc
    2 * a ^ (q + 1) = a ^ (q + 1) + a * a ^ q := by rw [pow_succ]; ring
    _ ≤ a ^ (q + 1) + ((q + 1) * V) * a ^ q :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hgap) _
    _ ≤ (a + V) ^ (q + 1) := hbern
    _ = N ^ (q + 1) := by rw [hadd]

/-- **Covering the binary cube by repairing a finite list of Hamming centers.**
Let `N = 2^n` and let `V` be the size of one closed ball of integer radius `r`. Every cover
has `N ≤ |C| V`. For any initial list length `m`, there is a cover with at most `m` plus
`floor(N (N−V)^m / N^m)` centers. In particular a cover of size at most
`n * (floor(N/V) + 1) + 1` suffices. The encoder can assign each source word to a center
within the radius: the conclusion is a cover of all words, not an average-distortion bound.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §27.2, (27.9), p. 528, and Exercise V.26(a,b), pp. 551–552. The exercise
asks for volume and probabilistic bounds proving the asymptotic covering exponent. The exact
finite repair estimate and the integer batch bound are proved here; the asymptotic formula
itself is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hamming_covering_alteration (n r : ℕ) :
    let N := 2 ^ n
    let V := ∑ j ∈ Finset.range (r + 1), n.choose j
    let covers := fun C : Finset (Fin n → Bool) =>
      ∀ x : Fin n → Bool, ∃ c ∈ C, hammingDist x c ≤ r
    (∀ C, covers C → N ≤ C.card * V) ∧
      (∀ m : ℕ, ∃ C, covers C ∧ C.card ≤ m + N * (N - V) ^ m / N ^ m) ∧
      ∃ C, covers C ∧ C.card ≤ n * (N / V + 1) + 1 := by
  classical
  intro N V covers
  have hcard : Fintype.card (Fin n → Bool) = N := by simp [N]
  have hball (x : Fin n → Bool) : (Hamming.ball x r).card = V := by
    simp [Hamming.card_ball, V]
  have hself (x : Fin n → Bool) : x ∈ Hamming.ball x r := by simp
  have allLengths (m : ℕ) : ∃ C, covers C ∧ C.card ≤ m + N * (N - V) ^ m / N ^ m := by
    obtain ⟨C, hC, hsize⟩ := repair_regular (fun x : Fin n → Bool => Hamming.ball x r)
      V hself hball m
    refine ⟨C, ?_, by simpa only [hcard] using hsize⟩
    intro x
    obtain ⟨c, hc, hxc⟩ := hC x
    exact ⟨c, hc, Hamming.mem_ball.mp hxc⟩
  refine ⟨?_, allLengths, ?_⟩
  · intro C hC
    have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆
        C.biUnion (fun c => Hamming.ball c r) := by
      intro x _
      obtain ⟨c, hc, hd⟩ := hC x
      exact Finset.mem_biUnion.mpr ⟨c, hc, Hamming.mem_ball.mpr
        (by simpa only [hammingDist_comm c x] using hd)⟩
    calc
      N = (Finset.univ : Finset (Fin n → Bool)).card := by rw [Finset.card_univ, hcard]
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, (Hamming.ball c r).card := Finset.card_biUnion_le
      _ = C.card * V := by simp [hball]
  · let x₀ : Fin n → Bool := fun _ => false
    have hv : 0 < V := (hball x₀) ▸ Finset.card_pos.mpr ⟨x₀, hself x₀⟩
    have hvN : V ≤ N := by
      rw [← hball x₀, ← hcard]
      exact Finset.card_le_univ _
    let s := N / V + 1
    have half : 2 * (N - V) ^ s ≤ N ^ s := halve_power hv hvN
    have many : N * (N - V) ^ (s * n) ≤ N ^ (s * n) := by
      calc
        N * (N - V) ^ (s * n) = (2 * (N - V) ^ s) ^ n := by
          simp only [N, mul_pow, pow_mul]
        _ ≤ (N ^ s) ^ n := Nat.pow_le_pow_left half n
        _ = _ := (pow_mul N s n).symm
    have hNp : 0 < N := by dsimp only [N]; positivity
    have hrem : N * (N - V) ^ (s * n) / N ^ (s * n) ≤ 1 := by
      calc
        _ ≤ N ^ (s * n) / N ^ (s * n) := Nat.div_le_div_right many
        _ = 1 := Nat.div_self (pow_pos hNp _)
    obtain ⟨C, hC, hlen⟩ := allLengths (s * n)
    exact ⟨C, hC, by
      change C.card ≤ n * s + 1
      rw [Nat.mul_comm n s]
      exact hlen.trans (Nat.add_le_add_left hrem _)⟩

end InformationTheory
