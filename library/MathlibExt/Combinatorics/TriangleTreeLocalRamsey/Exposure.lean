/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleTreeLocalRamsey.DenseRings
import Mathlib.Data.Fintype.Prod

/-!
# Uniform lists and deletion

An entry of a list may occur several times. We discard one position per witness, where a
witness specifies a position for each element of a forbidden set. The surviving entries
escape every pair of containers because the tail estimate also counts positions.
-/

open Finset

namespace MathlibExt.Combinatorics.TriangleTreeLocalRamsey

variable {V : Type} [DecidableEq V] [Fintype V] {M q N : ℕ}

private def hot (M q : ℕ) (U : Finset V) : Finset (Fin M → V) :=
  univ.filter fun f => 3 * q ≤ (univ.filter fun j => f j ∈ U).card

private theorem hot_bound (U : Finset V) (hN : Fintype.card V = N) (hm : M = 4 * q)
    (hu : 2 * U.card ≤ N) :
    ((hot M q U).card : ℝ) ≤ (81 / 128 : ℝ) ^ q * (N : ℝ) ^ M := by
  let w (x : V) : ℝ := 1 + if x ∈ U then 1 else 0
  let X (f : Fin M → V) := (univ.filter fun j => f j ∈ U).card
  have prod (f : Fin M → V) : (2 : ℝ) ^ X f = ∏ j, w (f j) := by
    unfold X
    rw [← prod_const, prod_filter]
    apply prod_congr rfl
    intro j _
    simp only [w]
    split <;> norm_num
  have mom : ∑ f : Fin M → V, (2 : ℝ) ^ X f = (N + (U.card : ℝ)) ^ M := by
    simp_rw [prod]
    rw [← Fintype.prod_sum]
    have eq : ∑ x, w x = (N : ℝ) + U.card := by simp [w, sum_add_distrib, hN]
    simp [eq]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2 : ℝ) ^ (3 * q))
  calc
    _ = ∑ _ ∈ hot M q U, (2 : ℝ) ^ (3 * q) := by simp
    _ ≤ ∑ f ∈ hot M q U, (2 : ℝ) ^ X f :=
      sum_le_sum fun _ hf => pow_le_pow_right₀ (by norm_num) (mem_filter.mp hf).2
    _ ≤ ∑ f : Fin M → V, (2 : ℝ) ^ X f :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ ≤ (3 / 2 * (N : ℝ)) ^ M := by
      rw [mom]
      have hu' : 2 * (U.card : ℝ) ≤ N := by exact_mod_cast hu
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by
      rw [hm, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      ring

private theorem escape_pairs (T : Finset (Finset V)) (hN : Fintype.card V = N)
    (hn : 0 < N) (hm : M = 4 * q) (ht : ∀ Y ∈ T, 4 * Y.card ≤ N)
    (hp : (T.card : ℝ) ^ 2 * (81 / 128 : ℝ) ^ q < 1 / 4) :
    4 * ((T ×ˢ T).biUnion fun p => hot M q (p.1 ∪ p.2)).card < N ^ M := by
  let A (p : Finset V × Finset V) := hot M q (p.1 ∪ p.2)
  have h : (((T ×ˢ T).biUnion A).card : ℝ) ≤
      (T.card : ℝ) ^ 2 * (81 / 128 : ℝ) ^ q * (N : ℝ) ^ M := by
    calc
      _ ≤ ((∑ p ∈ T ×ˢ T, (A p).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ ∈ T ×ˢ T, (81 / 128 : ℝ) ^ q * (N : ℝ) ^ M := by
        rw [Nat.cast_sum]
        refine sum_le_sum fun p hp => hot_bound _ hN hm ?_
        obtain ⟨hx, hy⟩ := mem_product.mp hp
        have hx' := ht _ hx
        have hy' := ht _ hy
        have := card_union_le p.1 p.2
        omega
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, sq]; ring
  have hi := h.trans_lt (mul_lt_mul_of_pos_right hp (by positivity : 0 < (N : ℝ) ^ M))
  have bound : 4 * (((T ×ˢ T).biUnion A).card : ℝ) < (N : ℝ) ^ M := by linarith
  exact_mod_cast bound

private def witnesses (B : Finset (Finset V)) (f : Fin M → V) : ℕ :=
  ∑ S ∈ B, (univ.filter fun u : ↥S → Fin M => ∀ x : ↥S, f (u x) = x.val).card

private theorem witness_bound (B : Finset (Finset V)) (M : ℕ) (hN : Fintype.card V = N) :
    (∑ f : Fin M → V, witnesses B f) ≤ ∑ S ∈ B, M ^ S.card * N ^ (M - S.card) := by
  unfold witnesses
  rw [sum_comm]
  apply sum_le_sum
  intro S _
  have h := prescribed (univ : Finset (Fin M → V)) id id (fun _ _ he => he) S
  rw [hN] at h
  simp only [card_filter, id_eq] at h ⊢
  rw [sum_comm]
  exact h

omit [Fintype V] in
private theorem erase_witnesses (B : Finset (Finset V)) (hne : ∀ S ∈ B, S.Nonempty)
    (f : Fin M → V) : ∃ J : Finset (Fin M), M ≤ J.card + witnesses B f ∧
      ∀ S ∈ B, ¬ S ⊆ J.image f := by
  classical
  let F (S : Finset V) := univ.filter fun u : ↥S → Fin M => ∀ x : ↥S, f (u x) = x.val
  let cut (S : Finset V) := if h : S.Nonempty then
    (F S).image fun u => u ⟨h.choose, h.choose_spec⟩ else ∅
  let R := B.biUnion cut
  refine ⟨univ \ R, ?_, ?_⟩
  · have hr : R.card ≤ witnesses B f := by
      refine card_biUnion_le.trans (sum_le_sum ?_)
      intro S hS
      simp only [cut, hne S hS, ↓reduceDIte]
      exact card_image_le
    have hh := card_sdiff_add_card_eq_card (subset_univ R)
    rw [card_univ, Fintype.card_fin] at hh
    omega
  intro S hS hsub
  have hx (x : ↥S) : ∃ i ∈ univ \ R, f i = x.val := mem_image.mp (hsub x.property)
  choose u hu he using hx
  let x : ↥S := ⟨(hne S hS).choose, (hne S hS).choose_spec⟩
  apply (mem_sdiff.mp (hu x)).2
  refine mem_biUnion.mpr ⟨S, hS, ?_⟩
  simp only [cut, hne S hS, ↓reduceDIte]
  exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩

/-- Let `V` have positive size `N`, `M = 4q`. If each container in `T` has size
at most `N/4`, `|T|² (81/128)^q < 1/4`, and the summed witness bound for the
nonempty forbidden sets `S` in `B`, `∑ M^|S| N^(M-|S|)`, is below `qN^M/4`, some subset
of `V` contains no forbidden set and is not covered by any two containers. -/
public theorem sample (B T : Finset (Finset V)) (hN : Fintype.card V = N) (hn : 0 < N)
    (hm : M = 4 * q) (ht : ∀ Y ∈ T, 4 * Y.card ≤ N)
    (hp : (T.card : ℝ) ^ 2 * (81 / 128 : ℝ) ^ q < 1 / 4) (hne : ∀ S ∈ B, S.Nonempty)
    (hb : 4 * (∑ S ∈ B, M ^ S.card * N ^ (M - S.card)) < q * N ^ M) :
    ∃ W : Finset V, (∀ S ∈ B, ¬ S ⊆ W) ∧ ∀ X ∈ T, ∀ Y ∈ T, ¬ W ⊆ X ∪ Y := by
  classical
  let A := (T ×ˢ T).biUnion fun p => hot M q (p.1 ∪ p.2)
  let D := univ.filter fun f : Fin M → V => q ≤ witnesses B f
  have ha : 4 * A.card < N ^ M := escape_pairs T hN hn hm ht hp
  have hd : 4 * D.card < N ^ M := by
    have h : q * D.card ≤ ∑ f : Fin M → V, witnesses B f := by
      calc
        _ = ∑ _ ∈ D, q := by simp [mul_comm]
        _ ≤ ∑ f ∈ D, witnesses B f := sum_le_sum fun _ h => (mem_filter.mp h).2
        _ ≤ _ := sum_le_sum_of_subset (subset_univ D)
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    linarith only [hb, Nat.mul_le_mul_left 4 (h.trans (witness_bound B M hN))]
  have hlt : (A ∪ D).card < (univ : Finset (Fin M → V)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, hN]
    have := card_union_le A D
    omega
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  have low : witnesses B f < q := lt_of_not_ge fun h =>
    hf (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  obtain ⟨J, hj, good⟩ := erase_witnesses B hne f
  refine ⟨_, good, ?_⟩
  intro X hx Y hy hsub
  apply hf
  refine mem_union_left _ (mem_biUnion.mpr ⟨(X, Y), mem_product.mpr ⟨hx, hy⟩,
    mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
  refine le_trans (by omega : 3 * q ≤ J.card) (card_le_card ?_)
  exact fun _ h => mem_filter.mpr ⟨mem_univ _, hsub (mem_image_of_mem _ h)⟩

end MathlibExt.Combinatorics.TriangleTreeLocalRamsey
