/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.ShiftTuples
public import MathlibExt.NumberTheory.GapCover.WeightedBox
public import MathlibExt.NumberTheory.GapCover.RandomResidues
import MathlibExt.NumberTheory.GapCover.VoteMoment
import Mathlib.Tactic

/-!
# Votes after random sieving

Keep a row entry only if the entire tuple survives. For votes in one row,
the common set of test points is empty, so its avoidance indicator is always one.
For votes reaching a given prime, the common event is survival of that prime.
In both cases the bound on `k² B` controls the total weight of exceptional neighbors.
-/

open Finset Real
open scoped BigOperators

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {S P Q : Finset ℕ} {w k p q y : ℕ} {ε B D T δ : ℝ} {b : ℕ → ℕ → ℝ}

/-- The moduli exceed one and joint survival up to `2 k` points bounded by
`2 y` has relative error at most `ε ≥ 0`. -/
public structure JointLaw (S : Finset ℕ) (k y : ℕ) (ε : ℝ) : Prop where
  moduli : ∀ p ∈ S, 1 < p
  error : 0 ≤ ε
  joint : ∀ U : Finset ℕ, U.card ≤ 2 * k → (∀ x ∈ U, x ≤ 2 * y) →
    |(𝔼 a : Draw S, avoids a U) - survival S ^ U.card| ≤ ε * survival S ^ U.card

/-- The vote of a row entry after the draw, divided by the independent
survival prediction for the tuple. -/
@[expose] public def vote (w k : ℕ) (b : ℕ → ℕ → ℝ) (a : Draw S) (p n : ℕ) : ℝ :=
  b p n * avoids a (shiftTuple w k p n) / survival S ^ k

/-- With moduli greater than one and nonnegative weights the votes are nonnegative. -/
public lemma vote_nonneg (hS : ∀ p ∈ S, 1 < p) (hb : ∀ p n, 0 ≤ b p n)
    (w k : ℕ) (a : Draw S) (p n : ℕ) : 0 ≤ vote w k b a p n :=
  div_nonneg (mul_nonneg (hb _ _) (avoids_bounds _ _).1) (pow_nonneg (survival_bounds hS).1.le _)

private lemma tuple_moment {I : Type} (H : JointLaw S k y ε)
    (s : Finset I) (F : I → Finset ℕ) (f : I → ℝ) (C : Finset ℕ)
    (hC : 𝔼 a : Draw S, avoids a C = survival S ^ C.card)
    (hc : ∀ i ∈ s, C ⊆ F i) (hf : ∀ i ∈ s, 0 ≤ f i) (hsize : ∀ i ∈ s, (F i).card = k)
    (hu : ∀ i ∈ s, ∀ n ∈ F i, n ≤ 2 * y)
    (N : I → Finset I) (hn : ∀ i ∈ s, N i ⊆ s)
    (hsmall : ∀ i ∈ s, ∑ j ∈ N i, f j ≤ ε * (survival S ^ k) ^ 2)
    (hgood : ∀ i ∈ s, ∀ j ∈ s, j ∉ N i → F i ∩ F j = C) :
    let m := ∑ i ∈ s, f i
    let σ := survival S ^ C.card
    let Z := fun a : Draw S => ∑ i ∈ s, f i * avoids a (F i) / survival S ^ k
    𝔼 a : Draw S, (σ * Z a - m * avoids a C) ^ 2 ≤ ε * σ * (3 * m ^ 2 + σ * m) := by
  let : Nonempty (Draw S) := ⟨fun p => ⟨0, Nat.zero_lt_one.trans (H.moduli _ p.property)⟩⟩
  have hσ := (survival_bounds H.moduli).1
  refine vote_moment s f (fun i a => avoids a (F i)) (fun a => avoids a C)
    (by positivity : 0 < survival S ^ C.card) (by positivity : 0 < survival S ^ k)
    H.error hf ?_ ?_ ?_ N hn hsmall ?_
  · simpa only [← avoids_union, union_idempotent] using hC
  · intro i hi
    simp_rw [← avoids_union, union_eq_left.mpr (hc i hi)]
    have h := H.joint (F i) (by rw [hsize i hi]; omega) (hu i hi)
    rw [hsize i hi] at h
    linarith [(abs_le.mp h).1]
  · intro i hi j hj
    simp_rw [← avoids_union]
    exact (expect_le_expect fun a _ => (avoids_bounds a _).2).trans_eq (Fintype.expect_const _)
  · intro i hi j hj hj'
    simp_rw [← avoids_union]
    have he := card_union_add_card_inter (F i) (F j)
    rw [hgood i hi j hj hj', hsize i hi, hsize j hj] at he
    have h := H.joint (F i ∪ F j) (by omega) (by
      intro n h
      rcases mem_union.mp h with h | h
      · exact hu i hi n h
      · exact hu j hj n h)
    have he' : survival S ^ (F i ∪ F j).card * survival S ^ C.card =
        (survival S ^ k) ^ 2 := by rw [← pow_add, he, pow_add, sq]
    rw [le_div_iff₀ (by positivity : 0 < survival S ^ C.card), ← he', ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [(abs_le.mp h).2]

private lemma neighbors_small {I : Type}
    (hs : k ^ 2 * B ≤ ε * (survival S ^ k) ^ 2) (hb : 0 ≤ B)
    (s : Finset I) (f : I → ℝ) (hf : ∀ i, f i ≤ B) (hc : s.card ≤ k ^ 2) :
    ∑ i ∈ s, f i ≤ ε * (survival S ^ k) ^ 2 := by
  refine (sum_le_card_nsmul s f B (fun i _ => hf i)).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb).trans hs

/-- Assume `JointLaw S k y ε`, `BoxShape P Q w k y`, and `WeightedBox P Q (offsets w k) y B T δ b`
with `k² B ≤ ε (survival S)^(2k)`. For each `p ∈ P`, the expected positive part of the total
vote on `[1,y]` at step `p` minus one is at most `2 ε`. -/
public theorem expected_row_excess (H : JointLaw S k y ε) (hs : BoxShape P Q w k y)
    (hb : WeightedBox P Q (offsets w k) y B T δ b)
    (hsmall : k ^ 2 * B ≤ ε * (survival S ^ k) ^ 2) (hp : p ∈ P) :
    𝔼 a : Draw S, max ((∑ n ∈ Icc 1 y, vote w k b a p n) - 1) 0 ≤ 2 * ε := by
  let : Nonempty (Draw S) := ⟨fun p => ⟨0, Nat.zero_lt_one.trans (H.moduli _ p.property)⟩⟩
  let F := shiftTuple w k p
  let N (n : ℕ) := {m ∈ Icc 1 y | ¬ Disjoint (F n) (F m)}
  have h := tuple_moment H (Icc 1 y) F (b p) ∅ (by simp)
    (fun _ _ => empty_subset _) (fun n _ => hb.nonneg p n)
    (fun n _ => card_shiftTuple w k n (hs.steps p hp).1.pos)
    (fun _ hn => hs.upper hp (mem_Icc.mp hn).2) N (fun _ _ => filter_subset _ _)
    (fun n _ => neighbors_small hsmall ((hb.nonneg 0 0).trans (hb.bound 0 0)) _ _ (hb.bound p)
      (card_intersecting_starts w k p n y)) (by
        intro i _ j hj hn
        have hd : Disjoint (F i) (F j) := by
          by_contra hd
          exact hn (mem_filter.mpr ⟨hj, hd⟩)
        exact disjoint_iff_inter_eq_empty.mp hd)
  apply vote_excess _ (sum_nonneg fun n _ => hb.nonneg p n) (hb.row p hp) H.error
  simpa only [card_empty, pow_zero, avoids_empty, one_mul, mul_one, vote, F] using h

/-- Assume `JointLaw S k y ε`, `BoxShape P Q w k y`, and `WeightedBox P Q (offsets w k) y B T δ b`
with `k² B ≤ ε (survival S)^(2k)`. For `q ∈ Q` with original score at least `2 D` times
survival and `D ≥ 1`, the expected value of the survival indicator times the exponential
of the negative vote score is at most `survival S * (exp (-D) + 16 ε)`. -/
public theorem expected_target_miss (H : JointLaw S k y ε) (hs : BoxShape P Q w k y)
    (hb : WeightedBox P Q (offsets w k) y B T δ b)
    (hsmall : k ^ 2 * B ≤ ε * (survival S ^ k) ^ 2) (hq : q ∈ Q)
    (hD : 1 ≤ D) (ht : 2 * D * survival S ≤ score P (offsets w k) b q) :
    𝔼 a : Draw S, avoids a {q} * exp (-score P (offsets w k) (vote w k b a) q) ≤
      survival S * (exp (-D) + 16 * ε) := by
  let s := P ×ˢ (univ : Finset (Fin k))
  let start (i : ℕ × Fin k) := q - offsets w k i.2 * i.1
  let F (i : ℕ × Fin k) := shiftTuple w k i.1 (start i)
  let f (i : ℕ × Fin k) := b i.1 (start i)
  let N (i : ℕ × Fin k) := ({i.1} : Finset ℕ) ×ˢ (univ : Finset (Fin k))
  have hp (i) (hi : i ∈ s) := (mem_product.mp hi).1
  have hq' (i) (hi : i ∈ s) : q ∈ F i :=
    mem_image.mpr ⟨i.2, mem_univ _, (hs.start (hp i hi) hq i.2).2⟩
  have hm := expect_avoids_singleton (fun p h => Nat.zero_lt_one.trans (H.moduli p h)) q
  have h := tuple_moment H s F f {q} (by simpa using hm)
    (fun i hi => singleton_subset_iff.mpr (hq' i hi)) (fun _ _ => hb.nonneg _ _)
    (fun i hi => card_shiftTuple _ _ _ (hs.steps _ (hp i hi)).1.pos)
    (fun i hi => hs.upper (hp i hi) (mem_Icc.mp (hs.start (hp i hi) hq i.2).1).2) N
    (fun i hi => product_subset_product (singleton_subset_iff.mpr (hp i hi)) (Subset.refl _))
    (fun i _ => neighbors_small hsmall ((hb.nonneg 0 0).trans (hb.bound 0 0)) _ _
      (fun _ => hb.bound _ _) (by simpa [N] using Nat.le_self_pow (by decide : 2 ≠ 0) k))
    (fun i hi j hj hn => hs.inter_eq (hp i hi) (hp j hj)
      (fun h => hn (mem_product.mpr ⟨mem_singleton.mpr h.symm, mem_univ _⟩))
      (hq' i hi) (hq' j hj))
  refine vote_miss _ _ (survival_bounds H.moduli).1 H.error ?_ ?_ hm hD ht ?_
  · intro a
    unfold avoids
    split <;> simp
  · intro a
    exact sum_nonneg fun p _ => sum_nonneg fun _ _ =>
      vote_nonneg H.moduli hb.nonneg w k a _ _
  · simpa only [s, sum_product, f, start, F, card_singleton, pow_one, score, vote] using h

end

end MathlibExt.NumberTheory.GapCover
