/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleTreeLocalRamsey.Containers
public import MathlibExt.Combinatorics.TriangleTreeLocalRamsey.Rings
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Zify

/-!
# Long cycles in dense bipartite graphs

We count injective tuples directly, first on one side and then in their common
neighborhoods. To bound a codegree, assign the endpoints of the prescribed edges to
slots. Only the remaining slots have a free label.
-/

open Finset Function

namespace MathlibExt.Combinatorics.TriangleTreeLocalRamsey

noncomputable section

variable {n d L s : ℕ}

/-- The unordered edge from the left copy of `x` to the right copy of `y`. -/
@[expose] public def cross (p : Fin n × Fin n) : Sym2 (Fin n ⊕ Fin n) :=
  s(Sum.inl p.1, Sum.inr p.2)

/-- The tagged endpoints of a cross edge determine the original ordered pair. -/
public theorem cross_injective : Injective (cross (n := n)) := by
  rintro ⟨x, y⟩ ⟨a, b⟩ h
  simpa [cross, Sym2.eq_iff] using h

/-- Suppose a family of length-`L` arrays is distinguished by its coordinatewise labels in
`β`. For each assignment of positions to a finite set `S` of entries, count the arrays in
which each assigned position contains the given entry. The sum of these counts is at most
`L^|S|` times the number of arbitrary labelings of the other `L-|S|` positions. -/
public theorem prescribed {ι V β : Type} [DecidableEq V] [Fintype β]
    (A : Finset ι) (f : ι → Fin L → V) (g : V → β) (inj : Injective fun i => g ∘ f i)
    (S : Finset V) :
    (∑ u : ↥S → Fin L, (A.filter fun i => ∀ x : ↥S, f i (u x) = x.val).card) ≤
      L ^ S.card * Fintype.card β ^ (L - S.card) := by
  classical
  refine le_trans (sum_le_sum (g := fun _ => Fintype.card β ^ (L - S.card)) ?_) (by simp)
  intro u _
  let B := A.filter fun i => ∀ x : ↥S, f i (u x) = x.val
  change B.card ≤ _
  by_cases hb : B.Nonempty
  · obtain ⟨i, hi⟩ := hb
    have hu : Injective u := by
      intro x y hxy
      apply Subtype.ext
      rw [← (mem_filter.mp hi).2 x, ← (mem_filter.mp hi).2 y, hxy]
    let J := univ.image u
    let res (j : B) : ↥(Jᶜ) → β := fun k => g (f j.val k.val)
    have hr : Injective res := by
      intro a b hab
      apply Subtype.ext
      apply inj
      funext k
      by_cases hk : k ∈ J
      · obtain ⟨x, _, rfl⟩ := mem_image.mp hk
        simp only [comp_apply, (mem_filter.mp a.property).2 x, (mem_filter.mp b.property).2 x]
      exact congrFun hab ⟨k, mem_compl.mpr hk⟩
    simpa only [Fintype.card_coe, Fintype.card_fun, card_compl, Fintype.card_fin, J,
      card_image_of_injective _ hu, card_univ] using Fintype.card_le_of_injective res hr
  · simp [not_nonempty_iff_eq_empty.mp hb]

private abbrev Tuple (d n : ℕ) := Fin d ↪ Fin n

private def rows (d : ℕ) (U : Finset (Fin n)) : Finset (Tuple d n) :=
  univ.filter fun f => ∀ i, f i ∈ U

private def cost (d D : ℕ) := 2 * D * (4 * D) ^ d

private theorem count_rows {α : Type} [Fintype α] (U : α → Finset (Fin n)) {D M : ℕ}
    (hn : 0 < n) (hd : 4 * D * d ≤ n) (hm : Fintype.card α ≤ M)
    (h : M * n ≤ D * ∑ i, (U i).card) :
    M * n ^ d ≤ cost d D * ∑ i, (rows d (U i)).card := by
  classical
  let H := univ.filter fun i => n ≤ 2 * D * (U i).card
  have many : M ≤ 2 * D * H.card := by
    have upper : (∑ i ∈ H, 2 * D * (U i).card) ≤ H.card * (2 * D * n) := by
      simpa using sum_le_card_nsmul H (fun i => 2 * D * (U i).card) (2 * D * n)
        (fun i _ => Nat.mul_le_mul_left _ (by simpa using card_le_univ (U i)))
    have low : (∑ i ∈ univ.filter (fun i => ¬ n ≤ 2 * D * (U i).card), 2 * D * (U i).card) ≤
        M * n := by
      refine (sum_le_sum (g := fun _ => n) fun _ hi => le_of_not_ge (mem_filter.mp hi).2).trans ?_
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_univ _).trans hm)
    have split := sum_filter_add_sum_filter_not univ (fun i => n ≤ 2 * D * (U i).card)
      (fun i => 2 * D * (U i).card)
    rw [← mul_sum univ] at split
    apply Nat.le_of_mul_le_mul_right _ hn
    unfold H at upper ⊢
    linarith only [split, upper, low, h]
  have enough (i : α) (hi : i ∈ H) : n ^ d ≤ (4 * D) ^ d * (rows d (U i)).card := by
    have size : n ≤ 4 * D * ((U i).card + 1 - d) := by
      have hh := (mem_filter.mp hi).2
      rw [Nat.mul_sub_left_distrib]
      have : 4 * D * d + n ≤ 4 * D * ((U i).card + 1) := by
        linarith only [hd, hh, Nat.zero_le D]
      omega
    have emb : (U i).card.descFactorial d ≤ (rows d (U i)).card := by
      let e (f : Fin d ↪ ↥(U i)) : ↥(rows d (U i)) :=
        ⟨f.trans (Embedding.subtype _), mem_filter.mpr ⟨mem_univ _, fun j => (f j).property⟩⟩
      have he : Injective e := by
        intro f g hfg
        exact Embedding.ext fun j => Subtype.ext (congrArg (fun z => z.val j) hfg)
      simpa [Fintype.card_embedding_eq] using Fintype.card_le_of_injective e he
    have k := Nat.pow_le_pow_left size d
    rw [mul_pow] at k
    exact k.trans (Nat.mul_le_mul_left _ ((Nat.pow_sub_le_descFactorial _ _).trans emb))
  calc
    _ ≤ 2 * D * (H.card * n ^ d) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ many
    _ ≤ 2 * D * ((4 * D) ^ d * ∑ i ∈ H, (rows d (U i)).card) := by
      apply Nat.mul_le_mul_left
      rw [mul_sum, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum enough
    _ ≤ _ := by
      rw [cost, mul_assoc (2 * D)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ H)))

private abbrev ArrayPair (d n : ℕ) := Tuple d n × Tuple d n

private def complete (d : ℕ) (W : Finset (Fin n × Fin n)) : Finset (ArrayPair d n) :=
  univ.filter fun p => ∀ i j, (p.1 i, p.2 j) ∈ W

private theorem count_complete {W : Finset (Fin n × Fin n)} (hn : 0 < n)
    (hd : 16 * d ≤ n) (hd' : 4 * cost d 4 * d ≤ n) (hw : n ^ 2 < 4 * W.card) :
    n ^ (2 * d) ≤ cost d (cost d 4) * (complete d W).card := by
  let U (y : Fin n) := univ.filter fun x => (x, y) ∈ W
  let B (f : Tuple d n) := univ.filter fun y => ∀ i, (f i, y) ∈ W
  have hu : ∑ y, (U y).card = W.card := by
    rw [← filter_mem_eq_inter (s := univ) (t := W) |>.trans (univ_inter W), card_filter,
      Fintype.sum_prod_type, sum_comm]
    simp [U]
  have h₁ : n * n ^ d ≤ cost d 4 * ∑ f, (B f).card := by
    have eq : ∑ f, (B f).card = ∑ y, (rows d (U y)).card := by
      simp only [B, rows, card_filter, U, mem_filter, mem_univ, true_and]
      rw [sum_comm]
    rw [eq]
    exact count_rows U hn (by simpa using hd) (Fintype.card_fin n).le
      (by rw [hu, ← sq]; exact hw.le)
  have hc : (complete d W).card = ∑ f, (rows d (B f)).card := by
    rw [complete, card_filter, Fintype.sum_prod_type]
    simp only [rows, B, card_filter, mem_filter, mem_univ, true_and]
    apply sum_congr rfl
    intro f _
    apply sum_congr rfl
    intro g _
    exact if_congr forall_comm rfl rfl
  rw [hc, two_mul, pow_add]
  have hm : Fintype.card (Tuple d n) ≤ n ^ d := by
    simpa [Tuple, Fintype.card_embedding_eq] using Nat.descFactorial_le_pow n d
  exact count_rows B hn hd' hm (by rw [mul_comm]; exact h₁)

private def zig (p : ArrayPair d n) (j : Fin (2 * d)) : Fin n ⊕ Fin n :=
  let i : Fin d := ⟨j.val / 2, by omega⟩
  if j.val % 2 = 0 then .inl (p.1 i) else .inr (p.2 i)

private theorem zig_even (p : ArrayPair d n) (i : Fin d) : zig p (evenSlot i) = .inl (p.1 i) := by
  simp [zig, evenSlot]

private theorem zig_odd (p : ArrayPair d n) (i : Fin d) : zig p (oddSlot i) = .inr (p.2 i) := by
  have h : (⟨(oddSlot i).val / 2, by have := (oddSlot i).isLt; omega⟩ : Fin d) = i := by
    apply Fin.ext
    simp only [oddSlot]
    omega
  simp only [zig, h, ite_eq_right (show (oddSlot i).val % 2 ≠ 0 by simp only [oddSlot]; omega)]

private theorem zig_injective (p : ArrayPair d n) : Injective (zig p) := by
  intro i j hij
  obtain ⟨a, rfl | rfl⟩ := slots i <;> obtain ⟨b, rfl | rfl⟩ := slots j <;>
    simp only [zig_even, zig_odd, Sum.inl.injEq, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq,
      reduceCtorEq] at hij <;> simp_all

private theorem zig_labels : Injective (fun p : ArrayPair d n => Sum.elim id id ∘ zig p) := by
  intro p q h
  apply Prod.ext
  · exact Embedding.ext fun i => by simpa [zig_even] using congrFun h (evenSlot i)
  · exact Embedding.ext fun i => by simpa [zig_odd] using congrFun h (oddSlot i)

private def cycle (W : Finset (Fin n × Fin n)) (p : ArrayPair d n) :=
  W.filter fun e => cross e ∈ boundary (zig p)

private theorem image_cycle {W : Finset (Fin n × Fin n)} {p : ArrayPair d n}
    (hp : p ∈ complete d W) : (cycle W p).image cross = boundary (zig p) := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ he => (mem_filter.mp he).2) ?_
  intro e he
  have hw := (mem_filter.mp hp).2
  have hx : e ∈ W.image cross := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp he
    obtain ⟨i, rfl | rfl⟩ := slots j
    · rw [rotate_even, zig_even, zig_odd]
      exact mem_image.mpr ⟨_, hw i i, rfl⟩
    · rw [rotate_odd, zig_odd, zig_even, Sym2.eq_swap]
      exact mem_image.mpr ⟨_, hw _ i, rfl⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hp, he⟩)

private theorem scale_bound {j v : ℕ} (hL : 3 ≤ L) (hs : 0 < s)
    (hscale : n ^ (L - 2) = s ^ (L - 1)) (hj : 0 < j) (hj' : j ≤ L)
    (hv : j < v ∨ (j = L ∧ v = L)) : n ^ (L - v) * s ^ j ≤ s ^ L := by
  have exp : (L - 1) * (L - v) ≤ (L - j) * (L - 2) := by
    by_cases h : L ≤ v
    · simp [Nat.sub_eq_zero_of_le h]
    have h' : j < v := by omega
    have m := Nat.mul_le_mul_left (L - 1) (show L - v ≤ L - j - 1 by omega)
    refine m.trans ?_
    zify [show 1 ≤ L - j by omega, show 1 ≤ L by omega, show 2 ≤ L by omega, hj']
    linarith
  have bound : n ^ (L - v) ≤ s ^ (L - j) := by
    apply (Nat.pow_le_pow_iff_left (show L - 2 ≠ 0 by omega)).mp
    rw [← pow_mul, mul_comm (L - v), pow_mul, hscale, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hs exp
  exact (Nat.mul_le_mul_right _ bound).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hj'])

private theorem codegree (W S : Finset (Fin n × Fin n)) (hS : S.Nonempty)
    (hd : 3 ≤ 2 * d) (hs : 0 < s) (hscale : n ^ (2 * d - 2) = s ^ (2 * d - 1)) :
    ((complete d W).filter fun p => S ⊆ cycle W p).card * s ^ S.card ≤
      (2 * d) ^ (2 * d) * s ^ (2 * d) := by
  classical
  let A := (complete d W).filter fun p => S ⊆ cycle W p
  let T := ends (S.image cross)
  change A.card * s ^ S.card ≤ _
  by_cases h : A.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  have sub (p : ArrayPair d n) (hp : p ∈ A) : S.image cross ⊆ boundary (zig p) := by
    obtain ⟨hp, hsub⟩ := mem_filter.mp hp
    rw [← image_cycle hp]
    exact image_subset_image hsub
  have vt (p : ArrayPair d n) (hp : p ∈ A) : T ⊆ univ.image (zig p) := by
    rw [← ends_boundary]
    exact biUnion_subset_biUnion_of_subset_left _ (sub p hp)
  have count : A.card ≤ (2 * d) ^ T.card * n ^ (2 * d - T.card) := by
    have ht := prescribed A zig (Sum.elim id id) zig_labels T
    rw [Fintype.card_fin] at ht
    refine le_trans ?_ ht
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro p hp
    have pick (x : ↥T) : ∃ k, zig p k = x.val := by
      obtain ⟨k, _, hx⟩ := mem_image.mp (vt p hp x.property)
      exact ⟨k, hx⟩
    choose u hu using pick
    exact mem_biUnion.mpr ⟨u, mem_univ _, mem_filter.mpr ⟨hp, hu⟩⟩
  obtain ⟨p, hp⟩ := h
  have ring : IsRing (2 * d) (boundary (zig p)) := ⟨hd, _, zig_injective _, rfl⟩
  have bound := card_le_card (sub p hp)
  rw [card_image_of_injective _ cross_injective, ring.card] at bound
  have hv : S.card < T.card ∨ (S.card = 2 * d ∧ T.card = 2 * d) := by
    by_cases he : S.image cross = boundary (zig p)
    · right
      have h1 := congrArg card he
      rw [card_image_of_injective _ cross_injective, ring.card] at h1
      exact ⟨h1, by unfold T; rw [he, ring.vertices]⟩
    have he' := ring.expands (hS.image cross) (Finset.ssubset_iff_subset_ne.mpr ⟨sub p hp, he⟩)
    rw [card_image_of_injective _ cross_injective] at he'
    exact .inl he'
  have hle : T.card ≤ 2 * d := (card_le_card (vt p hp)).trans
    (card_image_le.trans (by simp))
  refine (Nat.mul_le_mul_right _ count).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hle)
    (scale_bound hd hs hscale (card_pos.mpr hS) bound hv)

/-- For each even length `2d ≥ 3`, there are `K` and a size threshold such that for all
larger part sizes `n`, and all positive `s` with `s^(2d-1) = n^(2d-2)` and `Qs = n²`, all
bipartite edge sets avoiding rings of length `2d` lie in a family of at most `(n²)^(KQ)`
containers, each with at most `n²/4` edges. -/
public theorem ring_containers (d : ℕ) (hd : 3 ≤ 2 * d) :
    ∃ K n₀ : ℕ, ∀ n s Q : ℕ, n₀ ≤ n → 0 < s → Q * s = n ^ 2 →
      n ^ (2 * d - 2) = s ^ (2 * d - 1) →
      ∃ T : Finset (Finset (Fin n × Fin n)), T.card ≤ (n ^ 2) ^ (K * Q) ∧
        (∀ Y ∈ T, 4 * Y.card ≤ n ^ 2) ∧
        ∀ I : Finset (Fin n × Fin n), (∀ A ⊆ I.image cross, ¬ IsRing (2 * d) A) →
          ∃ Y ∈ T, I ⊆ Y := by
  have hD : 0 < cost d (cost d 4) := by unfold cost; positivity
  obtain ⟨K, cover⟩ := containers (2 * d) ((2 * d) ^ (2 * d)) _ (by positivity) hD
  refine ⟨K, 2 + 16 * d + 4 * cost d 4 * d, ?_⟩
  intro n s Q hn hs hQ hscale
  have hn' : 0 < n := by omega
  apply cover (by simp [sq]) (by nlinarith) hs hQ
    (fun I : Finset (Fin n × Fin n) => ∀ A ⊆ I.image cross, ¬ IsRing (2 * d) A)
  intro W hw
  have ring (p : ArrayPair d n) (hp : p ∈ complete d W) :
      IsRing (2 * d) ((cycle W p).image cross) :=
    ⟨hd, zig p, zig_injective p, (image_cycle hp).symm⟩
  refine ⟨ArrayPair d n, complete d W, cycle W, ?_, fun S hS => codegree W S hS hd hs hscale,
    ?_, ?_⟩
  · intro p hp
    exact ⟨filter_subset _ _, by simpa only [card_image_of_injective _ cross_injective]
      using (ring p hp).card⟩
  · have bound := count_complete hn' (by omega : 16 * d ≤ n) (by omega) hw
    calc
      _ = s * n ^ (2 * d) := by
        have split : s ^ (2 * d) = s * s ^ (2 * d - 1) := by
          conv => lhs; rw [show 2 * d = 2 * d - 1 + 1 by omega, pow_succ']
        rw [split, ← hscale, mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ 2 * d)]
      _ ≤ _ := by rw [mul_comm (cost _ _) s, mul_assoc]; exact Nat.mul_le_mul_left s bound
  · intro I _ hi p hp hsub
    exact hi _ (image_subset_image hsub) (ring p hp)

end

end MathlibExt.Combinatorics.TriangleTreeLocalRamsey
