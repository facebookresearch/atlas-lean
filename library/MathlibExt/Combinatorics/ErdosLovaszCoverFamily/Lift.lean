/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Base
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination

/-!
# Local blocks for the weighted plane

Use graphs of affine functions over a ring of size equal to the point weight.
Ordinary labels vary the intercept at a fixed slope. Special labels use the remaining
slopes with the square of the slope as intercept, so no three of their lines concur.
-/

namespace MathlibExt.Combinatorics.ErdosLovaszCoverFamily

open Finset

/-- Encode line graphs in the natural numbers. Divisibility solves the intersection
problem, and `Finset.card_biUnion_le_card_mul` sums the incidence bound over a set. -/
private theorem blocks_of_lines {P Q : ℕ} (v : Point) {R : Type} [CommRing R] [Fintype R]
    [DecidableEq R] (hR : Fintype.card R = weight P Q v)
    (a b : (k : Mark) → Fin (labels P Q k v) → R)
    (hcross : ∀ k l, crossing k l v → ∀ i j, a k i - a l j ∣ b l j - b k i)
    (hcost : ∀ k x y, #{i | a k i * x + b k i = y} ≤ if v = Sum.inl k.2 then 2 else 1) :
    ∃ B : (k : Mark) → Fin (labels P Q k v) → Finset ℕ,
      (∀ k i, (B k i).card = weight P Q v) ∧
      (∀ k l, crossing k l v → ∀ i j, (B k i ∩ B l j).Nonempty) ∧
      ∀ k (S : Finset ℕ), #{i | ¬Disjoint S (B k i)} ≤
        if v = Sum.inl k.2 then 2 * S.card else S.card := by
  let e := (Fintype.equivFin (R × R)).toEmbedding.trans Fin.valEmbedding
  let f := fun k i x ↦ e (x, a k i * x + b k i)
  let B := fun k i ↦ univ.image (f k i)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro k i
    have hinj : Function.Injective (f k i) := fun _ _ h ↦ congrArg Prod.fst (e.injective h)
    exact (card_image_of_injective univ hinj).trans (card_univ.trans hR)
  · intro k l h i j
    obtain ⟨x, hx⟩ := hcross k l h i j
    rw [sub_mul, sub_eq_sub_iff_add_eq_add, add_comm (b l j)] at hx
    have he : f l j x = f k i x := by simp only [f, hx]
    exact ⟨f k i x, mem_inter.mpr ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩,
      mem_image.mpr ⟨x, mem_univ _, he⟩⟩⟩
  · intro k S
    let hit := fun n ↦ univ.filter fun i ↦ n ∈ B k i
    have hsub : (univ.filter fun i ↦ ¬Disjoint S (B k i)) ⊆ S.biUnion hit := by
      intro i hi
      obtain ⟨n, hn, hni⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
      exact mem_biUnion.mpr ⟨n, hn, mem_filter.mpr ⟨mem_univ _, hni⟩⟩
    refine (card_le_card hsub).trans ?_
    suffices #(S.biUnion hit) ≤ S.card * (if v = Sum.inl k.2 then 2 else 1) by
      simpa only [mul_ite, mul_one, Nat.mul_comm S.card 2] using this
    apply card_biUnion_le_card_mul
    intro n _
    rcases (hit n).eq_empty_or_nonempty with h | ⟨i, hi⟩
    · simp [h]
    obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_filter.mp hi).2
    refine (card_le_card ?_).trans (hcost k x (a k i * x + b k i))
    intro j hj
    obtain ⟨z, _, hz⟩ := mem_image.mp (mem_filter.mp hj).2
    obtain ⟨rfl, he⟩ := Prod.ext_iff.mp (e.injective hz)
    exact mem_filter.mpr ⟨mem_univ _, he⟩

/-- Eleven slopes with pairwise unit differences, using `ZMod.isUnit_iff_coprime`
for the odd factor and a field for the optional factor of sixteen. -/
private theorem direction_slopes {Q M : ℕ} (hQ : 0 < Q) (hc : M.Coprime 210)
    (hm : Q = M ∨ Q = 16 * M) :
    ∃ (R : Type) (_ : CommRing R) (_ : Fintype R), Fintype.card R = Q ∧
      ∃ s : ZMod 11 → R, ∀ i j, i ≠ j → IsUnit (s i - s j) := by
  have : NeZero M := ⟨by omega⟩
  let t := fun i : ZMod 11 ↦ (i.val : ZMod M)
  have hlt (i j : ZMod 11) (h : j.val < i.val) : IsUnit (t i - t j) := by
    have hd : ∀ d : Fin 11, d.val ≠ 0 → d.val ∣ 210 ^ 3 := by decide
    have hi := i.val_lt
    have hdvd : i.val - j.val ∣ 210 ^ 3 := hd ⟨_, by omega⟩ (by simp; omega)
    rw [show t i - t j = ↑(i.val - j.val) from (Nat.cast_sub h.le).symm]
    exact (ZMod.isUnit_iff_coprime _ _).mpr ((hc.symm.pow_left 3).of_dvd_left hdvd)
  have ht (i j : ZMod 11) (h : i ≠ j) : IsUnit (t i - t j) := by
    rcases lt_or_gt_of_ne ((ZMod.val_injective 11).ne h) with hij | hij
    · exact IsUnit.sub_iff.mpr (hlt j i hij)
    · exact hlt i j hij
  rcases hm with h | h <;> rw [h]
  · exact ⟨ZMod M, inferInstance, inferInstance, ZMod.card M, t, ht⟩
  let K := GaloisField 2 4
  let _ := Fintype.ofFinite K
  have hK : Fintype.card K = 16 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 4 (by decide)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α := ZMod 11) (β := K)
    (by rw [ZMod.card, hK]; decide)
  refine ⟨K × ZMod M, inferInstance, inferInstance, ?_, fun i ↦ (u i, t i), ?_⟩
  · rw [Fintype.card_prod, hK, ZMod.card]
  · exact fun i j h ↦ Prod.isUnit_iff.mpr
      ⟨isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (u.injective.ne h)), ht i j h⟩

/-- At most two slopes in an injective list give the same value of `a * x + a ^ 2`. -/
private theorem quadratic_cost {R : Type} [Field R] [DecidableEq R] {n : ℕ} (a : Fin n → R)
    (ha : Function.Injective a) (x y : R) : #{i | a i * x + a i ^ 2 = y} ≤ 2 := by
  by_contra! h
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := two_lt_card_iff.mp h
  have hi' := (mem_filter.mp hi).2
  have hs (l : Fin n) (hl : i ≠ l) (he : a l * x + a l ^ 2 = y) : x + a i + a l = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (ha.ne hl))
    linear_combination hi' - he
  exact hjk (ha (add_left_cancel ((hs j hij (mem_filter.mp hj).2).trans
    (hs k hik (mem_filter.mp hk).2).symm)))

/-- Local blocks exist for prime `P ≥ 10000` and positive `Q` equal to `M` or `16 * M`,
where `M` is coprime to `210`. -/
public theorem exists_blocks {P Q M : ℕ} (hp : P.Prime) (hP : 10000 ≤ P) (hQ : 0 < Q)
    (hc : M.Coprime 210) (hm : Q = M ∨ Q = 16 * M) : Nonempty (Blocks P Q) := by
  classical
  suffices ∀ v : Point, ∃ B : (k : Mark) → Fin (labels P Q k v) → Finset ℕ,
      (∀ k i, (B k i).card = weight P Q v) ∧
      (∀ k l, crossing k l v → ∀ i j, (B k i ∩ B l j).Nonempty) ∧
      ∀ k (S : Finset ℕ), #{i | ¬Disjoint S (B k i)} ≤
        if v = Sum.inl k.2 then 2 * S.card else S.card by
    obtain ⟨B, hB⟩ := Classical.axiomOfChoice this
    exact ⟨⟨fun k v ↦ B v k, fun k v ↦ (hB v).1 k, fun k l v ↦ (hB v).2.1 k l,
      fun k v ↦ (hB v).2.2 k⟩⟩
  rintro (u | d)
  · have : Fact P.Prime := ⟨hp⟩
    let e : Dir ⊕ Fin (P - 12) ≃ ZMod P := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_option, ZMod.card, ZMod.card]
      omega)
    let c := (Fintype.equivFinOfCardEq (ZMod.card P)).symm
    let a := fun (k : Mark) (i : Fin (labels P Q k (.inl u))) ↦
      if h : u = k.2 then e (.inr (i.cast (by simp [labels, h]))) else e (.inl k.1.1)
    let b := fun (k : Mark) (i : Fin (labels P Q k (.inl u))) ↦
      if h : u = k.2 then a k i ^ 2 else c (i.cast (by simp [labels, h, weight]))
    refine blocks_of_lines (.inl u) (ZMod.card P) a b ?_ ?_
    · intro k l h i j
      by_cases he : a k i = a l j
      · by_cases hk : u = k.2 <;> by_cases hl : u = l.2
        · simp [b, dite_eq_left hk, dite_eq_left hl, he]
        · simp [a, dite_eq_left hk, dite_eq_right hl] at he
        · simp [a, dite_eq_right hk, dite_eq_left hl] at he
        · simp [a, hk, hl] at he
          simp [crossing, hk, hl, he] at h
      · exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).dvd
    · intro k x y
      by_cases hk : u = k.2
      · simp only [b, dite_eq_left hk, Sum.inl.injEq, ite_eq_left hk]
        apply quadratic_cost
        intro i j hij
        simpa [a, dite_eq_left hk, Fin.ext_iff] using hij
      · simp only [b, a, dite_eq_right hk, Sum.inl.injEq, ite_eq_right hk]
        apply card_le_one.mpr
        intro i hi j hj
        exact Fin.cast_injective _ (c.injective (add_left_cancel
          ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)))
  · obtain ⟨R, _, _, hR, s, hs⟩ := direction_slopes hQ hc hm
    let c := (Fintype.equivFinOfCardEq hR).symm
    let b := fun (k : Mark) (i : Fin (labels P Q k (.inr d))) ↦
      c (i.cast (by simp [labels, weight]))
    refine blocks_of_lines (.inr d) hR (fun k _ ↦ s k.1.2) b ?_ ?_
    · intro k l h i j
      exact (hs _ _ (by simpa [crossing] using h)).dvd
    · intro k x y
      rw [ite_eq_right (by simp)]
      apply card_le_one.mpr
      intro i hi j hj
      exact Fin.cast_injective _ (c.injective (add_left_cancel
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)))

end MathlibExt.Combinatorics.ErdosLovaszCoverFamily
