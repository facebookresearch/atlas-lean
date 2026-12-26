/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Combinatorics.Additive.CoprimeDenominatorProgressions
public import MathlibExt.Combinatorics.Additive.HalfIntegerProgressions
public import MathlibExt.Combinatorics.Additive.IrrationalStartProgressions
public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions
public import MathlibExt.Combinatorics.Additive.RationalStepProgressions
public import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTD
public import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPNatOfTwoMulSubOneLe
public import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapHalf
public import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapLargeDiff
public import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDIrrationalAvoidingNaturals
public import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDOverlapDenNeTwo
public import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDOverlapHalfOddDen
public import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDOverlapCoprimeDen
public import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapOfOneLtGcd
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Completion of the union of two arithmetic progressions is not an MSTD set

Proves the remaining two statements from Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union
of Two Arithmetic Progressions with Different Common Differences Is Not an MSTD Set*, INTEGERS 26
(2026), Article A58: Lemma 14 (`not_isMSTDSet_intervalAP_nat_of_le_sub_one`) and Theorem 2
(`not_isMSTDSet_union_two_ap_overlap`), retiring
`WantedExt.Combinatorics.Additive.UnionTwoAPNotMSTDWanted`.
-/

namespace MetaMathlibExt

open Pointwise

@[expose] public section

/-! ### General affine and symmetry helpers -/

private theorem isMSTDSet_image_affine_iff (A : Finset ℝ) (c t : ℝ) (hc : c ≠ 0) :
    IsMSTDSet (A.image fun z => c * z + t) ↔ IsMSTDSet A := by
  classical
  have hinj (s : ℝ) : Function.Injective (fun z : ℝ => c * z + s) := by
    intro a b h
    have hmul : c * a = c * b := by linarith
    exact mul_left_cancel₀ hc hmul
  have hadd : (A.image fun z => c * z + t) + (A.image fun z => c * z + t) =
      (A + A).image fun z => c * z + 2 * t := by
    ext w
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨c * a + t, ⟨a, ha, rfl⟩, c * b + t, ⟨b, hb, rfl⟩, by ring⟩
  have hsub : (A.image fun z => c * z + t) - (A.image fun z => c * z + t) =
      (A - A).image fun z => c * z + 0 := by
    ext w
    simp only [Finset.mem_sub, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨c * a + t, ⟨a, ha, rfl⟩, c * b + t, ⟨b, hb, rfl⟩, by ring⟩
  unfold IsMSTDSet
  rw [hadd, hsub, Finset.card_image_of_injective _ (hinj (2 * t)),
    Finset.card_image_of_injective _ (hinj 0)]

private theorem image_affine_realAPSet (x d c t : ℝ) (m : ℕ) :
    (realAPSet x m d).image (fun z => c * z + t) = realAPSet (c * x + t) m (c * d) := by
  classical
  ext w
  simp only [Finset.mem_image, mem_realAPSet_iff]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by ring⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨x + i * d, ⟨i, hi, rfl⟩, by ring⟩

private theorem realAPSet_zero_one (m : ℕ) : realAPSet 0 m 1 = realIntervalSet (m + 1) := by
  classical
  ext w
  simp only [mem_realAPSet_iff, mem_realIntervalSet]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, by simp⟩

private theorem not_isMSTDSet_of_symmetric (A : Finset ℝ) (c : ℝ)
    (hsym : ∀ a ∈ A, c - a ∈ A) : ¬ IsMSTDSet A := by
  classical
  have himg : (A - A).image (fun z => z + c) = A + A := by
    ext w
    simp only [Finset.mem_image, Finset.mem_sub, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, c - b, hsym b hb, by ring⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a - (c - b), ⟨a, ha, c - b, hsym b hb, rfl⟩, by ring⟩
  unfold IsMSTDSet
  rw [← himg, Finset.card_image_of_injective _ (add_left_injective c)]
  exact lt_irrefl _

private theorem not_isMSTDSet_of_sdiff_le (n : ℕ) (J : Finset ℝ)
    (h : ((J + J) \ ((realIntervalSet n ∪ J) + realIntervalSet n)).card ≤
      (((realIntervalSet n ∪ J) - (realIntervalSet n ∪ J)) \
        ((realIntervalSet n ∪ J) - realIntervalSet n)).card) :
    ¬ IsMSTDSet (realIntervalSet n ∪ J) := by
  classical
  let I := realIntervalSet n
  let A := I ∪ J
  have hsum_eq : A + A = (A + I) ∪ (J + J) := by
    ext z
    simp only [A, Finset.mem_add, Finset.mem_union]
    constructor
    · rintro ⟨a, ha | ha, b, hb | hb, rfl⟩
      · exact Or.inl ⟨a, Or.inl ha, b, hb, rfl⟩
      · exact Or.inl ⟨b, Or.inr hb, a, ha, add_comm b a⟩
      · exact Or.inl ⟨a, Or.inr ha, b, hb, rfl⟩
      · exact Or.inr ⟨a, ha, b, hb, rfl⟩
    · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
      · exact ⟨a, ha, b, Or.inl hb, rfl⟩
      · exact ⟨a, Or.inr ha, b, Or.inr hb, rfl⟩
  have hsum_card : (A + A).card = (A + I).card + ((J + J) \ (A + I)).card := by
    rw [hsum_eq, ← Finset.union_sdiff_self_eq_union,
      Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hsub_sub : A - I ⊆ A - A :=
    Finset.sub_subset_sub Finset.Subset.rfl Finset.subset_union_left
  have hdiff_card : (A - A).card = (A - I).card + ((A - A) \ (A - I)).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hsub_sub]
  have hAI : (A + I).card = (A - I).card := card_add_realIntervalSet_eq_card_sub A n
  change ¬ (A - A).card < (A + A).card
  dsimp only [A, I] at hsum_card hdiff_card hAI ⊢
  omega

private theorem not_isMSTDSet_of_card_le_four (A : Finset ℝ) (hA : A.card ≤ 4) :
    ¬ IsMSTDSet A := by
  classical
  have hlen : (A.sort (· ≤ ·)).length = A.card := A.length_sort (· ≤ ·)
  have hnd : (A.sort (· ≤ ·)).Nodup := A.sort_nodup (· ≤ ·)
  have hsorted : (A.sort (· ≤ ·)).Pairwise (· ≤ ·) := A.pairwise_sort (· ≤ ·)
  have htoFinset : (A.sort (· ≤ ·)).toFinset = A := A.sort_toFinset (· ≤ ·)
  generalize hL : A.sort (· ≤ ·) = L at hlen hnd hsorted htoFinset
  match L with
  | [] =>
    have hAe : A = ∅ := by rw [← htoFinset]; simp
    subst hAe; unfold IsMSTDSet; simp
  | [a] =>
    have hAe : A = {a} := by rw [← htoFinset]; simp
    subst hAe
    exact not_isMSTDSet_of_symmetric {a} (2 * a) (fun x hx => by
      rw [Finset.mem_singleton] at hx ⊢; linarith)
  | [a, b] =>
    have hAe : A = {a, b} := by rw [← htoFinset]; simp
    subst hAe
    exact not_isMSTDSet_of_symmetric {a, b} (a + b) (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> [exact Or.inr (by ring); exact Or.inl (by ring)])
  | [a, b, c] =>
    have hAe : A = {a, b, c} := by rw [← htoFinset]; simp
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hab : a < b := lt_of_le_of_ne hsorted.1.1 hnd.1.1
    have hbc : b < c := lt_of_le_of_ne hsorted.2.1 hnd.2.1
    subst hAe
    by_cases hsym : b - a = c - b
    · exact not_isMSTDSet_of_symmetric {a, b, c} (a + c) (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inr (Or.inr (by ring))
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by ring))
    · let S : Finset ℝ := {b - a, c - b, c - a}
      have hSsub : S ⊆ ({a, b, c} : Finset ℝ) - {a, b, c} := by
        intro z hz
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_sub.mpr ⟨b, by simp, a, by simp, rfl⟩
        · exact Finset.mem_sub.mpr ⟨c, by simp, b, by simp, rfl⟩
        · exact Finset.mem_sub.mpr ⟨c, by simp, a, by simp, rfl⟩
      have hSpos : ∀ z ∈ S, 0 < z := by
        intro z hz
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> linarith
      have hScard : S.card = 3 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hsym, by linarith⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
          Finset.card_singleton]
      have hdiff : 2 * S.card + 1 ≤ (({a, b, c} : Finset ℝ) - {a, b, c}).card := by
        let N := S.image fun z => -z
        have hSN : Disjoint S N := Finset.disjoint_left.mpr fun z hz hn => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hn
          linarith [hSpos w hw, hSpos (-w) hz]
        have h0S : (0 : ℝ) ∉ S := fun h0 => (hSpos 0 h0).false
        have h0N : (0 : ℝ) ∉ N := fun h0 => by
          obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h0
          linarith [hSpos w hw]
        have hsub : insert (0 : ℝ) (S ∪ N) ⊆ ({a, b, c} : Finset ℝ) - {a, b, c} := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_sub.mpr ⟨a, by simp, a, by simp, sub_self a⟩
          · rcases Finset.mem_union.mp hz with hz | hz
            · exact hSsub hz
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp (hSsub hw)
              exact Finset.mem_sub.mpr ⟨v, hv, u, hu, by ring⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [h0S, h0N]), Finset.card_union_of_disjoint hSN,
          Finset.card_image_of_injective _ neg_injective] at hc
        omega
      have hsum : (({a, b, c} : Finset ℝ) + {a, b, c}).card ≤ 6 := by
        have hsub : ({a, b, c} : Finset ℝ) + {a, b, c} ⊆
            {a + a, a + b, a + c, b + b, b + c, c + c} := by
          intro z hz
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            simp [add_comm]
        exact (Finset.card_le_card hsub).trans (by
          refine (Finset.card_insert_le _ _).trans ?_
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          simp)
      unfold IsMSTDSet; omega
  | [a, b, c, d] =>
    have hAe : A = {a, b, c, d} := by rw [← htoFinset]; simp
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hab : a < b := lt_of_le_of_ne hsorted.1.1 hnd.1.1
    have hbc : b < c := lt_of_le_of_ne hsorted.2.1.1 hnd.2.1.1
    have hcd : c < d := lt_of_le_of_ne hsorted.2.2.1 hnd.2.2.1
    subst hAe
    by_cases hsym : b - a = d - c
    · exact not_isMSTDSet_of_symmetric {a, b, c, d} (a + d) (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (by ring)))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by ring))
    · have hcard_pos (S : Finset ℝ) (hSsub : S ⊆ ({a, b, c, d} : Finset ℝ) - {a, b, c, d})
          (hSpos : ∀ z ∈ S, 0 < z) :
          2 * S.card + 1 ≤ (({a, b, c, d} : Finset ℝ) - {a, b, c, d}).card := by
        let N := S.image fun z => -z
        have hSN : Disjoint S N := Finset.disjoint_left.mpr fun z hz hn => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hn
          linarith [hSpos w hw, hSpos (-w) hz]
        have h0S : (0 : ℝ) ∉ S := fun h0 => (hSpos 0 h0).false
        have h0N : (0 : ℝ) ∉ N := fun h0 => by
          obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h0
          linarith [hSpos w hw]
        have hsub : insert (0 : ℝ) (S ∪ N) ⊆ ({a, b, c, d} : Finset ℝ) - {a, b, c, d} := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_sub.mpr ⟨a, by simp, a, by simp, sub_self a⟩
          · rcases Finset.mem_union.mp hz with hz | hz
            · exact hSsub hz
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp (hSsub hw)
              exact Finset.mem_sub.mpr ⟨v, hv, u, hu, by ring⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [h0S, h0N]), Finset.card_union_of_disjoint hSN,
          Finset.card_image_of_injective _ neg_injective] at hc
        omega
      let S : Finset ℝ := {b - a, c - b, d - c, c - a, d - b, d - a}
      have hSsub : S ⊆ ({a, b, c, d} : Finset ℝ) - {a, b, c, d} := by
        intro z hz
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_sub.mpr ⟨b, by simp, a, by simp, rfl⟩
        · exact Finset.mem_sub.mpr ⟨c, by simp, b, by simp, rfl⟩
        · exact Finset.mem_sub.mpr ⟨d, by simp, c, by simp, rfl⟩
        · exact Finset.mem_sub.mpr ⟨c, by simp, a, by simp, rfl⟩
        · exact Finset.mem_sub.mpr ⟨d, by simp, b, by simp, rfl⟩
        · exact Finset.mem_sub.mpr ⟨d, by simp, a, by simp, rfl⟩
      have hSpos : ∀ z ∈ S, 0 < z := by
        intro z hz
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
      have hdiff := hcard_pos S hSsub hSpos
      have hsum_base : (({a, b, c, d} : Finset ℝ) + {a, b, c, d}) ⊆
          {a + a, a + b, a + c, a + d, b + b, b + c, b + d, c + c, c + d, d + d} := by
        intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          simp [add_comm]
      have hcard_ten (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ : ℝ) :
          ({s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀} : Finset ℝ).card ≤ 10 := by
        have h1 := Finset.card_insert_le s₁ {s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀}
        have h2 := Finset.card_insert_le s₂ {s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀}
        have h3 := Finset.card_insert_le s₃ {s₄, s₅, s₆, s₇, s₈, s₉, s₁₀}
        have h4 := Finset.card_insert_le s₄ {s₅, s₆, s₇, s₈, s₉, s₁₀}
        have h5 := Finset.card_insert_le s₅ {s₆, s₇, s₈, s₉, s₁₀}
        have h6 := Finset.card_insert_le s₆ {s₇, s₈, s₉, s₁₀}
        have h7 := Finset.card_insert_le s₇ {s₈, s₉, s₁₀}
        have h8 := Finset.card_insert_le s₈ {s₉, s₁₀}
        have h9 := Finset.card_insert_le s₉ {s₁₀}
        have h10 : ({s₁₀} : Finset ℝ).card = 1 := Finset.card_singleton s₁₀
        omega
      by_cases h5 : 5 ≤ S.card
      · have hsum10 : (({a, b, c, d} : Finset ℝ) + {a, b, c, d}).card ≤ 10 :=
          (Finset.card_le_card hsum_base).trans (hcard_ten ..)
        unfold IsMSTDSet; omega
      · -- S.card ≤ 4 forces at least one of b-a = d-b or d-c = c-a.
        have hS4 : 4 ≤ S.card := by
          let T : Finset ℝ := {b - a, d - c, c - a, d - b, d - a}
          have hTS : T ⊆ S := by
            intro z hz
            simp only [T, S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
          by_cases h1 : b - a = d - b
          · have hT4 : ({d - c, c - a, d - b, d - a} : Finset ℝ).card = 4 := by
              rw [Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨by linarith, by linarith, by linarith⟩),
                Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨by linarith, by linarith⟩),
                Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
                Finset.card_singleton]
            have hsub4 : ({d - c, c - a, d - b, d - a} : Finset ℝ) ⊆ S := by
              intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with rfl | rfl | rfl | rfl <;> simp
            exact hT4 ▸ Finset.card_le_card hsub4
          · by_cases h2 : d - c = c - a
            · have hT4 : ({b - a, c - a, d - b, d - a} : Finset ℝ).card = 4 := by
                rw [Finset.card_insert_of_notMem (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨by linarith, by linarith, by linarith⟩),
                  Finset.card_insert_of_notMem (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨by linarith, by linarith⟩),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
                  Finset.card_singleton]
              have hsub4 : ({b - a, c - a, d - b, d - a} : Finset ℝ) ⊆ S := by
                intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl | rfl | rfl <;> simp
              exact hT4 ▸ Finset.card_le_card hsub4
            · have hT5 : T.card = 5 := by
                dsimp only [T]
                rw [Finset.card_insert_of_notMem (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨hsym, by linarith, h1, by linarith⟩),
                  Finset.card_insert_of_notMem (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨h2, by linarith, by linarith⟩),
                  Finset.card_insert_of_notMem (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨fun heq => hsym (by linarith), by linarith⟩),
                  Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
                  Finset.card_singleton]
              exact absurd (hT5 ▸ Finset.card_le_card hTS) h5
        have hcol : a + d = b + b ∨ a + d = c + c := by
          by_contra hnc
          push Not at hnc
          have h1 : b - a ≠ d - b := fun h => hnc.1 (by linarith)
          have h2 : d - c ≠ c - a := fun h => hnc.2 (by linarith)
          let T : Finset ℝ := {b - a, d - c, c - a, d - b, d - a}
          have hTS : T ⊆ S := by
            intro z hz; simp only [T, S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
          have hT5 : T.card = 5 := by
            dsimp only [T]
            rw [Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨hsym, by linarith, h1, by linarith⟩),
              Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨h2, by linarith, by linarith⟩),
              Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h => hsym (by linarith), by linarith⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
              Finset.card_singleton]
          exact h5 (hT5 ▸ Finset.card_le_card hTS)
        have hsum9 : (({a, b, c, d} : Finset ℝ) + {a, b, c, d}).card ≤ 9 := by
          have hcard_nine (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : ℝ) :
              ({s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉} : Finset ℝ).card ≤ 9 := by
            have h1 := Finset.card_insert_le s₁ {s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉}
            have h2 := Finset.card_insert_le s₂ {s₃, s₄, s₅, s₆, s₇, s₈, s₉}
            have h3 := Finset.card_insert_le s₃ {s₄, s₅, s₆, s₇, s₈, s₉}
            have h4 := Finset.card_insert_le s₄ {s₅, s₆, s₇, s₈, s₉}
            have h5 := Finset.card_insert_le s₅ {s₆, s₇, s₈, s₉}
            have h6 := Finset.card_insert_le s₆ {s₇, s₈, s₉}
            have h7 := Finset.card_insert_le s₇ {s₈, s₉}
            have h8 := Finset.card_insert_le s₈ {s₉}
            have h9 : ({s₉} : Finset ℝ).card = 1 := Finset.card_singleton s₉
            omega
          rcases hcol with hcol | hcol
          · refine (Finset.card_le_card (hsum_base.trans ?_)).trans
              (hcard_nine (a + a) (a + b) (a + c) (b + b) (b + c) (b + d) (c + c) (c + d) (d + d))
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hcol]
          · refine (Finset.card_le_card (hsum_base.trans ?_)).trans
              (hcard_nine (a + a) (a + b) (a + c) (b + b) (b + c) (b + d) (c + c) (c + d) (d + d))
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hcol]
        unfold IsMSTDSet; omega
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen; omega

/-! ### Universal theorem when the second progression starts inside the interval -/

/-- Whenever an arithmetic progression starts at an element of `I_n = {0, ..., n - 1}` and has
positive step `d`, the union `I_n ∪ J(x₀, m, d)` is not an MSTD set. -/
private theorem not_isMSTDSet_intervalAP_of_start_mem_interval (n m x₀ : ℕ) (d : ℝ)
    (hx₀ : x₀ < n) (hd : 0 < d) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (x₀ : ℝ) m d) := by
  classical
  let I := realIntervalSet n
  let J := realAPSet (x₀ : ℝ) m d
  let A := I ∪ J
  have h0I : (0 : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨0, by omega, by simp⟩
  have hx₀I : (x₀ : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨x₀, hx₀, rfl⟩
  refine not_isMSTDSet_of_sdiff_le n J ?_
  let f : ℝ → ℝ := fun z => (x₀ : ℝ) + m * d - z
  have hf_inj : Function.Injective f := fun a b h => by dsimp [f] at h; linarith
  have hmap : ((J + J) \ (A + I)).image f ⊆ (A - A) \ (A - I) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hzJJ, hzAI⟩ := Finset.mem_sdiff.mp hz
    rw [realAPSet_add_self] at hzJJ
    obtain ⟨k, hk, rfl⟩ := mem_realAPSet_iff.mp hzJJ
    have hkm : m < k := by
      by_contra hle
      push Not at hle
      apply hzAI
      refine Finset.mem_add.mpr ⟨(x₀ : ℝ) + k * d,
        Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨k, hle, rfl⟩),
        (x₀ : ℝ), hx₀I, by ring⟩
    let j := k - m
    have hj1 : 1 ≤ j := by omega
    have hjm : j ≤ m := by omega
    have hfz : f (2 * (x₀ : ℝ) + k * d) = 0 - ((x₀ : ℝ) + j * d) := by
      dsimp only [f, j]
      rw [Nat.cast_sub hkm.le]
      ring
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [hfz]
      exact Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
        (x₀ : ℝ) + j * d, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨j, hjm, rfl⟩), rfl⟩
    · intro hmem
      rw [hfz] at hmem
      obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp hmem
      obtain ⟨b, hb, rfl⟩ := mem_realIntervalSet.mp hv
      rcases Finset.mem_union.mp hu with huI | huJ
      · obtain ⟨a, ha, rfl⟩ := mem_realIntervalSet.mp huI
        have hpos : (0 : ℝ) < (x₀ : ℝ) + j * d := by positivity
        have hab : a < b := by
          have : (a : ℝ) < b := by linarith
          exact_mod_cast this
        have hbaI : ((b - a : ℕ) : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨b - a, by omega, rfl⟩
        apply hzAI
        refine Finset.mem_add.mpr ⟨(x₀ : ℝ) + m * d,
          Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨m, le_rfl, rfl⟩),
          ((b - a : ℕ) : ℝ), hbaI, ?_⟩
        rw [Nat.cast_sub hab.le]
        have hk' : (k : ℝ) = (m : ℝ) + (j : ℝ) := by
          dsimp [j]; rw [Nat.cast_sub hkm.le]; ring
        rw [hk']; linarith
      · obtain ⟨i, hi, rfl⟩ := mem_realAPSet_iff.mp huJ
        have hpos : (0 : ℝ) < (x₀ : ℝ) + (i : ℝ) * d + (j : ℝ) * d := by positivity
        have hxb : x₀ < b := by
          have : (x₀ : ℝ) < b := by linarith
          exact_mod_cast this
        have hbxI : ((b - x₀ : ℕ) : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨b - x₀, by omega, rfl⟩
        have hmiJ : (x₀ : ℝ) + ((m - i : ℕ) : ℝ) * d ∈ J :=
          mem_realAPSet_iff.mpr ⟨m - i, by omega, rfl⟩
        apply hzAI
        refine Finset.mem_add.mpr ⟨(x₀ : ℝ) + ((m - i : ℕ) : ℝ) * d,
          Finset.mem_union_right _ hmiJ, ((b - x₀ : ℕ) : ℝ), hbxI, ?_⟩
        rw [Nat.cast_sub hxb.le, Nat.cast_sub hi]
        have hk' : (k : ℝ) = (m : ℝ) + (j : ℝ) := by
          dsimp [j]; rw [Nat.cast_sub hkm.le]; ring
        rw [hk']; linarith
  simpa only [Finset.card_image_of_injective _ hf_inj] using Finset.card_le_card hmap

/-- **Interval plus integer progression starting inside the interval is not MSTD.** Let
$I_n = \{0, 1, \dots, n - 1\}$ and $J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$, as finite
sets of reals. For natural numbers $n \ge 3$, $m \ge 2$, $d \ge 2$ and $x \le n - 1$, the set
$I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 14
(`integers-2026-A58-lem-14`). -/
public theorem not_isMSTDSet_intervalAP_nat_of_le_sub_one (n m d x : ℕ) (hn : 3 ≤ n)
    (hm : 2 ≤ m) (hd : 2 ≤ d)
    (hx : x ≤ n - 1) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (x : ℝ) m (d : ℝ)) := by
  have _ := hm
  exact not_isMSTDSet_intervalAP_of_start_mem_interval n m x (d : ℝ) (by omega)
    (by exact_mod_cast (by omega : 0 < d))

/-! ### Small-length cases: singleton and pair adjoined to an interval -/

private theorem not_isMSTDSet_interval_union_singleton (n : ℕ) (x : ℝ) (hn : 2 ≤ n)
    (hx₀ : 0 < x) (hx₁ : x < (n : ℝ) - 1) :
    ¬ IsMSTDSet (realIntervalSet n ∪ {x}) := by
  classical
  let I := realIntervalSet n
  let A := I ∪ {x}
  by_cases hxZ : ∃ k : ℤ, x = k
  · obtain ⟨k, rfl⟩ := hxZ
    have hk0 : 0 ≤ k := by exact_mod_cast hx₀.le
    have hkn : k.toNat < n := by
      have : (k : ℝ) < n := by linarith
      have : k < n := by exact_mod_cast this
      omega
    have hxI : (k : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨k.toNat, hkn, by
      exact_mod_cast Int.toNat_of_nonneg hk0⟩
    rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hxI)]
    exact not_isMSTDSet_of_symmetric I ((n : ℝ) - 1) fun a ha => by
      obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp ha
      exact mem_realIntervalSet.mpr ⟨n - 1 - i, by omega, by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp⟩
  · push Not at hxZ
    refine not_isMSTDSet_of_sdiff_le n {x} ?_
    have hJJ : ({x} : Finset ℝ) + {x} = {2 * x} := by
      ext z; simp [two_mul]
    rw [hJJ]
    by_cases h2x : ∃ k : ℤ, 2 * x = k
    · obtain ⟨k, hk⟩ := h2x
      have hk0 : 0 ≤ k := by
        have : (0 : ℝ) ≤ k := by linarith
        exact_mod_cast this
      have hk2 : k ≤ 2 * (n - 1 : ℕ) := by
        have : (k : ℝ) < 2 * ((n : ℝ) - 1) := by linarith
        have : (k : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
        exact_mod_cast this
      have h2xAI : 2 * x ∈ A + I := by
        have hI2 : (k : ℝ) ∈ I + I := by
          let a := min k.toNat (n - 1)
          let b := k.toNat - a
          refine Finset.mem_add.mpr ⟨(a : ℝ), mem_realIntervalSet.mpr ⟨a, by omega, rfl⟩,
            (b : ℝ), mem_realIntervalSet.mpr ⟨b, by omega, rfl⟩, ?_⟩
          have hab : a + b = k.toNat := by omega
          have : ((a + b : ℕ) : ℝ) = k := by
            rw [hab]; exact_mod_cast Int.toNat_of_nonneg hk0
          push_cast at this; linarith
        rw [hk]
        exact Finset.add_subset_add Finset.subset_union_left Finset.Subset.rfl hI2
      have hsd : ({2 * x} : Finset ℝ) \ (A + I) = ∅ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and, not_not]; rintro rfl; exact h2xAI
      rw [hsd]; simp
    · push Not at h2x
      have h0I : (0 : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨0, by omega, by simp⟩
      have hmem : -x ∈ (A - A) \ (A - I) := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
          x, Finset.mem_union_right _ (Finset.mem_singleton_self x), by ring⟩, ?_⟩
        intro h
        obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h
        obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp hv
        rcases Finset.mem_union.mp hu with huI | huJ
        · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
          exact hxZ ((j : ℤ) - i) (by push_cast; linarith)
        · rw [Finset.mem_singleton] at huJ; subst huJ
          exact h2x (j : ℤ) (by push_cast; linarith)
      have h1 : 1 ≤ ((A - A) \ (A - I)).card := Finset.one_le_card.mpr ⟨-x, hmem⟩
      have h2 : (({2 * x} : Finset ℝ) \ (A + I)).card ≤ 1 :=
        (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
      dsimp only [A, I] at h1 h2
      omega

private theorem mem_interval_add_interval_of_int {n : ℕ} (hn : 1 ≤ n) {z : ℝ} {k : ℤ}
    (hk : z = k) (h0 : 0 ≤ k) (hhi : k ≤ 2 * (n - 1 : ℕ)) :
    z ∈ realIntervalSet n + realIntervalSet n := by
  let a := min k.toNat (n - 1)
  let b := k.toNat - a
  refine Finset.mem_add.mpr ⟨(a : ℝ), mem_realIntervalSet.mpr ⟨a, by omega, rfl⟩,
    (b : ℝ), mem_realIntervalSet.mpr ⟨b, by omega, rfl⟩, ?_⟩
  have hab : a + b = k.toNat := by omega
  have hcast : ((a + b : ℕ) : ℝ) = k := by
    rw [hab]; exact_mod_cast Int.toNat_of_nonneg h0
  push_cast at hcast; linarith

private theorem not_isMSTDSet_interval_union_pair (n : ℕ) (x y : ℝ) (hn : 3 ≤ n)
    (hxy : x < y) : ¬ IsMSTDSet (realIntervalSet n ∪ {x, y}) := by
  classical
  let I := realIntervalSet n
  let J : Finset ℝ := {x, y}
  let A := I ∪ J
  have h0I : (0 : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨0, by omega, by simp⟩
  have h1I : (1 : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨1, by omega, by simp⟩
  have hn1I : ((n - 1 : ℕ) : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨n - 1, by omega, rfl⟩
  have hI_sym : ∀ a ∈ I, ((n : ℝ) - 1) - a ∈ I := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp ha
    exact mem_realIntervalSet.mpr ⟨n - 1 - i, by omega, by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp⟩
  have hJJ : J + J = {2 * x, x + y, 2 * y} := by
    ext z
    simp only [J, Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl (add_comm _ _))
      · exact Or.inr (Or.inr (by ring))
    · rintro (rfl | rfl | rfl)
      · exact ⟨x, Or.inl rfl, x, Or.inl rfl, by ring⟩
      · exact ⟨x, Or.inl rfl, y, Or.inr rfl, rfl⟩
      · exact ⟨y, Or.inr rfl, y, Or.inr rfl, by ring⟩
  -- Case 1: separated on either side
  have hIeq : realIntervalSet n = realAPSet 0 (n - 1) 1 := by
    rw [realAPSet_zero_one, Nat.sub_add_cancel (by omega)]
  by_cases hsepL : y < 0
  · have hJeq : ({x, y} : Finset ℝ) = realAPSet x 1 (y - x) := by
      ext z; simp only [mem_realAPSet_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨1, by omega, by simp⟩
      · rintro ⟨i, hi, rfl⟩
        interval_cases i <;> [exact Or.inl (by simp); exact Or.inr (by simp)]
    rw [hIeq, hJeq, Finset.union_comm]
    exact not_isMSTDSet_union_two_ap x 0 (y - x) 1 1 (n - 1) (by linarith) zero_lt_one
      (by simp; linarith)
  by_cases hsepR : (n : ℝ) - 1 < x
  · have hJeq : ({x, y} : Finset ℝ) = realAPSet x 1 (y - x) := by
      ext z; simp only [mem_realAPSet_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨1, by omega, by simp⟩
      · rintro ⟨i, hi, rfl⟩
        interval_cases i <;> [exact Or.inl (by simp); exact Or.inr (by simp)]
    rw [hIeq, hJeq]
    refine not_isMSTDSet_union_two_ap 0 x 1 (y - x) (n - 1) 1 zero_lt_one (by linarith) ?_
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  push Not at hsepL hsepR
  -- Case 2: x < 0 and (n-1) < y
  by_cases hstraddle : x < 0 ∧ (n : ℝ) - 1 < y
  · obtain ⟨hx0, hy1⟩ := hstraddle
    by_cases hsym : x + y = (n : ℝ) - 1
    · exact not_isMSTDSet_of_symmetric A ((n : ℝ) - 1) fun a ha => by
        rcases Finset.mem_union.mp ha with haI | haJ
        · exact Finset.mem_union_left _ (hI_sym a haI)
        · simp only [J, Finset.mem_insert, Finset.mem_singleton] at haJ
          rcases haJ with rfl | rfl
          · exact Finset.mem_union_right _ (by
              simp only [J, Finset.mem_insert, Finset.mem_singleton]; right; linarith)
          · exact Finset.mem_union_right _ (by
              simp only [J, Finset.mem_insert, Finset.mem_singleton]; left; linarith)
    · have hAI_bounds : ∀ z ∈ A - I, x - ((n : ℝ) - 1) ≤ z ∧ z ≤ y := by
        intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hz
        obtain ⟨j, hj, rfl⟩ := mem_realIntervalSet.mp hv
        have hj1 : (j : ℝ) ≤ (n : ℝ) - 1 := by
          have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
          linarith
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        rcases Finset.mem_union.mp hu with huI | huJ
        · obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp huI
          have hi1 : (i : ℝ) ≤ (n : ℝ) - 1 := by
            have : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
            linarith
          exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], by linarith⟩
        · simp only [J, Finset.mem_insert, Finset.mem_singleton] at huJ
          rcases huJ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      refine not_isMSTDSet_of_sdiff_le n J ?_
      have hJJ3 : ((J + J) \ (A + I)).card ≤ 3 := by
        rw [hJJ]
        refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
        refine (Finset.card_insert_le _ _).trans ?_
        exact Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1
      rcases lt_or_gt_of_ne hsym with hlt | hgt
      · let E : Finset ℝ := {y - x, x - y, ((n - 1 : ℕ) : ℝ) - x}
        have hEsub : E ⊆ (A - A) \ (A - I) := by
          intro z hz
          simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
          have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr
                ⟨y, Finset.mem_union_right _ (by simp [J]),
                 x, Finset.mem_union_right _ (by simp [J]), rfl⟩,
              fun h => by linarith [(hAI_bounds _ h).2]⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr
                ⟨x, Finset.mem_union_right _ (by simp [J]),
                 y, Finset.mem_union_right _ (by simp [J]), rfl⟩,
              fun h => by linarith [(hAI_bounds _ h).1]⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨_, Finset.mem_union_left _ hn1I,
              x, Finset.mem_union_right _ (by simp [J]), rfl⟩,
              fun h => by linarith [(hAI_bounds _ h).2, hn1']⟩
        have hE3 : E.card = 3 := by
          have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          dsimp only [E]
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨by linarith, by linarith [hn1']⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith [hn1']),
            Finset.card_singleton]
        exact hJJ3.trans (hE3 ▸ Finset.card_le_card hEsub)
      · let E : Finset ℝ := {y - x, x - y, -y}
        have hEsub : E ⊆ (A - A) \ (A - I) := by
          intro z hz
          simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr
                ⟨y, Finset.mem_union_right _ (by simp [J]),
                 x, Finset.mem_union_right _ (by simp [J]), rfl⟩,
              fun h => by linarith [(hAI_bounds _ h).2]⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr
                ⟨x, Finset.mem_union_right _ (by simp [J]),
                 y, Finset.mem_union_right _ (by simp [J]), rfl⟩,
              fun h => by linarith [(hAI_bounds _ h).1]⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
              y, Finset.mem_union_right _ (by simp [J]), by ring⟩,
              fun h => by linarith [(hAI_bounds _ h).1]⟩
        have hE3 : E.card = 3 := by
          dsimp only [E]
          rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨by linarith, by linarith⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
            Finset.card_singleton]
        exact hJJ3.trans (hE3 ▸ Finset.card_le_card hEsub)
  -- Reduce to 0 ≤ x ≤ n - 1 by reflecting if x < 0 (since then y ≤ n - 1)
  have hmain : ∀ (x' y' : ℝ), x' < y' → 0 ≤ x' → x' ≤ (n : ℝ) - 1 →
      ¬ IsMSTDSet (realIntervalSet n ∪ {x', y'}) := by
    intro x' y' hxy' hx0' hx1'
    -- If x' is an integer, x' ∈ I, done by universal start-in-interval lemma!
    by_cases hxZ : ∃ k : ℤ, x' = k
    · obtain ⟨k, rfl⟩ := hxZ
      have hk0 : 0 ≤ k := by exact_mod_cast hx0'
      have hkn : k.toNat < n := by
        have : (k : ℝ) < n := by linarith
        have : k < n := by exact_mod_cast this
        omega
      have hJeq : ({(k : ℝ), y'} : Finset ℝ) = realAPSet (k.toNat : ℝ) 1 (y' - k) := by
        have hkc : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
        ext z; simp only [mem_realAPSet_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, by omega, by simp [hkc]⟩
          · exact ⟨1, by omega, by simp [hkc]⟩
        · rintro ⟨i, hi, rfl⟩
          interval_cases i <;> [exact Or.inl (by simp [hkc]); exact Or.inr (by simp [hkc])]
      rw [hJeq]
      exact not_isMSTDSet_intervalAP_of_start_mem_interval n 1 k.toNat (y' - k) hkn (by linarith)
    push Not at hxZ
    have hx0_pos : 0 < x' := lt_of_le_of_ne hx0' (fun h => hxZ 0 (by simpa using h.symm))
    have hx1_lt : x' < (n : ℝ) - 1 := lt_of_le_of_ne hx1' (fun h => hxZ ((n : ℤ) - 1) (by
      push_cast; exact h))
    -- If y' ∈ I, then A = I ∪ {x'}, done by singleton lemma!
    by_cases hyI : y' ∈ I
    · have hAeq : I ∪ {x', y'} = I ∪ {x'} := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | rfl | rfl)
          · exact Or.inl h
          · exact Or.inr rfl
          · exact Or.inl hyI
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inl rfl)
      rw [hAeq]
      exact not_isMSTDSet_interval_union_singleton n x' (by omega) hx0_pos hx1_lt
    -- Now x' ∈ (0, n-1) \ ℤ and y' ∉ I.
    let J' : Finset ℝ := {x', y'}
    let A' := I ∪ J'
    have hJJ' : J' + J' = {2 * x', x' + y', 2 * y'} := by
      ext z; simp only [J', Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
        · exact Or.inl (by ring)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl (add_comm _ _))
        · exact Or.inr (Or.inr (by ring))
      · rintro (rfl | rfl | rfl)
        · exact ⟨x', Or.inl rfl, x', Or.inl rfl, by ring⟩
        · exact ⟨x', Or.inl rfl, y', Or.inr rfl, rfl⟩
        · exact ⟨y', Or.inr rfl, y', Or.inr rfl, by ring⟩
    have hAI_lo : ∀ z ∈ A' - I, -((n : ℝ) - 1) ≤ z := by
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hz
      obtain ⟨j, hj, rfl⟩ := mem_realIntervalSet.mp hv
      have hj1 : (j : ℝ) ≤ (n : ℝ) - 1 := by
        have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
        linarith
      have hu0 : 0 ≤ u := by
        rcases Finset.mem_union.mp hu with huI | huJ
        · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI; exact Nat.cast_nonneg i
        · simp only [J', Finset.mem_insert, Finset.mem_singleton] at huJ
          rcases huJ with rfl | rfl <;> linarith
      linarith
    have hI_sub_x : ∀ (h2x : ∀ k : ℤ, 2 * x' ≠ k) (hxyZ : ∀ k : ℤ, x' + y' ≠ k),
        Disjoint (A' - I) (I.image fun a => a - x') := by
      intro h2x hxyZ
      refine Finset.disjoint_left.mpr fun z hzA hzIx => ?_
      obtain ⟨u, hu, v, hv, heq1⟩ := Finset.mem_sub.mp hzA
      obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp hv
      obtain ⟨a, ha, heq2⟩ := Finset.mem_image.mp hzIx
      obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp ha
      rcases Finset.mem_union.mp hu with huI | huJ
      · obtain ⟨k, _, rfl⟩ := mem_realIntervalSet.mp huI
        exact hxZ ((i : ℤ) + j - k) (by push_cast; linarith)
      · simp only [J', Finset.mem_insert, Finset.mem_singleton] at huJ
        rcases huJ with rfl | rfl
        · exact h2x ((i : ℤ) + j) (by push_cast; linarith)
        · exact hxyZ ((i : ℤ) + j) (by push_cast; linarith)
    -- If 2x' ∉ ℤ and x'+y' ∉ ℤ, then I - {x'} has n ≥ 3 elements disjoint from A' - I!
    by_cases hboth : (∀ k : ℤ, 2 * x' ≠ k) ∧ (∀ k : ℤ, x' + y' ≠ k)
    · refine not_isMSTDSet_of_sdiff_le n J' ?_
      have hJJ3 : ((J' + J') \ (A' + I)).card ≤ 3 := by
        rw [hJJ']
        refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
        refine (Finset.card_insert_le _ _).trans ?_
        exact Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1
      let E := I.image fun a => a - x'
      have hEsub : E ⊆ (A' - A') \ (A' - I) := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨?_, Finset.disjoint_right.mp (hI_sub_x hboth.1 hboth.2) hz⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_sub.mpr ⟨a, Finset.mem_union_left _ ha,
          x', Finset.mem_union_right _ (by simp [J']), rfl⟩
      have hEcard : E.card = n := by
        rw [Finset.card_image_of_injective _ (sub_left_injective), card_realIntervalSet]
      have := Finset.card_le_card hEsub
      dsimp only [A', I] at hJJ3 this
      omega
    -- Now split on y' < n - 1 vs n - 1 < y' (y' ≠ n - 1 since y' ∉ I)
    have hy_ne_n1 : y' ≠ (n : ℝ) - 1 := fun h =>
      hyI (mem_realIntervalSet.mpr ⟨n - 1, by omega, by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; exact h.symm⟩)
    rcases lt_or_gt_of_ne hy_ne_n1 with hy_lt | hy_gt
    · -- Subcase A: 0 < x' < y' < n - 1
      have hyZ : ∀ k : ℤ, y' ≠ k := by
        intro k hk
        have hk0 : 0 ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) ≤ k)
        have hkn : k.toNat < n := by
          have : (k : ℝ) < n := by linarith
          have : k < n := by exact_mod_cast this
          omega
        exact hyI (mem_realIntervalSet.mpr ⟨k.toNat, hkn, by
          rw [hk]; exact_mod_cast Int.toNat_of_nonneg hk0⟩)
      by_cases hxyZ : ∃ k : ℤ, x' + y' = k
      · obtain ⟨k, hk⟩ := hxyZ
        have hxy_in : x' + y' ∈ A' + I := Finset.add_subset_add Finset.subset_union_left
          Finset.Subset.rfl (mem_interval_add_interval_of_int (by omega) hk
            (by exact_mod_cast (by linarith : (0 : ℝ) ≤ k))
            (by
              have : (k : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
              exact_mod_cast this))
        by_cases h2x : ∃ m : ℤ, 2 * x' = m
        · obtain ⟨m, hm⟩ := h2x
          have h2x_in : 2 * x' ∈ A' + I := Finset.add_subset_add Finset.subset_union_left
            Finset.Subset.rfl (mem_interval_add_interval_of_int (by omega) hm
              (by exact_mod_cast (by linarith : (0 : ℝ) ≤ m))
              (by
                have : (m : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
                exact_mod_cast this))
          have h2y_in : 2 * y' ∈ A' + I := Finset.add_subset_add Finset.subset_union_left
            Finset.Subset.rfl (mem_interval_add_interval_of_int (by omega)
              (show 2 * y' = ((2 * k - m : ℤ) : ℝ) by push_cast; linarith)
              (by exact_mod_cast (by push_cast; linarith : (0 : ℝ) ≤ ((2 * k - m : ℤ) : ℝ)))
              (by
                have : (((2 * k - m : ℤ) : ℝ)) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast; linarith
                exact_mod_cast this))
          refine not_isMSTDSet_of_sdiff_le n J' ?_
          have hsd : (J' + J') \ (A' + I) = ∅ := by
            rw [hJJ']
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and, not_not]
            rintro (rfl | rfl | rfl) <;> assumption
          rw [hsd]; simp
        · push Not at h2x
          have h2y : ∀ m : ℤ, 2 * y' ≠ m := fun m hm =>
            h2x (2 * k - m) (by push_cast; linarith)
          by_cases hsym : x' + y' = (n : ℝ) - 1
          · exact not_isMSTDSet_of_symmetric A' ((n : ℝ) - 1) fun a ha => by
              rcases Finset.mem_union.mp ha with haI | haJ
              · exact Finset.mem_union_left _ (hI_sym a haI)
              · simp only [J', Finset.mem_insert, Finset.mem_singleton] at haJ
                rcases haJ with rfl | rfl
                · exact Finset.mem_union_right _ (by
                    simp only [J', Finset.mem_insert, Finset.mem_singleton]; right; linarith)
                · exact Finset.mem_union_right _ (by
                    simp only [J', Finset.mem_insert, Finset.mem_singleton]; left; linarith)
          · refine not_isMSTDSet_of_sdiff_le n J' ?_
            have hJJ2 : ((J' + J') \ (A' + I)).card ≤ 2 := by
              rw [hJJ']
              have hsub2 : ({2 * x', x' + y', 2 * y'} : Finset ℝ) \ (A' + I) ⊆
                  {2 * x', 2 * y'} := by
                intro z hz
                obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
                rcases hz1 with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact absurd hxy_in hz2
                · exact Or.inr rfl
              exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
            rcases lt_or_gt_of_ne hsym with hlt | hgt
            · let E : Finset ℝ := {((n - 1 : ℕ) : ℝ) - x', ((n - 1 : ℕ) : ℝ) - y'}
              have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              have hEsub : E ⊆ (A' - A') \ (A' - I) := by
                intro z hz
                simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨_, Finset.mem_union_left _ hn1I,
                    x', Finset.mem_union_right _ (by simp [J']), rfl⟩, fun h => ?_⟩
                  obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h
                  obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp hv
                  rcases Finset.mem_union.mp hu with huI | huJ
                  · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
                    exact hxZ ((n : ℤ) - 1 + j - i) (by push_cast; linarith [hn1'])
                  · simp only [J', Finset.mem_insert, Finset.mem_singleton] at huJ
                    rcases huJ with rfl | rfl
                    · exact h2x ((n : ℤ) - 1 + j) (by push_cast; linarith [hn1'])
                    · linarith [hn1', Nat.cast_nonneg (α := ℝ) j]
                · refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨_, Finset.mem_union_left _ hn1I,
                    y', Finset.mem_union_right _ (by simp [J']), rfl⟩, fun h => ?_⟩
                  obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h
                  obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp hv
                  rcases Finset.mem_union.mp hu with huI | huJ
                  · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
                    exact hyZ ((n : ℤ) - 1 + j - i) (by push_cast; linarith [hn1'])
                  · simp only [J', Finset.mem_insert, Finset.mem_singleton] at huJ
                    rcases huJ with rfl | rfl
                    · linarith [hn1', Nat.cast_nonneg (α := ℝ) j]
                    · exact h2y ((n : ℤ) - 1 + j) (by push_cast; linarith [hn1'])
              have hE2 : E.card = 2 := by
                dsimp only [E]
                rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
                  Finset.card_singleton]
              exact hJJ2.trans (hE2 ▸ Finset.card_le_card hEsub)
            · let E : Finset ℝ := {-x', -y'}
              have hEsub : E ⊆ (A' - A') \ (A' - I) := by
                intro z hz
                simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
                    x', Finset.mem_union_right _ (by simp [J']), by ring⟩, fun h => ?_⟩
                  obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h
                  obtain ⟨j, hj, rfl⟩ := mem_realIntervalSet.mp hv
                  have hj1 : (j : ℝ) ≤ (n : ℝ) - 1 := by
                    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
                    linarith
                  rcases Finset.mem_union.mp hu with huI | huJ
                  · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
                    exact hxZ ((j : ℤ) - i) (by push_cast; linarith)
                  · simp only [J', Finset.mem_insert, Finset.mem_singleton] at huJ
                    rcases huJ with rfl | rfl
                    · exact h2x (j : ℤ) (by push_cast; linarith)
                    · linarith
                · refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
                    y', Finset.mem_union_right _ (by simp [J']), by ring⟩, fun h => ?_⟩
                  obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h
                  obtain ⟨j, hj, rfl⟩ := mem_realIntervalSet.mp hv
                  have hj1 : (j : ℝ) ≤ (n : ℝ) - 1 := by
                    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
                    linarith
                  rcases Finset.mem_union.mp hu with huI | huJ
                  · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
                    exact hyZ ((j : ℤ) - i) (by push_cast; linarith)
                  · simp only [J', Finset.mem_insert, Finset.mem_singleton] at huJ
                    rcases huJ with rfl | rfl
                    · linarith
                    · exact h2y (j : ℤ) (by push_cast; linarith)
              have hE2 : E.card = 2 := by
                dsimp only [E]
                rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
                  Finset.card_singleton]
              exact hJJ2.trans (hE2 ▸ Finset.card_le_card hEsub)
      · -- x' + y' ∉ ℤ, so by ¬ hboth, 2 * x' ∈ ℤ; thus 2 * y' ∉ ℤ (else x' + y' ∈ ℤ),
        -- so I - {y'} has n ≥ 3 elements disjoint from A' - I!
        push Not at hxyZ
        have h2x : ∃ m : ℤ, 2 * x' = m := by
          by_contra h; push Not at h; exact hboth ⟨h, hxyZ⟩
        obtain ⟨m, hm⟩ := h2x
        have h2y : ∀ l : ℤ, 2 * y' ≠ l := by
          intro l hl
          have hm_odd : ¬ (2 : ℤ) ∣ m := fun ⟨q, hq⟩ =>
            hxZ q (by have hqR : (m : ℝ) = 2 * q := by exact_mod_cast hq
                      linarith)
          have hl_odd : ¬ (2 : ℤ) ∣ l := fun ⟨q, hq⟩ =>
            hyZ q (by have hqR : (l : ℝ) = 2 * q := by exact_mod_cast hq
                      linarith)
          have heven : (2 : ℤ) ∣ (m + l) := by omega
          obtain ⟨q, hq⟩ := heven
          exact hxyZ q (by have hqR : (m : ℝ) + l = 2 * q := by exact_mod_cast hq
                           linarith)
        refine not_isMSTDSet_of_sdiff_le n J' ?_
        have hJJ3 : ((J' + J') \ (A' + I)).card ≤ 3 := by
          rw [hJJ']
          refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
          refine (Finset.card_insert_le _ _).trans ?_
          exact Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1
        let E := I.image fun a => a - y'
        have hEsub : E ⊆ (A' - A') \ (A' - I) := by
          intro z hz
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp ha
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨(i : ℝ), Finset.mem_union_left _ ha,
            y', Finset.mem_union_right _ (by simp [J']), rfl⟩, fun h => ?_⟩
          obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h
          obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp hv
          rcases Finset.mem_union.mp hu with huI | huJ
          · obtain ⟨k, _, rfl⟩ := mem_realIntervalSet.mp huI
            exact hyZ ((i : ℤ) + j - k) (by push_cast; linarith)
          · simp only [J', Finset.mem_insert, Finset.mem_singleton] at huJ
            rcases huJ with rfl | rfl
            · exact hxyZ ((i : ℤ) + j) (by push_cast; linarith)
            · exact h2y ((i : ℤ) + j) (by push_cast; linarith)
        have hEcard : E.card = n := by
          rw [Finset.card_image_of_injective _ sub_left_injective, card_realIntervalSet]
        have := Finset.card_le_card hEsub
        dsimp only [A', I] at hJJ3 this
        omega
    · -- Subcase B: 0 < x' < n - 1 < y'
      have hny_mem : -y' ∈ (A' - A') \ (A' - I) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
          y', Finset.mem_union_right _ (by simp [J']), by ring⟩,
          fun h => by linarith [hAI_lo _ h]⟩
      by_cases h2x : ∃ m : ℤ, 2 * x' = m
      · obtain ⟨m, hm⟩ := h2x
        have h2x_in : 2 * x' ∈ A' + I := Finset.add_subset_add Finset.subset_union_left
          Finset.Subset.rfl (mem_interval_add_interval_of_int (by omega) hm
            (by exact_mod_cast (by linarith : (0 : ℝ) ≤ m))
            (by
              have : (m : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
              exact_mod_cast this))
        by_cases hyn : (n : ℝ) < y'
        · refine not_isMSTDSet_of_sdiff_le n J' ?_
          have hJJ2 : ((J' + J') \ (A' + I)).card ≤ 2 := by
            rw [hJJ']
            have hsub2 : ({2 * x', x' + y', 2 * y'} : Finset ℝ) \ (A' + I) ⊆
                {x' + y', 2 * y'} := by
              intro z hz
              obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
              rcases hz1 with rfl | rfl | rfl
              · exact absurd h2x_in hz2
              · exact Or.inl rfl
              · exact Or.inr rfl
            exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
          let E : Finset ℝ := {-y', 1 - y'}
          have hEsub : E ⊆ (A' - A') \ (A' - I) := by
            intro z hz
            simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hny_mem
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨1, Finset.mem_union_left _ h1I,
                y', Finset.mem_union_right _ (by simp [J']), rfl⟩,
                fun h => by linarith [hAI_lo _ h]⟩
          have hE2 : E.card = 2 := by
            dsimp only [E]
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
              Finset.card_singleton]
          exact hJJ2.trans (hE2 ▸ Finset.card_le_card hEsub)
        · push Not at hyn
          by_cases hyeqn : y' = n
          · have hAeq : I ∪ {x', y'} = realIntervalSet (n + 1) ∪ {x'} := by
              ext z; simp only [I, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                mem_realIntervalSet]
              constructor
              · rintro (⟨i, hi, rfl⟩ | rfl | rfl)
                · exact Or.inl ⟨i, by omega, rfl⟩
                · exact Or.inr rfl
                · exact Or.inl ⟨n, by omega, hyeqn.symm⟩
              · rintro (⟨i, hi, rfl⟩ | rfl)
                · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
                  · exact Or.inl ⟨i, hlt, rfl⟩
                  · exact Or.inr (Or.inr hyeqn.symm)
                · exact Or.inr (Or.inl rfl)
            rw [hAeq]
            exact not_isMSTDSet_interval_union_singleton (n + 1) x' (by omega) hx0_pos (by
              rw [Nat.cast_add, Nat.cast_one]; linarith)
          · have hy_lt_n : y' < n := lt_of_le_of_ne hyn hyeqn
            have hyZ : ∀ k : ℤ, y' ≠ k := by
              intro k hk
              have h1 : ((n : ℤ) - 1 : ℤ) < k := by
                exact_mod_cast (by push_cast; linarith : ((n : ℤ) - 1 : ℝ) < k)
              have h2 : k < n := by exact_mod_cast (by linarith : (k : ℝ) < n)
              omega
            by_cases hxyZ : ∃ k : ℤ, x' + y' = k
            · obtain ⟨k, hk⟩ := hxyZ
              have hxy_in : x' + y' ∈ A' + I := Finset.add_subset_add Finset.subset_union_left
                Finset.Subset.rfl (mem_interval_add_interval_of_int (by omega) hk
                  (by exact_mod_cast (by linarith : (0 : ℝ) ≤ k))
                  (by
                    have : (k : ℝ) < 2 * n - 1 := by linarith
                    have : k < 2 * (n : ℤ) - 1 := by
                      exact_mod_cast
                        (by push_cast; linarith : (k : ℝ) < ((2 * (n : ℤ) - 1 : ℤ) : ℝ))
                    omega))
              refine not_isMSTDSet_of_sdiff_le n J' ?_
              have hJJ1 : ((J' + J') \ (A' + I)).card ≤ 1 := by
                rw [hJJ']
                have hsub1 : ({2 * x', x' + y', 2 * y'} : Finset ℝ) \ (A' + I) ⊆ {2 * y'} := by
                  intro z hz
                  obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
                  rcases hz1 with rfl | rfl | rfl
                  · exact absurd h2x_in hz2
                  · exact absurd hxy_in hz2
                  · rfl
                exact (Finset.card_le_card hsub1).trans (by simp)
              exact hJJ1.trans (Finset.one_le_card.mpr ⟨-y', hny_mem⟩)
            · push Not at hxyZ
              have h2y : ∀ l : ℤ, 2 * y' ≠ l := by
                intro l hl
                have hm_odd : ¬ (2 : ℤ) ∣ m := fun ⟨q, hq⟩ =>
                  hxZ q (by have hqR : (m : ℝ) = 2 * q := by exact_mod_cast hq
                            linarith)
                have hl_odd : ¬ (2 : ℤ) ∣ l := fun ⟨q, hq⟩ =>
                  hyZ q (by have hqR : (l : ℝ) = 2 * q := by exact_mod_cast hq
                            linarith)
                have heven : (2 : ℤ) ∣ (m + l) := by omega
                obtain ⟨q, hq⟩ := heven
                exact hxyZ q (by have hqR : (m : ℝ) + l = 2 * q := by exact_mod_cast hq
                                 linarith)
              refine not_isMSTDSet_of_sdiff_le n J' ?_
              have hJJ3 : ((J' + J') \ (A' + I)).card ≤ 3 := by
                rw [hJJ']
                refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
                refine (Finset.card_insert_le _ _).trans ?_
                exact Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1
              let E := I.image fun a => a - y'
              have hEsub : E ⊆ (A' - A') \ (A' - I) := by
                intro z hz
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
                obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp ha
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr
                    ⟨(i : ℝ), Finset.mem_union_left _ ha,
                  y', Finset.mem_union_right _ (by simp [J']), rfl⟩, fun h => ?_⟩
                obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h
                obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp hv
                rcases Finset.mem_union.mp hu with huI | huJ
                · obtain ⟨k, _, rfl⟩ := mem_realIntervalSet.mp huI
                  exact hyZ ((i : ℤ) + j - k) (by push_cast; linarith)
                · simp only [J', Finset.mem_insert, Finset.mem_singleton] at huJ
                  rcases huJ with rfl | rfl
                  · exact hxyZ ((i : ℤ) + j) (by push_cast; linarith)
                  · exact h2y ((i : ℤ) + j) (by push_cast; linarith)
              have hEcard : E.card = n := by
                rw [Finset.card_image_of_injective _ sub_left_injective, card_realIntervalSet]
              have := Finset.card_le_card hEsub
              dsimp only [A', I] at hJJ3 this
              omega
      · -- 2 * x' ∉ ℤ, so by ¬ hboth, x' + y' ∈ ℤ!
        push Not at h2x
        have hxyZ : ∃ k : ℤ, x' + y' = k := by
          by_contra h; push Not at h; exact hboth ⟨h2x, h⟩
        obtain ⟨k, hk⟩ := hxyZ
        have hnx_mem : -x' ∈ (A' - A') \ (A' - I) := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
            x', Finset.mem_union_right _ (by simp [J']), by ring⟩, fun h => ?_⟩
          obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h
          obtain ⟨j, hj, rfl⟩ := mem_realIntervalSet.mp hv
          have hj1 : (j : ℝ) ≤ (n : ℝ) - 1 := by
            have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
            linarith
          rcases Finset.mem_union.mp hu with huI | huJ
          · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
            exact hxZ ((j : ℤ) - i) (by push_cast; linarith)
          · simp only [J', Finset.mem_insert, Finset.mem_singleton] at huJ
            rcases huJ with rfl | rfl
            · exact h2x (j : ℤ) (by push_cast; linarith)
            · linarith
        by_cases hyn : (n : ℝ) < y'
        · refine not_isMSTDSet_of_sdiff_le n J' ?_
          have hJJ3 : ((J' + J') \ (A' + I)).card ≤ 3 := by
            rw [hJJ']
            refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
            refine (Finset.card_insert_le _ _).trans ?_
            exact Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1
          let E : Finset ℝ := {-y', 1 - y', -x'}
          have hEsub : E ⊆ (A' - A') \ (A' - I) := by
            intro z hz
            simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hny_mem
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨1, Finset.mem_union_left _ h1I,
                y', Finset.mem_union_right _ (by simp [J']), rfl⟩,
                fun h => by linarith [hAI_lo _ h]⟩
            · exact hnx_mem
          have hE3 : E.card = 3 := by
            dsimp only [E]
            rw [Finset.card_insert_of_notMem (by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨by linarith, by linarith⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
              Finset.card_singleton]
          exact hJJ3.trans (hE3 ▸ Finset.card_le_card hEsub)
        · push Not at hyn
          have hxy_in : x' + y' ∈ A' + I := Finset.add_subset_add Finset.subset_union_left
            Finset.Subset.rfl (mem_interval_add_interval_of_int (by omega) hk
              (by exact_mod_cast (by linarith : (0 : ℝ) ≤ k))
              (by
                have : (k : ℝ) < 2 * n - 1 := by linarith
                have : k < 2 * (n : ℤ) - 1 := by
                  exact_mod_cast (by push_cast; linarith : (k : ℝ) < ((2 * (n : ℤ) - 1 : ℤ) : ℝ))
                omega))
          refine not_isMSTDSet_of_sdiff_le n J' ?_
          have hJJ2 : ((J' + J') \ (A' + I)).card ≤ 2 := by
            rw [hJJ']
            have hsub2 : ({2 * x', x' + y', 2 * y'} : Finset ℝ) \ (A' + I) ⊆
                {2 * x', 2 * y'} := by
              intro z hz
              obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
              rcases hz1 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hxy_in hz2
              · exact Or.inr rfl
            exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
          let E : Finset ℝ := {-y', -x'}
          have hEsub : E ⊆ (A' - A') \ (A' - I) := by
            intro z hz
            simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hny_mem
            · exact hnx_mem
          have hE2 : E.card = 2 := by
            dsimp only [E]
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; linarith),
              Finset.card_singleton]
          exact hJJ2.trans (hE2 ▸ Finset.card_le_card hEsub)
  by_cases hx0 : 0 ≤ x
  · exact hmain x y hxy hx0 hsepR
  · push Not at hx0
    have hy1 : y ≤ (n : ℝ) - 1 := by
      by_contra h; push Not at h; exact hstraddle ⟨hx0, h⟩
    have himg := isMSTDSet_image_affine_iff (I ∪ {x, y}) (-1) ((n : ℝ) - 1) (by norm_num)
    apply (not_congr himg).mp
    have heq : (I ∪ {x, y}).image (fun z => (-1 : ℝ) * z + ((n : ℝ) - 1)) =
        I ∪ {((n : ℝ) - 1) - y, ((n : ℝ) - 1) - x} := by
      ext w
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, haI | rfl | rfl, rfl⟩
        · exact Or.inl (by convert hI_sym a haI using 1; ring)
        · exact Or.inr (Or.inr (by ring))
        · exact Or.inr (Or.inl (by ring))
      · rintro (hwI | rfl | rfl)
        · exact ⟨((n : ℝ) - 1) - w, Or.inl (hI_sym w hwI), by ring⟩
        · exact ⟨y, Or.inr (Or.inr rfl), by ring⟩
        · exact ⟨x, Or.inr (Or.inl rfl), by ring⟩
    rw [heq]
    exact hmain (((n : ℝ) - 1) - y) (((n : ℝ) - 1) - x) (by linarith) (by linarith) (by linarith)

/-! ### Overlapping unit-step progressions (`d = 1`, `x ∉ ℤ`) -/

private theorem not_isMSTDSet_unit_steps_overlap (n m : ℕ) (x : ℝ) (hn : 2 ≤ n)
    (hx₀ : 0 < x) (hx₁ : x < (n : ℝ) - 1) (hxZ : ∀ k : ℤ, x ≠ k) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m 1) := by
  classical
  let I := realIntervalSet n
  let J := realAPSet x m 1
  let A := I ∪ J
  by_cases h2x : ∃ k : ℤ, 2 * x = k
  · obtain ⟨k, hk⟩ := h2x
    have hko : ¬ (2 : ℤ) ∣ k := fun ⟨q, hq⟩ =>
      hxZ q (by have hqR : (k : ℝ) = 2 * q := by exact_mod_cast hq
                linarith)
    have hk_pos : 0 < k := by
      have : (0 : ℝ) < k := by linarith
      exact_mod_cast this
    let s : ℕ := ((k - 1) / 2).toNat
    have hxs : x = (s : ℝ) + 1 / 2 := by
      have h1 : k = 2 * ((k - 1) / 2) + 1 := by omega
      have h2 : 0 ≤ (k - 1) / 2 := by omega
      have h3 : (s : ℤ) = (k - 1) / 2 := Int.toNat_of_nonneg h2
      have h4 : (k : ℝ) = 2 * (s : ℝ) + 1 := by exact_mod_cast (show k = 2 * (s : ℤ) + 1 by omega)
      linarith
    have hs_lt : s + 1 < n := by
      have : (s : ℝ) + 1 / 2 < (n : ℝ) - 1 := by linarith
      have : (s : ℝ) + 1 < n := by linarith
      exact_mod_cast this
    -- Map A into ℤ via z ↦ 2 * z: I becomes evens 2*[0, n-1], J becomes odds 2*[s, s+m]+1.
    let E_sum := (Finset.range (max (2 * n - 1) (2 * s + 2 * m + 2))).image fun i : ℕ => (i : ℝ)
    let O_sum := (Finset.Icc s (s + n - 1 + m)).image fun i : ℕ => (i : ℝ) + 1 / 2
    have hAadd : A + A ⊆ E_sum ∪ O_sum := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      rcases Finset.mem_union.mp ha with haI | haJ <;>
        rcases Finset.mem_union.mp hb with hbI | hbJ
      · obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp haI
        obtain ⟨j, hj, rfl⟩ := mem_realIntervalSet.mp hbI
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i + j, Finset.mem_range.mpr (by omega), by push_cast; ring⟩)
      · obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp haI
        obtain ⟨j, hj, rfl⟩ := mem_realAPSet_iff.mp hbJ
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i + s + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hxs]; push_cast; ring⟩)
      · obtain ⟨i, hi, rfl⟩ := mem_realAPSet_iff.mp haJ
        obtain ⟨j, hj, rfl⟩ := mem_realIntervalSet.mp hbI
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨s + i + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hxs]; push_cast; ring⟩)
      · obtain ⟨i, hi, rfl⟩ := mem_realAPSet_iff.mp haJ
        obtain ⟨j, hj, rfl⟩ := mem_realAPSet_iff.mp hbJ
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨2 * s + 1 + i + j, Finset.mem_range.mpr (by omega), by rw [hxs]; push_cast; ring⟩)
    let M : ℤ := max ((n : ℤ) - 1) m
    let E_diff := (Finset.Icc (-M) M).image fun i : ℤ => (i : ℝ)
    let K : ℤ := max ((s : ℤ) + m + 1) ((n : ℤ) - 1 - s)
    let O_diff := (Finset.Icc (-K) (K - 1)).image fun i : ℤ => (i : ℝ) + 1 / 2
    have hEsub : E_diff ⊆ A - A := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      rcases le_total ((n : ℤ) - 1) m with hnm | hnm
      · have hM : M = m := max_eq_right hnm
        rw [hM] at hi1 hi2
        rcases le_total 0 i with h0 | h0
        · refine Finset.mem_sub.mpr ⟨x + i.toNat * 1,
            Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨i.toNat, by omega, rfl⟩),
            x + (0 : ℕ) * 1,
            Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨0, Nat.zero_le m, rfl⟩), ?_⟩
          have : (i.toNat : ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg h0
          simp [this]
        · refine Finset.mem_sub.mpr ⟨x + (0 : ℕ) * 1,
            Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨0, Nat.zero_le m, rfl⟩),
            x + (-i).toNat * 1,
            Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨(-i).toNat, by omega, rfl⟩), ?_⟩
          have : ((-i).toNat : ℝ) = -i := by exact_mod_cast Int.toNat_of_nonneg (by omega)
          simp [this]
      · have hM : M = (n : ℤ) - 1 := max_eq_left hnm
        rw [hM] at hi1 hi2
        rcases le_total 0 i with h0 | h0
        · refine Finset.mem_sub.mpr ⟨(i.toNat : ℝ),
            Finset.mem_union_left _ (mem_realIntervalSet.mpr ⟨i.toNat, by omega, rfl⟩),
            (0 : ℝ), Finset.mem_union_left _ (mem_realIntervalSet.mpr ⟨0, by omega, by simp⟩), ?_⟩
          have : (i.toNat : ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg h0
          simp [this]
        · refine Finset.mem_sub.mpr ⟨(0 : ℝ),
            Finset.mem_union_left _ (mem_realIntervalSet.mpr ⟨0, by omega, by simp⟩),
            ((-i).toNat : ℝ),
            Finset.mem_union_left _ (mem_realIntervalSet.mpr ⟨(-i).toNat, by omega, rfl⟩), ?_⟩
          have : ((-i).toNat : ℝ) = -i := by exact_mod_cast Int.toNat_of_nonneg (by omega)
          simp [this]
    have hOsub : O_diff ⊆ A - A := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      by_cases hji : (s : ℤ) - ((n : ℤ) - 1) ≤ i ∧ i ≤ (s : ℤ) + m
      · -- z ∈ J - I
        let a : ℕ := (max 0 (i - s)).toNat
        let b : ℕ := ((s : ℤ) + a - i).toNat
        refine Finset.mem_sub.mpr ⟨x + a * 1,
          Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨a, by omega, rfl⟩),
          (b : ℝ), Finset.mem_union_left _ (mem_realIntervalSet.mpr ⟨b, by omega, rfl⟩), ?_⟩
        have hba : (s : ℤ) + a - b = i := by omega
        have hbaR : (s : ℝ) + a - b = i := by exact_mod_cast hba
        rw [hxs]; linarith
      · -- z ∈ I - J: we need -(s + m + 1) ≤ i ≤ n - 2 - s
        have hij : -((s : ℤ) + m + 1) ≤ i ∧ i ≤ (n : ℤ) - 2 - s := by
          dsimp only [K] at hi1 hi2
          rcases le_total ((s : ℤ) + m + 1) ((n : ℤ) - 1 - s) with h | h
          · rw [max_eq_right h] at hi1 hi2; omega
          · rw [max_eq_left h] at hi1 hi2; omega
        let a : ℕ := (max 0 (i + s + 1)).toNat
        let b : ℕ := ((a : ℤ) - i - s - 1).toNat
        refine Finset.mem_sub.mpr ⟨(a : ℝ),
          Finset.mem_union_left _ (mem_realIntervalSet.mpr ⟨a, by omega, rfl⟩),
          x + b * 1, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨b, by omega, rfl⟩), ?_⟩
        have hba : (a : ℤ) - s - b - 1 = i := by omega
        have hbaR : (a : ℝ) - s - b - 1 = i := by exact_mod_cast hba
        rw [hxs]; linarith
    have hdisj : Disjoint E_diff O_diff := by
      refine Finset.disjoint_left.mpr fun z hE hO => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp hO
      have h2 : (2 * j + 1 : ℤ) = 2 * i := by
        exact_mod_cast (by push_cast; linarith : ((2 * j + 1 : ℤ) : ℝ) = ((2 * i : ℤ) : ℝ))
      omega
    have hsum_le : (A + A).card ≤ E_sum.card + O_sum.card :=
      (Finset.card_le_card hAadd).trans (Finset.card_union_le _ _)
    have hEsum_c : E_sum.card ≤ max (2 * n - 1) (2 * s + 2 * m + 2) :=
      Finset.card_image_le.trans (by simp)
    have hOsum_c : O_sum.card ≤ n + m :=
      Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
    have hdiff_ge : E_diff.card + O_diff.card ≤ (A - A).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hEsub hOsub)
    have hEdiff_c : E_diff.card = (2 * M + 1).toNat := by
      rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]; congr 1; ring
    have hOdiff_c : O_diff.card = (2 * K).toNat := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have : (a : ℝ) = b := by linarith
        exact_mod_cast this), Int.card_Icc]
      congr 1; ring
    unfold IsMSTDSet
    dsimp only [A, I, J, M, K] at hsum_le hdiff_ge hEdiff_c hOdiff_c
    omega
  · -- 2 * x ∉ ℤ: D = (I-I) ∪ (J-J), J - I, I - J are pairwise disjoint!
    push Not at h2x
    have hsum : (A + A).card ≤ (I + I).card + (J + I).card + (J + J).card := by
      have h : A + A = ((I + I) ∪ (J + I)) ∪ (J + J) := by
        simp only [A, Finset.union_add, Finset.add_union]
        rw [add_comm I J]; simp [Finset.union_assoc, Finset.union_left_comm]
      rw [h]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hIeq : I = realAPSet 0 (n - 1) 1 := by
      rw [realAPSet_zero_one, Nat.sub_add_cancel (by omega)]
    have hII : (I + I).card = 2 * (n - 1) + 1 := by
      rw [hIeq, card_realAPSet_add_self _ _ _ one_ne_zero]
    have hJJ : (J + J).card = 2 * m + 1 := card_realAPSet_add_self _ _ _ one_ne_zero
    have hJI : (J + I).card = (J - I).card := card_add_realIntervalSet_eq_card_sub J n
    have hJI_card : (J - I).card = n + m := by
      have hsub_eq : J - I = (Finset.Icc (-((n : ℤ) - 1)) m).image fun k : ℤ => x + k := by
        ext z
        simp only [Finset.mem_sub, Finset.mem_image, Finset.mem_Icc, J, I, mem_realAPSet_iff,
          mem_realIntervalSet]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨(i : ℤ) - j, ⟨by omega, by omega⟩, by push_cast; ring⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
          let i : ℕ := (max 0 k).toNat
          let j : ℕ := ((i : ℤ) - k).toNat
          refine ⟨x + i * 1, ⟨i, by omega, rfl⟩, (j : ℝ), ⟨j, by omega, rfl⟩, ?_⟩
          have hij : (i : ℤ) - j = k := by omega
          have hijR : (i : ℝ) - j = k := by exact_mod_cast hij
          linarith
      rw [hsub_eq, Finset.card_image_of_injective _ (fun a b h => by
        have : (a : ℝ) = b := by linarith
        exact_mod_cast this), Int.card_Icc]
      omega
    have hIJ_card : (I - J).card = n + m := by
      have hneg : (I - J) = (J - I).image fun z => -z := by
        ext z; simp only [Finset.mem_sub, Finset.mem_image]
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b - a, ⟨b, hb, a, ha, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨b, hb, a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, b, hb, by ring⟩
      rw [hneg, Finset.card_image_of_injective _ neg_injective, hJI_card]
    let D := if n - 1 ≤ m then J - J else I - I
    have hDsub : D ⊆ A - A := by
      dsimp [D]; split_ifs
      · exact Finset.sub_subset_sub Finset.subset_union_right Finset.subset_union_right
      · exact Finset.sub_subset_sub Finset.subset_union_left Finset.subset_union_left
    have hDint : ∀ z ∈ D, ∃ k : ℤ, z = k := by
      intro z hz
      dsimp [D] at hz; split_ifs at hz
      · obtain ⟨_, ha, _, hb, rfl⟩ := Finset.mem_sub.mp hz
        obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp ha
        obtain ⟨j, _, rfl⟩ := mem_realAPSet_iff.mp hb
        exact ⟨(i : ℤ) - j, by push_cast; ring⟩
      · obtain ⟨_, ha, _, hb, rfl⟩ := Finset.mem_sub.mp hz
        obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp ha
        obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp hb
        exact ⟨(i : ℤ) - j, by push_cast; ring⟩
    have hDcard : D.card = 2 * max (n - 1) m + 1 := by
      dsimp [D]; split_ifs with h
      · have hJJsub : J - J = (Finset.Icc (-(m : ℤ)) m).image fun k : ℤ => (k : ℝ) := by
          ext z; simp only [Finset.mem_sub, Finset.mem_image, Finset.mem_Icc, J, mem_realAPSet_iff]
          constructor
          · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
            exact ⟨(i : ℤ) - j, ⟨by omega, by omega⟩, by push_cast; ring⟩
          · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
            let i : ℕ := (max 0 k).toNat
            let j : ℕ := ((i : ℤ) - k).toNat
            refine ⟨x + i * 1, ⟨i, by omega, rfl⟩, x + j * 1, ⟨j, by omega, rfl⟩, ?_⟩
            have : (i : ℝ) - j = k := by exact_mod_cast (show (i : ℤ) - j = k by omega)
            linarith
        rw [hJJsub, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]; omega
      · have hIIsub : I - I = (Finset.Icc (-((n - 1 : ℕ) : ℤ)) (n - 1 : ℕ)).image
            fun k : ℤ => (k : ℝ) := by
          ext z
          simp only [Finset.mem_sub, Finset.mem_image, Finset.mem_Icc, I, mem_realIntervalSet]
          constructor
          · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
            exact ⟨(i : ℤ) - j, ⟨by omega, by omega⟩, by push_cast; ring⟩
          · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
            let i : ℕ := (max 0 k).toNat
            let j : ℕ := ((i : ℤ) - k).toNat
            refine ⟨(i : ℝ), ⟨i, by omega, rfl⟩, (j : ℝ), ⟨j, by omega, rfl⟩, ?_⟩
            have : (i : ℝ) - j = k := by exact_mod_cast (show (i : ℤ) - j = k by omega)
            linarith
        rw [hIIsub, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]; omega
    have hDJI : Disjoint D (J - I) := Finset.disjoint_left.mpr fun z hD hJI' => by
      obtain ⟨k, rfl⟩ := hDint z hD
      obtain ⟨_, ha, _, hb, he⟩ := Finset.mem_sub.mp hJI'
      obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp ha
      obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp hb
      exact hxZ (k + j - i) (by push_cast; linarith)
    have hDIJ : Disjoint D (I - J) := Finset.disjoint_left.mpr fun z hD hIJ' => by
      obtain ⟨k, rfl⟩ := hDint z hD
      obtain ⟨_, ha, _, hb, he⟩ := Finset.mem_sub.mp hIJ'
      obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp ha
      obtain ⟨j, _, rfl⟩ := mem_realAPSet_iff.mp hb
      exact hxZ ((i : ℤ) - j - k) (by push_cast; linarith)
    have hJIIJ : Disjoint (J - I) (I - J) := Finset.disjoint_left.mpr fun z h1 h2 => by
      obtain ⟨_, ha, _, hb, he1⟩ := Finset.mem_sub.mp h1
      obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp ha
      obtain ⟨j, _, rfl⟩ := mem_realIntervalSet.mp hb
      obtain ⟨_, hc, _, hd', he2⟩ := Finset.mem_sub.mp h2
      obtain ⟨k, _, rfl⟩ := mem_realIntervalSet.mp hc
      obtain ⟨l, _, rfl⟩ := mem_realAPSet_iff.mp hd'
      exact h2x ((j : ℤ) + k - i - l) (by push_cast; linarith)
    have hlow := Finset.card_le_card (Finset.union_subset (Finset.union_subset hDsub
      (Finset.sub_subset_sub Finset.subset_union_right Finset.subset_union_left))
      (Finset.sub_subset_sub Finset.subset_union_left Finset.subset_union_right))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDIJ, hJIIJ⟩),
      Finset.card_union_of_disjoint hDJI, hDcard, hJI_card, hIJ_card] at hlow
    rw [hII, hJJ, hJI, hJI_card] at hsum
    unfold IsMSTDSet
    dsimp only [A, I, J] at hlow hsum
    omega

/-! ### The 1-unit gap `(n : ℝ) - 2 < d < (n : ℝ) - 1` when `x ∉ ℤ` and `d ∉ ℤ` -/

private theorem not_isMSTDSet_intervalAP_overlap_gap (n m : ℕ) (x d : ℝ)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hx₀ : 0 < x) (hx₁ : x < (n : ℝ) - 1)
    (hxZ : ∀ k : ℤ, x ≠ k) (hdZ : ∀ k : ℤ, d ≠ k)
    (hdlo : (n : ℝ) - 2 < d) (hdhi : d < (n : ℝ) - 1) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  classical
  let I := realIntervalSet n
  let J := realAPSet x m d
  let A := I ∪ J
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : 0 < d := by linarith
  have hd1 : 1 < d := by linarith
  have h2d : (n : ℝ) - 1 < 2 * d := by linarith
  have h3d : (n : ℝ) < 3 * d := by linarith
  have h0I : (0 : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨0, by omega, by simp⟩
  have h1I : (1 : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨1, by omega, by simp⟩
  have hAI_lo : ∀ z ∈ A - I, -((n : ℝ) - 1) ≤ z := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hz
    obtain ⟨k, hk, rfl⟩ := mem_realIntervalSet.mp hv
    have hk1 : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
      linarith
    have hu0 : 0 ≤ u := by
      rcases Finset.mem_union.mp hu with huI | huJ
      · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI; exact Nat.cast_nonneg i
      · obtain ⟨j, _, rfl⟩ := mem_realAPSet_iff.mp huJ; positivity
    linarith
  have hJJ_card : (J + J).card = 2 * m + 1 := card_realAPSet_add_self x m d hd0.ne'
  -- Subcase 1: x = d
  by_cases hxd : x = d
  · subst x
    let Q' := (Finset.Icc 1 (m + 1)).image fun j : ℕ => -((j : ℝ) * d)
    let E₁' := (Finset.Icc 3 (m + 1)).image fun j : ℕ => 1 - (j : ℝ) * d
    have hQ'sub : Q' ⊆ A - A := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      refine Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
        d + ((j - 1 : ℕ) : ℝ) * d,
        Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨j - 1, by omega, rfl⟩), ?_⟩
      rw [Nat.cast_sub hj1, Nat.cast_one]; ring
    have hE1'sub : E₁' ⊆ A - A := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hj3, hjm⟩ := Finset.mem_Icc.mp hj
      refine Finset.mem_sub.mpr ⟨1, Finset.mem_union_left _ h1I,
        d + ((j - 1 : ℕ) : ℝ) * d,
        Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨j - 1, by omega, rfl⟩), ?_⟩
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hQ'disj : Disjoint (A - I) Q' := by
      refine Finset.disjoint_left.mpr fun z hzAI hzQ => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzQ
      obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
      by_cases hj2 : 2 ≤ j
      · have hmul : 2 * d ≤ (j : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) hd0.le
        linarith [hAI_lo _ hzAI]
      · have hj_eq : j = 1 := by omega
        subst j; simp only [Nat.cast_one, one_mul] at hzAI
        obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp hzAI
        obtain ⟨k, hk, rfl⟩ := mem_realIntervalSet.mp hv
        have hk1 : (k : ℝ) ≤ (n : ℝ) - 1 := by
          have : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
          linarith
        rcases Finset.mem_union.mp hu with huI | huJ
        · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
          exact hdZ ((k : ℤ) - i) (by push_cast; linarith)
        · obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp huJ
          have hi0 : (0 : ℝ) ≤ (i : ℝ) * d := by positivity
          linarith
    have hE1'disj : Disjoint (A - I) E₁' := by
      refine Finset.disjoint_left.mpr fun z hzAI hzE => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzE
      obtain ⟨hj3, _⟩ := Finset.mem_Icc.mp hj
      have hmul : 3 * d ≤ (j : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hj3) hd0.le
      linarith [hAI_lo _ hzAI]
    have hQ'E1' : Disjoint Q' E₁' := by
      refine Finset.disjoint_left.mpr fun z hQ hE => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp hE
      have hdiff : ((j : ℝ) - i) * d = 1 := by linarith
      rcases lt_trichotomy i j with hij | rfl | hij
      · have : (1 : ℝ) ≤ (j : ℝ) - i := by
          have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
          linarith
        have : d ≤ ((j : ℝ) - i) * d := by simpa using mul_le_mul_of_nonneg_right this hd0.le
        linarith
      · linarith
      · have : ((j : ℝ) - i) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by
          have : (j : ℝ) ≤ i := by exact_mod_cast hij.le
          linarith) hd0.le
        linarith
    have hQc : Q'.card = m + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have : (a : ℝ) = b := mul_right_cancel₀ hd0.ne' (by linarith)
        exact_mod_cast this), Nat.card_Icc]; omega
    have hEc : E₁'.card = m - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have : (a : ℝ) = b := mul_right_cancel₀ hd0.ne' (by linarith)
        exact_mod_cast this), Nat.card_Icc]; omega
    have h12d_in : 1 - 2 * d ∈ A - A :=
      Finset.mem_sub.mpr ⟨1, Finset.mem_union_left _ h1I, d + (1 : ℕ) * d,
        Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨1, by omega, rfl⟩), by simp; ring⟩
    have h12d_not_Q' : 1 - 2 * d ∉ Q' := by
      intro hQ; obtain ⟨i, _, he⟩ := Finset.mem_image.mp hQ
      have hdiff : ((2 : ℝ) - i) * d = 1 := by linarith
      rcases lt_trichotomy i 2 with hi | rfl | hi
      · have : (1 : ℝ) ≤ (2 : ℝ) - i := by
          have : (i : ℝ) + 1 ≤ 2 := by exact_mod_cast Nat.succ_le_of_lt hi
          linarith
        have : d ≤ ((2 : ℝ) - i) * d := by simpa using mul_le_mul_of_nonneg_right this hd0.le
        linarith
      · simp at hdiff
      · have : ((2 : ℝ) - i) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by
          have : (2 : ℝ) ≤ i := by exact_mod_cast hi.le
          linarith) hd0.le
        linarith
    have h12d_not_E1' : 1 - 2 * d ∉ E₁' := by
      intro hE; obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hE
      have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have : (2 : ℝ) = j := mul_right_cancel₀ hd0.ne' (by linarith)
      linarith
    by_cases h12d_AI : 1 - 2 * d ∈ A - I
    · -- Then 2 * d = n ∈ I + I ⊆ A + I, so |(J + J) \ (A + I)| ≤ 2 * m = (Q' ∪ E₁').card!
      have h2d_eq : 2 * d = n := by
        obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h12d_AI
        obtain ⟨k, hk, rfl⟩ := mem_realIntervalSet.mp hv
        have hk1 : (k : ℝ) ≤ (n : ℝ) - 1 := by
          have : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
          linarith
        rcases Finset.mem_union.mp hu with huI | huJ
        · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
          have hki : (n : ℝ) - 1 < (k : ℝ) + 1 - i := by linarith
          have hki' : (k : ℝ) + 1 - i ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) i]
          have hkiZ : (n : ℤ) - 1 < (k : ℤ) + 1 - i := by
            exact_mod_cast
              (by push_cast; linarith : ((n : ℤ) - 1 : ℝ) < ((k : ℤ) + 1 - i : ℝ))
          have hkiZ' : (k : ℤ) + 1 - i ≤ n := by
            exact_mod_cast (by push_cast; linarith : ((k : ℤ) + 1 - i : ℝ) ≤ n)
          have : (k : ℤ) + 1 - i = n := by omega
          have : (k : ℝ) + 1 - i = n := by exact_mod_cast this
          linarith
        · obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp huJ
          have hi0 : (0 : ℝ) ≤ (i : ℝ) * d := by positivity
          linarith
      have h2d_JJ : 2 * d ∈ J + J :=
        Finset.mem_add.mpr ⟨d, mem_realAPSet_iff.mpr ⟨0, by omega, by simp⟩,
          d, mem_realAPSet_iff.mpr ⟨0, by omega, by simp⟩, by ring⟩
      have h2d_AI : 2 * d ∈ A + I := Finset.add_subset_add Finset.subset_union_left
        Finset.Subset.rfl (mem_interval_add_interval_of_int (by omega)
          (show 2 * d = ((n : ℤ) : ℝ) by simpa using h2d_eq) (Int.natCast_nonneg n) (by omega))
      refine not_isMSTDSet_of_sdiff_le n J ?_
      have hJJ_le : ((J + J) \ (A + I)).card ≤ 2 * m := by
        have hsub : (J + J) \ (A + I) ⊆ (J + J).erase (2 * d) := fun z hz =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ h2d_AI),
            (Finset.mem_sdiff.mp hz).1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem h2d_JJ, hJJ_card] at hc; omega
      have hEsub : Q' ∪ E₁' ⊆ (A - A) \ (A - I) := Finset.subset_sdiff.mpr
        ⟨Finset.union_subset hQ'sub hE1'sub,
          (Finset.disjoint_union_right.mpr ⟨hQ'disj, hE1'disj⟩).symm⟩
      have hEcard := Finset.card_le_card hEsub
      rw [Finset.card_union_of_disjoint hQ'E1', hQc, hEc] at hEcard
      dsimp only [A, I, J] at hJJ_le hEcard ⊢
      omega
    · refine not_isMSTDSet_of_extra_differences n J (insert (1 - 2 * d) (Q' ∪ E₁'))
        (Finset.insert_subset h12d_in (Finset.union_subset hQ'sub hE1'sub))
        (Finset.disjoint_insert_right.mpr ⟨h12d_AI,
          Finset.disjoint_union_right.mpr ⟨hQ'disj, hE1'disj⟩⟩) ?_
      rw [hJJ_card, Finset.card_insert_of_notMem (by simp [h12d_not_Q', h12d_not_E1']),
        Finset.card_union_of_disjoint hQ'E1', hQc, hEc]
      omega
  -- Subcase 2: x + d = n - 1
  by_cases hxdn : x + d = (n : ℝ) - 1
  · refine not_isMSTDSet_of_sdiff_le n J ?_
    have hn1I : ((n - 1 : ℕ) : ℝ) ∈ I := mem_realIntervalSet.mpr ⟨n - 1, by omega, rfl⟩
    have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hJJ_sub : (J + J) \ (A + I) ⊆ (Finset.Icc 1 m).image fun j : ℕ =>
        if j = 1 then 2 * x else 2 * x + ((m + j : ℕ) : ℝ) * d := by
      intro z hz
      obtain ⟨hzJJ, hzAI⟩ := Finset.mem_sdiff.mp hz
      rw [realAPSet_add_self] at hzJJ
      obtain ⟨k, hk, rfl⟩ := mem_realAPSet_iff.mp hzJJ
      by_cases hk0 : k = 0
      · subst hk0; exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
      · by_cases hkm : k ≤ m + 1
        · exfalso; apply hzAI
          refine Finset.mem_add.mpr ⟨x + ((k - 1 : ℕ) : ℝ) * d,
            Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨k - 1, by omega, rfl⟩),
            ((n - 1 : ℕ) : ℝ), hn1I, ?_⟩
          rw [Nat.cast_sub (by omega), Nat.cast_one, hn1']; linarith
        · exact Finset.mem_image.mpr ⟨k - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
            have hne : k - m ≠ 1 := by omega
            simp only [hne, ↓reduceIte]
            congr 2; exact_mod_cast (show m + (k - m) = k by omega)⟩
    have hJJ_le : ((J + J) \ (A + I)).card ≤ m :=
      (Finset.card_le_card hJJ_sub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega))
    let E := (Finset.Icc 2 m).image fun j : ℕ => -((j : ℝ) * d)
    let E' := (Finset.Icc 2 m).image fun j : ℕ => -(x + (j : ℝ) * d)
    have hEsub : E ⊆ (A - A) \ (A - I) := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hj2, hjm⟩ := Finset.mem_Icc.mp hj
      have hmul : 2 * d ≤ (j : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) hd0.le
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨x,
        Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨0, by omega, by simp⟩),
        x + (j : ℝ) * d, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨j, hjm, rfl⟩),
        by ring⟩, fun h => by linarith [hAI_lo _ h]⟩
    have hE'sub : E' ⊆ (A - A) \ (A - I) := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hj2, hjm⟩ := Finset.mem_Icc.mp hj
      have hmul : 2 * d ≤ (j : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) hd0.le
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
        x + (j : ℝ) * d, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨j, hjm, rfl⟩),
        by ring⟩, fun h => by linarith [hAI_lo _ h]⟩
    have hEE' : Disjoint E E' := by
      refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp h2
      have hx_eq : x = ((i : ℝ) - j) * d := by linarith
      rcases lt_trichotomy j i with hji | rfl | hji
      · by_cases hji1 : i = j + 1
        · subst i; push_cast at hx_eq; exact hxd (by linarith)
        · have : (2 : ℝ) ≤ (i : ℝ) - j := by
            have : (j : ℝ) + 2 ≤ i := by exact_mod_cast (by omega : j + 2 ≤ i)
            linarith
          have : 2 * d ≤ ((i : ℝ) - j) * d := mul_le_mul_of_nonneg_right this hd0.le
          linarith
      · linarith
      · have : ((i : ℝ) - j) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by
          have : (i : ℝ) ≤ j := by exact_mod_cast hji.le
          linarith) hd0.le
        linarith
    have hEc : E.card = m - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have : (a : ℝ) = b := mul_right_cancel₀ hd0.ne' (by linarith)
        exact_mod_cast this), Nat.card_Icc]; omega
    have hE'c : E'.card = m - 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have : (a : ℝ) = b := mul_right_cancel₀ hd0.ne' (by linarith)
        exact_mod_cast this), Nat.card_Icc]; omega
    have htot := Finset.card_le_card (Finset.union_subset hEsub hE'sub)
    rw [Finset.card_union_of_disjoint hEE', hEc, hE'c] at htot
    dsimp only [A, I, J] at hJJ_le htot ⊢
    omega
  -- Subcase 3: x ≠ d and x + d ≠ n - 1
  let Q := (Finset.Icc 1 m).image fun j : ℕ => -((j : ℝ) * d)
  let E₀ := (Finset.Icc 2 m).image fun j : ℕ => -(x + (j : ℝ) * d)
  let E₁ := (Finset.Icc 3 m).image fun j : ℕ => 1 - (x + (j : ℝ) * d)
  have hQsub : Q ⊆ (A - A) \ (A - I) := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨x,
      Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨0, by omega, by simp⟩),
      x + (j : ℝ) * d, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨j, hjm, rfl⟩),
      by ring⟩, fun h => ?_⟩
    by_cases hj2 : 2 ≤ j
    · have hmul : 2 * d ≤ (j : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) hd0.le
      linarith [hAI_lo _ h]
    · have hj_eq : j = 1 := by omega
      subst j; simp only [Nat.cast_one, one_mul] at h
      obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h
      obtain ⟨k, hk, rfl⟩ := mem_realIntervalSet.mp hv
      have hk1 : (k : ℝ) ≤ (n : ℝ) - 1 := by
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
        linarith
      rcases Finset.mem_union.mp hu with huI | huJ
      · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
        exact hdZ ((k : ℤ) - i) (by push_cast; linarith)
      · obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp huJ
        by_cases hi1 : 1 ≤ i
        · have : d ≤ (i : ℝ) * d := by
            simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hi1 : (1 : ℝ) ≤ i) hd0.le
          linarith
        · have hi0 : i = 0 := by omega
          subst i; simp only [Nat.cast_zero, zero_mul, add_zero] at heq
          have hk_lt : (n : ℝ) - 2 < k := by linarith
          have hkZ1 : (n : ℤ) - 2 < k := by
            exact_mod_cast (by push_cast; linarith : ((n : ℤ) - 2 : ℝ) < k)
          have hkZ2 : (k : ℤ) ≤ (n : ℤ) - 1 := by omega
          have hk_eq : (k : ℝ) = (n : ℝ) - 1 := by
            exact_mod_cast (show (k : ℤ) = (n : ℤ) - 1 by omega)
          exact hxdn (by linarith)
  have hE0sub : E₀ ⊆ (A - A) \ (A - I) := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hj2, hjm⟩ := Finset.mem_Icc.mp hj
    have hmul : 2 * d ≤ (j : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hj2) hd0.le
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
      x + (j : ℝ) * d, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨j, hjm, rfl⟩),
      by ring⟩, fun h => by linarith [hAI_lo _ h]⟩
  have hE1sub : E₁ ⊆ (A - A) \ (A - I) := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hj3, hjm⟩ := Finset.mem_Icc.mp hj
    have hmul : 3 * d ≤ (j : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hj3) hd0.le
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨1, Finset.mem_union_left _ h1I,
      x + (j : ℝ) * d, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨j, hjm, rfl⟩),
      by ring⟩, fun h => by linarith [hAI_lo _ h]⟩
  have hQE0 : Disjoint Q E₀ := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp h2
    have hx_eq : x = ((i : ℝ) - j) * d := by linarith
    rcases lt_trichotomy j i with hji | rfl | hji
    · by_cases hji1 : i = j + 1
      · subst i; push_cast at hx_eq; exact hxd (by linarith)
      · have : (2 : ℝ) ≤ (i : ℝ) - j := by
          have : (j : ℝ) + 2 ≤ i := by exact_mod_cast (by omega : j + 2 ≤ i)
          linarith
        have : 2 * d ≤ ((i : ℝ) - j) * d := mul_le_mul_of_nonneg_right this hd0.le
        linarith
    · linarith
    · have : ((i : ℝ) - j) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hji.le
        linarith) hd0.le
      linarith
  have hQE1 : Disjoint Q E₁ := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp h2
    have hx_eq : x - 1 = ((i : ℝ) - j) * d := by linarith
    rcases lt_trichotomy j i with hji | rfl | hji
    · have : (1 : ℝ) ≤ (i : ℝ) - j := by
        have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hji
        linarith
      have : d ≤ ((i : ℝ) - j) * d := by simpa using mul_le_mul_of_nonneg_right this hd0.le
      linarith
    · exact hxZ 1 (by push_cast; linarith)
    · have : ((i : ℝ) - j) * d ≤ -d := by
        have : (i : ℝ) - j ≤ -1 := by
          have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hji
          linarith
        have := mul_le_mul_of_nonneg_right this hd0.le
        linarith
      linarith
  have hE0E1 : Disjoint E₀ E₁ := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp h2
    have hdiff : ((j : ℝ) - i) * d = 1 := by linarith
    rcases lt_trichotomy i j with hij | rfl | hij
    · have : (1 : ℝ) ≤ (j : ℝ) - i := by
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
        linarith
      have : d ≤ ((j : ℝ) - i) * d := by simpa using mul_le_mul_of_nonneg_right this hd0.le
      linarith
    · linarith
    · have : ((j : ℝ) - i) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by
        have : (j : ℝ) ≤ i := by exact_mod_cast hij.le
        linarith) hd0.le
      linarith
  have hQc : Q.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have : (a : ℝ) = b := mul_right_cancel₀ hd0.ne' (by linarith)
      exact_mod_cast this), Nat.card_Icc]; omega
  have hE0c : E₀.card = m - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have : (a : ℝ) = b := mul_right_cancel₀ hd0.ne' (by linarith)
      exact_mod_cast this), Nat.card_Icc]; omega
  have hE1c : E₁.card = m - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have : (a : ℝ) = b := mul_right_cancel₀ hd0.ne' (by linarith)
      exact_mod_cast this), Nat.card_Icc]; omega
  let Base := (Q ∪ E₀) ∪ E₁
  have hBase_sub : Base ⊆ (A - A) \ (A - I) :=
    Finset.union_subset (Finset.union_subset hQsub hE0sub) hE1sub
  have hBase_card : Base.card = 3 * m - 3 := by
    dsimp [Base]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hQE1, hE0E1⟩),
      Finset.card_union_of_disjoint hQE0, hQc, hE0c, hE1c]
    omega
  -- Check the two extra points: p₁ = -(x + d) and p₂ = 1 - (x + 2 * d)
  have hp1_not_Base : -(x + d) ∉ Base := by
    intro h
    rcases Finset.mem_union.mp h with h1 | hE1
    · rcases Finset.mem_union.mp h1 with hQ | hE0
      · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hQ
        have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hx_eq : x = ((i : ℝ) - 1) * d := by linarith
        by_cases hi1 : i = 1
        · subst i; simp at hx_eq; linarith
        · by_cases hi2 : i = 2
          · subst i; exact hxd (by push_cast at hx_eq; linarith)
          · have : (2 : ℝ) ≤ (i : ℝ) - 1 := by
              have : (3 : ℝ) ≤ i := by exact_mod_cast (by omega : 3 ≤ i)
              linarith
            have : 2 * d ≤ ((i : ℝ) - 1) * d := mul_le_mul_of_nonneg_right this hd0.le
            linarith
      · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hE0
        have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have : (1 : ℝ) = j := mul_right_cancel₀ hd0.ne' (by linarith)
        linarith
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hE1
      have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hdiff : ((j : ℝ) - 1) * d = 1 := by linarith
      have : 2 * d ≤ ((j : ℝ) - 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd0.le
      linarith
  have hp2_not_Base : 1 - (x + 2 * d) ∉ Base := by
    intro h
    rcases Finset.mem_union.mp h with h1 | hE1
    · rcases Finset.mem_union.mp h1 with hQ | hE0
      · obtain ⟨i, _, he⟩ := Finset.mem_image.mp hQ
        have hx_eq : x - 1 = ((i : ℝ) - 2) * d := by linarith
        rcases lt_trichotomy i 2 with hi | rfl | hi
        · have : ((i : ℝ) - 2) * d ≤ -d := by
            have : (i : ℝ) - 2 ≤ -1 := by
              have : (i : ℝ) + 1 ≤ 2 := by exact_mod_cast Nat.succ_le_of_lt hi
              linarith
            have := mul_le_mul_of_nonneg_right this hd0.le
            linarith
          linarith
        · exact hxZ 1 (by simp at hx_eq; push_cast; linarith)
        · have : (1 : ℝ) ≤ (i : ℝ) - 2 := by
            have : (3 : ℝ) ≤ i := by exact_mod_cast (by omega : 3 ≤ i)
            linarith
          have : d ≤ ((i : ℝ) - 2) * d := by simpa using mul_le_mul_of_nonneg_right this hd0.le
          linarith
      · obtain ⟨j, _, he⟩ := Finset.mem_image.mp hE0
        have hdiff : ((2 : ℝ) - j) * d = 1 := by linarith
        rcases lt_trichotomy j 2 with hj | rfl | hj
        · have : (1 : ℝ) ≤ (2 : ℝ) - j := by
            have : (j : ℝ) + 1 ≤ 2 := by exact_mod_cast Nat.succ_le_of_lt hj
            linarith
          have : d ≤ ((2 : ℝ) - j) * d := by simpa using mul_le_mul_of_nonneg_right this hd0.le
          linarith
        · simp at hdiff
        · have : ((2 : ℝ) - j) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by
            have : (2 : ℝ) ≤ j := by exact_mod_cast hj.le
            linarith) hd0.le
          linarith
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hE1
      have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have : (2 : ℝ) = j := mul_right_cancel₀ hd0.ne' (by linarith)
      linarith
  have hp1_ne_p2 : -(x + d) ≠ 1 - (x + 2 * d) := fun h => by linarith
  -- Gain from p₁ = -(x + d): either p₁ ∈ (A - A) \ (A - I), or 2*x + d ∈ (J + J) ∩ (A + I).
  have hp1_gain : -(x + d) ∈ (A - A) \ (A - I) ∨ 2 * x + d ∈ A + I := by
    by_cases h1 : -(x + d) ∈ A - I
    · right
      obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h1
      obtain ⟨k, hk, rfl⟩ := mem_realIntervalSet.mp hv
      have hk1 : (k : ℝ) ≤ (n : ℝ) - 1 := by
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
        linarith
      rcases Finset.mem_union.mp hu with huI | huJ
      · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
        have h1' : (n : ℝ) - 2 < (k : ℝ) - i := by linarith
        have h2' : (k : ℝ) - i ≤ (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
        have hZ1 : (n : ℤ) - 2 < (k : ℤ) - i := by
          exact_mod_cast (by push_cast; linarith : ((n : ℤ) - 2 : ℝ) < ((k : ℤ) - i : ℝ))
        have hZ2 : (k : ℤ) - i ≤ (n : ℤ) - 1 := by
          exact_mod_cast (by push_cast; linarith : ((k : ℤ) - i : ℝ) ≤ ((n : ℤ) - 1 : ℝ))
        have : (k : ℝ) - i = (n : ℝ) - 1 := by
          exact_mod_cast (show (k : ℤ) - i = (n : ℤ) - 1 by omega)
        exact absurd (by linarith : x + d = (n : ℝ) - 1) hxdn
      · obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp huJ
        by_cases hi1 : 1 ≤ i
        · have : d ≤ (i : ℝ) * d := by
            simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hi1 : (1 : ℝ) ≤ i) hd0.le
          linarith
        · have hi0 : i = 0 := by omega
          subst i; simp only [Nat.cast_zero, zero_mul, add_zero] at heq
          exact Finset.mem_add.mpr ⟨(k : ℝ), Finset.mem_union_left _
            (mem_realIntervalSet.mpr ⟨k, hk, rfl⟩), 0, h0I, by linarith⟩
    · left
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨0, Finset.mem_union_left _ h0I,
        x + (1 : ℕ) * d, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨1, by omega, rfl⟩),
        by ring⟩, h1⟩
  -- Gain from p₂ = 1 - (x + 2*d): either p₂ ∈ (A - A) \ (A - I), or 2*x + 2*d ∈ A + I,
  -- or (n = 3 ∧ x + 2 * d = 3).
  have hp2_gain : 1 - (x + 2 * d) ∈ (A - A) \ (A - I) ∨ 2 * x + 2 * d ∈ A + I ∨
      (n = 3 ∧ x + 2 * d = 3) := by
    by_cases h2 : 1 - (x + 2 * d) ∈ A - I
    · right
      by_cases hn4 : 4 ≤ n
      · have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        exfalso; linarith [hAI_lo _ h2]
      · have hn3 : n = 3 := by omega
        obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_sub.mp h2
        obtain ⟨k, hk, rfl⟩ := mem_realIntervalSet.mp hv
        have hk1 : (k : ℝ) ≤ 2 := by
          have : (k : ℝ) + 1 ≤ 3 := by exact_mod_cast (show k + 1 ≤ 3 by omega)
          linarith
        rcases Finset.mem_union.mp hu with huI | huJ
        · obtain ⟨i, _, rfl⟩ := mem_realIntervalSet.mp huI
          have hlo : (2 : ℝ) < (k : ℝ) + 1 - i := by linarith
          have hhi : (k : ℝ) + 1 - i ≤ 3 := by linarith [Nat.cast_nonneg (α := ℝ) i]
          have hZ1 : (2 : ℤ) < (k : ℤ) + 1 - i := by
            exact_mod_cast (by push_cast; linarith : ((2 : ℤ) : ℝ) < ((k : ℤ) + 1 - i : ℝ))
          have hZ2 : (k : ℤ) + 1 - i ≤ 3 := by
            exact_mod_cast (by push_cast; linarith : ((k : ℤ) + 1 - i : ℝ) ≤ 3)
          have : (k : ℝ) + 1 - i = 3 := by
            exact_mod_cast (show (k : ℤ) + 1 - i = 3 by omega)
          exact Or.inr ⟨hn3, by linarith⟩
        · obtain ⟨i, _, rfl⟩ := mem_realAPSet_iff.mp huJ
          by_cases hi1 : 1 ≤ i
          · have : d ≤ (i : ℝ) * d := by
              simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hi1 : (1 : ℝ) ≤ i) hd0.le
            linarith
          · have hi0 : i = 0 := by omega
            subst i; simp only [Nat.cast_zero, zero_mul, add_zero] at heq
            exact Or.inl (Finset.add_subset_add Finset.subset_union_left Finset.Subset.rfl
              (mem_interval_add_interval_of_int (by omega)
                (show 2 * x + 2 * d = ((k + 1 : ℤ) : ℝ) by push_cast; linarith)
                (by omega) (by omega)))
    · left
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sub.mpr ⟨1, Finset.mem_union_left _ h1I,
        x + (2 : ℕ) * d, Finset.mem_union_right _ (mem_realAPSet_iff.mpr ⟨2, by omega, rfl⟩),
        by ring⟩, h2⟩
  -- Special case: n = 3, m = 2, x + 2 * d = 3 -> A = I_4 ∪ {x, x + d}!
  rcases hp2_gain with hp2_diff | hp2_sum | ⟨hn3, hx2d⟩
  · -- p₂ ∈ (A - A) \ (A - I)
    refine not_isMSTDSet_of_sdiff_le n J ?_
    rcases hp1_gain with hp1_diff | hp1_sum
    · have hEsub : insert (-(x + d)) (insert (1 - (x + 2 * d)) Base) ⊆ (A - A) \ (A - I) :=
        Finset.insert_subset hp1_diff (Finset.insert_subset hp2_diff hBase_sub)
      have hEc := Finset.card_le_card hEsub
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, not_or]; exact ⟨hp1_ne_p2, hp1_not_Base⟩),
        Finset.card_insert_of_notMem hp2_not_Base, hBase_card] at hEc
      have hJJ_le : ((J + J) \ (A + I)).card ≤ 2 * m + 1 :=
        (Finset.card_le_card Finset.sdiff_subset).trans hJJ_card.le
      dsimp only [A, I, J] at hJJ_le hEc ⊢
      omega
    · have hEsub : insert (1 - (x + 2 * d)) Base ⊆ (A - A) \ (A - I) :=
        Finset.insert_subset hp2_diff hBase_sub
      have hEc := Finset.card_le_card hEsub
      rw [Finset.card_insert_of_notMem hp2_not_Base, hBase_card] at hEc
      have hmemJJ : 2 * x + d ∈ J + J :=
        Finset.mem_add.mpr ⟨x, mem_realAPSet_iff.mpr ⟨0, by omega, by simp⟩,
          x + (1 : ℕ) * d, mem_realAPSet_iff.mpr ⟨1, by omega, rfl⟩, by simp; ring⟩
      have hJJ_le : ((J + J) \ (A + I)).card ≤ 2 * m := by
        have hsub : (J + J) \ (A + I) ⊆ (J + J).erase (2 * x + d) := fun z hz =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hp1_sum),
            (Finset.mem_sdiff.mp hz).1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmemJJ, hJJ_card] at hc; omega
      dsimp only [A, I, J] at hJJ_le hEc ⊢
      omega
  · -- 2*x + 2*d ∈ A + I
    refine not_isMSTDSet_of_sdiff_le n J ?_
    have hmemJJ2 : 2 * x + 2 * d ∈ J + J :=
      Finset.mem_add.mpr ⟨x, mem_realAPSet_iff.mpr ⟨0, by omega, by simp⟩,
        x + (2 : ℕ) * d, mem_realAPSet_iff.mpr ⟨2, by omega, rfl⟩, by simp; ring⟩
    rcases hp1_gain with hp1_diff | hp1_sum
    · have hEsub : insert (-(x + d)) Base ⊆ (A - A) \ (A - I) :=
        Finset.insert_subset hp1_diff hBase_sub
      have hEc := Finset.card_le_card hEsub
      rw [Finset.card_insert_of_notMem hp1_not_Base, hBase_card] at hEc
      have hJJ_le : ((J + J) \ (A + I)).card ≤ 2 * m := by
        have hsub : (J + J) \ (A + I) ⊆ (J + J).erase (2 * x + 2 * d) := fun z hz =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hp2_sum),
            (Finset.mem_sdiff.mp hz).1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmemJJ2, hJJ_card] at hc; omega
      dsimp only [A, I, J] at hJJ_le hEc ⊢
      omega
    · have hmemJJ1 : 2 * x + d ∈ J + J :=
        Finset.mem_add.mpr ⟨x, mem_realAPSet_iff.mpr ⟨0, by omega, by simp⟩,
          x + (1 : ℕ) * d, mem_realAPSet_iff.mpr ⟨1, by omega, rfl⟩, by simp; ring⟩
      have hne12 : 2 * x + d ≠ 2 * x + 2 * d := fun h => by linarith
      have hJJ_le : ((J + J) \ (A + I)).card ≤ 2 * m - 1 := by
        have hsub : (J + J) \ (A + I) ⊆ ((J + J).erase (2 * x + 2 * d)).erase (2 * x + d) := by
          intro z hz
          refine Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hp1_sum),
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hp2_sum),
              (Finset.mem_sdiff.mp hz).1⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12, hmemJJ1⟩),
          Finset.card_erase_of_mem hmemJJ2, hJJ_card] at hc
        omega
      have hEc := Finset.card_le_card hBase_sub
      rw [hBase_card] at hEc
      dsimp only [A, I, J] at hJJ_le hEc ⊢
      omega
  · -- n = 3 ∧ x + 2 * d = 3
    by_cases hm2 : m = 2
    · have hAeq : realIntervalSet n ∪ realAPSet x m d = realIntervalSet 4 ∪ {x, x + d} := by
        rw [hn3, hm2]
        ext z
        simp only [Finset.mem_union, mem_realIntervalSet, mem_realAPSet_iff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · exact Or.inl ⟨i, by omega, rfl⟩
          · interval_cases i
            · exact Or.inr (Or.inl (by simp))
            · exact Or.inr (Or.inr (by simp))
            · exact Or.inl ⟨3, by omega, by simp [hx2d]⟩
        · rintro (⟨i, hi, rfl⟩ | rfl | rfl)
          · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
            · exact Or.inl ⟨i, hlt, rfl⟩
            · exact Or.inr ⟨2, by omega, by simp [hx2d]⟩
          · exact Or.inr ⟨0, by omega, by simp⟩
          · exact Or.inr ⟨1, by omega, by simp⟩
      rw [hAeq]
      exact not_isMSTDSet_interval_union_pair 4 x (x + d) (by omega) (by linarith)
    · -- m ≥ 3: Base (3m-3) + gain from p₁ (+1) gives 3m-2 ≥ 2m+1!
      have hm3 : 3 ≤ m := by omega
      refine not_isMSTDSet_of_sdiff_le n J ?_
      rcases hp1_gain with hp1_diff | hp1_sum
      · have hEsub : insert (-(x + d)) Base ⊆ (A - A) \ (A - I) :=
          Finset.insert_subset hp1_diff hBase_sub
        have hEc := Finset.card_le_card hEsub
        rw [Finset.card_insert_of_notMem hp1_not_Base, hBase_card] at hEc
        have hJJ_le : ((J + J) \ (A + I)).card ≤ 2 * m + 1 :=
          (Finset.card_le_card Finset.sdiff_subset).trans hJJ_card.le
        dsimp only [A, I, J] at hJJ_le hEc ⊢
        omega
      · have hmemJJ1 : 2 * x + d ∈ J + J :=
          Finset.mem_add.mpr ⟨x, mem_realAPSet_iff.mpr ⟨0, by omega, by simp⟩,
            x + (1 : ℕ) * d, mem_realAPSet_iff.mpr ⟨1, by omega, rfl⟩, by simp; ring⟩
        have hJJ_le : ((J + J) \ (A + I)).card ≤ 2 * m := by
          have hsub : (J + J) \ (A + I) ⊆ (J + J).erase (2 * x + d) := fun z hz =>
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hp1_sum),
              (Finset.mem_sdiff.mp hz).1⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmemJJ1, hJJ_card] at hc; omega
        have hEc := Finset.card_le_card hBase_sub
        rw [hBase_card] at hEc
        dsimp only [A, I, J] at hJJ_le hEc ⊢
        omega

/-- **Two overlapping progressions with rational ratios, outside two open cases, are not MSTD.**
For real numbers $x, d$ and a natural number $m$, write
$J(x, m, d) = \{x + id : i = 0, 1, \ldots, m\}$. Let $x_1, x_2, d_1, d_2$ be real numbers with
$d_1 > 0$, let $m_1, m_2$ be natural numbers with $x_2 < x_1 + m_1 d_1$, and let
$s_1, s_2, p_1, p_2, q_1, q_2$ be natural numbers with $p_1, p_2, q_1, q_2 > 0$,
$\gcd(p_1, q_1) = \gcd(p_2, q_2) = 1$, $(x_2 - x_1)/d_1 = s_1 + p_1/q_1$ and
$d_2/d_1 = s_2 + p_2/q_2$. Suppose that neither of the following holds: (i) $\gcd(q_1, q_2) > 1$
and $0 < d_2 < (m_1 - 1) d_1$; (ii) $q_1 = 2$, $\gcd(2, q_2) = 1$ and $0 < d_2 < (m_1 - 1) d_1$.
Then $J(x_1, m_1, d_1) \cup J(x_2, m_2, d_2)$ is not an MSTD set.

Since $d_1 > 0$ and $d_2/d_1 = s_2 + p_2/q_2 > 0$, also $d_2 > 0$, so the condition
$x_2 < x_1 + m_1 d_1$ says that the smallest element of $J(x_2, m_2, d_2)$ is less than the largest
element of $J(x_1, m_1, d_1)$. Cases (i) and (ii) are the two cases the source leaves open.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Theorem 2
(`integers-2026-A58-thm-2`). -/
public theorem not_isMSTDSet_union_two_ap_overlap (x₁ x₂ d₁ d₂ : ℝ) (m₁ m₂ : ℕ)
    (hd₁ : 0 < d₁) (s₁ s₂ p₁ p₂ q₁ q₂ : ℕ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hcop₁ : Nat.Coprime p₁ q₁) (hcop₂ : Nat.Coprime p₂ q₂)
    (hx : (x₂ - x₁) / d₁ = s₁ + (p₁ : ℝ) / q₁) (hd : d₂ / d₁ = s₂ + (p₂ : ℝ) / q₂)
    (hlt : x₂ < x₁ + m₁ * d₁)
    (hexc₁ : ¬ (1 < Nat.gcd q₁ q₂ ∧ 0 < d₂ ∧ d₂ < ((m₁ : ℝ) - 1) * d₁))
    (hexc₂ : ¬ (q₁ = 2 ∧ Nat.Coprime 2 q₂ ∧ 0 < d₂ ∧ d₂ < ((m₁ : ℝ) - 1) * d₁)) :
    ¬ IsMSTDSet (realAPSet x₁ m₁ d₁ ∪ realAPSet x₂ m₂ d₂) := by
  -- Affine normalization: z ↦ d₁⁻¹ * z + (-(d₁⁻¹ * x₁))
  let c := d₁⁻¹
  let x := (x₂ - x₁) / d₁
  let d := d₂ / d₁
  have hc : 0 < c := inv_pos.mpr hd₁
  have hc₁ : c * d₁ = 1 := inv_mul_cancel₀ hd₁.ne'
  have hcx : c * x₂ + -(c * x₁) = x := by dsimp [c, x]; ring
  have hcd : c * d₂ = d := by dsimp [c, d]; ring
  have himg := isMSTDSet_image_affine_iff (realAPSet x₁ m₁ d₁ ∪ realAPSet x₂ m₂ d₂)
    c (-(c * x₁)) hc.ne'
  rw [Finset.image_union, image_affine_realAPSet, image_affine_realAPSet,
    add_neg_cancel, hc₁, hcx, hcd, realAPSet_zero_one] at himg
  apply (not_congr himg).mp
  have hx₀ : 0 < x := by
    dsimp only [x]; rw [hx]
    have : (0 : ℝ) < (p₁ : ℝ) / q₁ := div_pos (by exact_mod_cast hp₁) (by exact_mod_cast hq₁)
    linarith [Nat.cast_nonneg (α := ℝ) s₁]
  have hd₀ : 0 < d := by
    dsimp only [d]; rw [hd]
    have : (0 : ℝ) < (p₂ : ℝ) / q₂ := div_pos (by exact_mod_cast hp₂) (by exact_mod_cast hq₂)
    linarith [Nat.cast_nonneg (α := ℝ) s₂]
  have hd₂ : 0 < d₂ := by
    have : d₂ = d * d₁ := by dsimp [d]; field_simp
    rw [this]; positivity
  have hx₁ : x < m₁ := by
    dsimp [x]; rw [div_lt_iff₀ hd₁]; linarith
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0; have : m₁ = 0 := by omega
    subst m₁; simp at hx₁; linarith
  let n := m₁ + 1
  have hx_lt_n1 : x < (n : ℝ) - 1 := by
    dsimp [n]; rw [Nat.cast_add, Nat.cast_one]; linarith
  -- Small length cases: m₂ = 0, m₁ = 1, m₂ = 1
  by_cases hm₂0 : m₂ = 0
  · subst m₂; rw [realAPSet_zero]
    exact not_isMSTDSet_interval_union_singleton n x (by omega) hx₀ hx_lt_n1
  by_cases hm₁1 : m₁ = 1
  · subst m₁
    by_cases hm₂1 : m₂ = 1
    · subst m₂
      refine not_isMSTDSet_of_card_le_four _ ?_
      refine (Finset.card_union_le _ _).trans ?_
      rw [card_realIntervalSet, card_realAPSet x 1 hd₀.ne']
    · -- Swap: rescale J(x, m₂, d) to I_{m₂ + 1}, so I_2 becomes a 2-element set!
      have himg2 := isMSTDSet_image_affine_iff (realIntervalSet 2 ∪ realAPSet x m₂ d)
        d⁻¹ (-(d⁻¹ * x)) (inv_ne_zero hd₀.ne')
      rw [Finset.image_union, image_affine_realAPSet, add_neg_cancel, inv_mul_cancel₀ hd₀.ne',
        realAPSet_zero_one, Finset.union_comm] at himg2
      apply (not_congr himg2).mp
      have hI2 : (realIntervalSet 2).image (fun z => d⁻¹ * z + -(d⁻¹ * x)) =
          {-(d⁻¹ * x), d⁻¹ + -(d⁻¹ * x)} := by
        ext w; simp only [Finset.mem_image, mem_realIntervalSet, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
          interval_cases i <;> [exact Or.inl (by simp); exact Or.inr (by simp)]
        · rintro (rfl | rfl)
          · exact ⟨0, ⟨0, by omega, by simp⟩, by simp⟩
          · exact ⟨1, ⟨1, by omega, by simp⟩, by simp⟩
      rw [hI2]
      exact not_isMSTDSet_interval_union_pair (m₂ + 1) (-(d⁻¹ * x)) (d⁻¹ + -(d⁻¹ * x))
        (by omega) (by linarith [inv_pos.mpr hd₀])
  by_cases hm₂1 : m₂ = 1
  · subst m₂
    have hJ1 : realAPSet x 1 d = {x, x + d} := by
      ext z; simp only [mem_realAPSet_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        interval_cases i <;> [exact Or.inl (by simp); exact Or.inr (by simp)]
      · rintro (rfl | rfl)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨1, by omega, by simp⟩
    rw [hJ1]
    exact not_isMSTDSet_interval_union_pair n x (x + d) (by omega) (by linarith)
  -- Now n = m₁ + 1 ≥ 3 and m₂ ≥ 2!
  have hn3 : 3 ≤ n := by omega
  have hm₂2 : 2 ≤ m₂ := by omega
  -- Case q₁ = 1: x is a natural number in {0, ..., n - 1}, done by start-in-interval lemma!
  by_cases hq₁1 : q₁ = 1
  · subst q₁
    have hx_nat : x = ((s₁ + p₁ : ℕ) : ℝ) := by dsimp only [x]; rw [hx]; push_cast; ring
    have hx_lt : s₁ + p₁ < n := by
      have : ((s₁ + p₁ : ℕ) : ℝ) < n := by linarith
      exact_mod_cast this
    rw [hx_nat]
    exact not_isMSTDSet_intervalAP_of_start_mem_interval n m₂ (s₁ + p₁) d hx_lt hd₀
  -- Now q₁ ≥ 2. Reduce p₁ mod q₁!
  have hq₁2 : 2 ≤ q₁ := by omega
  let r₁ := p₁ % q₁
  let t₁ := s₁ + p₁ / q₁
  have hcop_r₁ : Nat.Coprime r₁ q₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have : Nat.gcd r₁ q₁ = Nat.gcd p₁ q₁ := by
      dsimp [r₁]; rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact this.trans hcop₁
  have hr₁_pos : 0 < r₁ := by
    by_contra h0; have hr0 : r₁ = 0 := by omega
    rw [hr0, Nat.coprime_zero_left] at hcop_r₁; omega
  have hr₁_lt : r₁ < q₁ := Nat.mod_lt p₁ hq₁
  have hx_red : x = (t₁ : ℝ) + (r₁ : ℝ) / q₁ := by
    have hdiv : p₁ = q₁ * (p₁ / q₁) + r₁ := (Nat.div_add_mod p₁ q₁).symm
    have hdivR : (p₁ : ℝ) = (q₁ : ℝ) * (p₁ / q₁ : ℕ) + r₁ := by exact_mod_cast hdiv
    have hq₁R : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq₁.ne'
    dsimp only [x, t₁]; rw [hx]; push_cast; rw [hdivR]; field_simp; ring
  have hxZ : ∀ k : ℤ, x ≠ k := by
    intro k hk
    have hq₁R : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq₁.ne'
    have hmul : (q₁ : ℝ) * x = (q₁ : ℝ) * t₁ + r₁ := by rw [hx_red]; field_simp
    rw [hk] at hmul
    have hZ : (q₁ : ℤ) * k = (q₁ : ℤ) * t₁ + r₁ := by
      exact_mod_cast (by push_cast; linarith [hmul] : ((q₁ : ℤ) * k : ℝ) = ((q₁ : ℤ) * t₁ + r₁ : ℝ))
    have hdvd : (q₁ : ℤ) ∣ (r₁ : ℤ) := ⟨k - t₁, by linarith⟩
    have hdvdN : q₁ ∣ r₁ := Int.ofNat_dvd.mp hdvd
    exact absurd (Nat.le_of_dvd hr₁_pos hdvdN) (not_le.mpr hr₁_lt)
  have hxN : x ∉ Set.range ((↑) : ℕ → ℝ) := fun ⟨k, hk⟩ => hxZ k hk.symm
  -- Split on q₂ = 1 vs q₂ ≥ 2
  by_cases hq₂1 : q₂ = 1
  · subst q₂
    let d₀ : ℕ := s₂ + p₂
    have hd_nat : d = (d₀ : ℝ) := by dsimp only [d, d₀]; rw [hd]; push_cast; ring
    have hd₀_pos : 1 ≤ d₀ := by dsimp [d₀]; omega
    rw [hd_nat]
    by_cases hd1 : d₀ = 1
    · rw [hd1, Nat.cast_one]
      exact not_isMSTDSet_unit_steps_overlap n m₂ x (by omega) hx₀ hx_lt_n1 hxZ
    · by_cases hdn : n ≤ d₀
      · exact not_isMSTDSet_intervalAP_overlap_large_diff n m₂ d₀ x hn3 hm₂2 hdn hxN hx₀ hx_lt_n1
      · have hd2 : 2 ≤ d₀ := by omega
        have hdn1 : d₀ ≤ n - 1 := by omega
        by_cases hq₁_eq2 : q₁ = 2
        · have hr₁_eq1 : r₁ = 1 := by omega
          have hx_half : x = (t₁ : ℝ) + 1 / 2 := by
            rw [hx_red, hq₁_eq2, hr₁_eq1]; norm_num
          exact not_isMSTDSet_intervalAP_overlap_half n m₂ d₀ t₁ x hn3 hm₂2 hd2 hdn1
            hx_half hx_lt_n1
        · exact not_isMSTDSet_intervalAP_overlap_of_den_ne_two n m₂ d₀ x hn3 hm₂2 hd2 hdn1
            (Or.inr ⟨t₁, r₁, q₁, hr₁_pos, hr₁_lt, hq₁_eq2, hcop_r₁, hx_red⟩) hx₀ hx_lt_n1
  · -- q₂ ≥ 2! Reduce p₂ mod q₂!
    have hq₂2 : 2 ≤ q₂ := by omega
    let r₂ := p₂ % q₂
    let t₂ := s₂ + p₂ / q₂
    have hcop_r₂ : Nat.Coprime r₂ q₂ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have : Nat.gcd r₂ q₂ = Nat.gcd p₂ q₂ := by
        dsimp [r₂]; rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact this.trans hcop₂
    have hr₂_pos : 0 < r₂ := by
      by_contra h0; have hr0 : r₂ = 0 := by omega
      rw [hr0, Nat.coprime_zero_left] at hcop_r₂; omega
    have hr₂_lt : r₂ < q₂ := Nat.mod_lt p₂ hq₂
    have hd_red : d = (t₂ : ℝ) + (r₂ : ℝ) / q₂ := by
      have hdiv : p₂ = q₂ * (p₂ / q₂) + r₂ := (Nat.div_add_mod p₂ q₂).symm
      have hdivR : (p₂ : ℝ) = (q₂ : ℝ) * (p₂ / q₂ : ℕ) + r₂ := by exact_mod_cast hdiv
      have hq₂R : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hq₂.ne'
      dsimp only [d, t₂]; rw [hd]; push_cast; rw [hdivR]; field_simp; ring
    have hdZ : ∀ k : ℤ, d ≠ k := by
      intro k hk
      have hq₂R : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hq₂.ne'
      have hmul : (q₂ : ℝ) * d = (q₂ : ℝ) * t₂ + r₂ := by rw [hd_red]; field_simp
      rw [hk] at hmul
      have hZ : (q₂ : ℤ) * k = (q₂ : ℤ) * t₂ + r₂ := by
        exact_mod_cast
          (by push_cast; linarith [hmul] : ((q₂ : ℤ) * k : ℝ) = ((q₂ : ℤ) * t₂ + r₂ : ℝ))
      have hdvd : (q₂ : ℤ) ∣ (r₂ : ℤ) := ⟨k - t₂, by linarith⟩
      have hdvdN : q₂ ∣ r₂ := Int.ofNat_dvd.mp hdvd
      exact absurd (Nat.le_of_dvd hr₂_pos hdvdN) (not_le.mpr hr₂_lt)
    have hdN : d ∉ Set.range ((↑) : ℕ → ℝ) := fun ⟨k, hk⟩ => hdZ k hk.symm
    -- Split on gcd(q₁, q₂) > 1 vs Coprime q₁ q₂
    by_cases hgcd : 1 < Nat.gcd q₁ q₂
    · have hd_ge : (n : ℝ) - 2 ≤ d := by
        by_contra hlt_d
        push Not at hlt_d
        apply hexc₁
        refine ⟨hgcd, hd₂, ?_⟩
        have h1 : d < (m₁ : ℝ) - 1 := by
          dsimp [n] at hlt_d; rw [Nat.cast_add, Nat.cast_one] at hlt_d; linarith
        have h2 : d * d₁ < ((m₁ : ℝ) - 1) * d₁ := mul_lt_mul_of_pos_right h1 hd₁
        have h3 : d * d₁ = d₂ := by dsimp [d]; field_simp
        linarith
      have hd_gt : (n : ℝ) - 2 < d := lt_of_le_of_ne hd_ge (fun h =>
        hdZ ((n : ℤ) - 2) (by push_cast; exact h.symm))
      rcases lt_or_gt_of_ne (fun h => hdZ ((n : ℤ) - 1) (by push_cast; exact h)) with hd_lt | hd_big
      · exact not_isMSTDSet_intervalAP_overlap_gap n m₂ x d hn3 hm₂2 hx₀ hx_lt_n1 hxZ hdZ
          hd_gt hd_lt
      · exact not_isMSTDSet_intervalAP_overlap_of_one_lt_gcd n m₂ x d s₁ s₂ p₁ p₂ q₁ q₂
          hn3 hm₂2 hp₁ hp₂ hcop₁ hcop₂ hgcd hx hd hx_lt_n1 hd_big
    · have hcop_q : Nat.Coprime q₁ q₂ := by
        have hg_pos : 0 < Nat.gcd q₁ q₂ := Nat.gcd_pos_of_pos_left q₂ hq₁
        exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
      by_cases hq₁_eq2 : q₁ = 2
      · have hcop2 : Nat.Coprime 2 q₂ := hq₁_eq2 ▸ hcop_q
        have hd_ge : (n : ℝ) - 2 ≤ d := by
          by_contra hlt_d
          push Not at hlt_d
          apply hexc₂
          refine ⟨hq₁_eq2, hcop2, hd₂, ?_⟩
          have h1 : d < (m₁ : ℝ) - 1 := by
            dsimp [n] at hlt_d; rw [Nat.cast_add, Nat.cast_one] at hlt_d; linarith
          have h2 : d * d₁ < ((m₁ : ℝ) - 1) * d₁ := mul_lt_mul_of_pos_right h1 hd₁
          have h3 : d * d₁ = d₂ := by dsimp [d]; field_simp
          linarith
        have hd_gt : (n : ℝ) - 2 < d := lt_of_le_of_ne hd_ge (fun h =>
          hdZ ((n : ℤ) - 2) (by push_cast; exact h.symm))
        rcases lt_or_gt_of_ne (fun h => hdZ ((n : ℤ) - 1) (by push_cast; exact h))
          with hd_lt | hd_big
        · exact not_isMSTDSet_intervalAP_overlap_gap n m₂ x d hn3 hm₂2 hx₀ hx_lt_n1 hxZ hdZ
            hd_gt hd_lt
        · have hr₁_eq1 : r₁ = 1 := by omega
          have hx_half : x = (t₁ : ℝ) + 1 / 2 := by
            rw [hx_red, hq₁_eq2, hr₁_eq1]; norm_num
          exact not_isMSTDSet_intervalAP_overlap_half_odd_den n m₂ x d t₁ s₂ p₂ q₂
            hn3 hm₂2 hcop2 hx_half hd hx_lt_n1 hd_big
      · have hq₁3 : 3 ≤ q₁ := by omega
        exact not_isMSTDSet_intervalAP_overlap_of_coprime_den n m₂ x d hn3 hm₂2 hx₀ hx_lt_n1
          (Or.inr (Or.inr ⟨s₁, s₂, p₁, p₂, q₁, q₂, hp₁, hp₂, hcop₁, hcop₂, hcop_q, hq₁3,
            hx, hd, hdN⟩))

end

end MetaMathlibExt
