/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.GroupedMoment
public import MathlibExt.Combinatorics.FourFiveColouring.DuplicateDiagrams
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Attach one distinct fresh activation to a weighted uniform witness family. A pin that
is not the mark costs one extra initiation probability; a pin that is the mark uses the
maximum marked-column weight. -/

@[expose] public section

namespace FourFiveColouring

namespace ExtraSlot

open Finset DuplicateDiagrams GroupedMoment

/-- **Adjoining a distinct external mark.** Drop each set already containing $g$ from $F$, then
insert $g$ into every remaining set.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def attach {E : Type*} [DecidableEq E] (g : E) (F : Finset (Finset E)) :=
  (F.filter (g ∉ ·)).image (insert g)

private theorem pin_le {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (x : E) (T : Finset E) :
    (link (attach x F) T).card ≤ (link F (T.erase x)).card := by
  refine (card_le_card (t := (link F (T.erase x)).image (insert x)) ?_).trans card_image_le
  intro U hu
  obtain ⟨hF,hT⟩ := mem_filter.mp hu
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hF
  exact mem_image.mpr ⟨S,mem_filter.mpr ⟨(mem_filter.mp hs).1,fun _ hh =>
    (mem_insert.mp (hT (mem_erase.mp hh).2)).resolve_left (mem_erase.mp hh).1⟩,rfl⟩

/-- **A fresh mark attached to a uniform family.** On weighted $k$-uniform rows with nonnegative
weights, assume the total mark-column weight is bounded by $G$, each unweighted normalized row
link by $L$, the normalized empty link by $m$, and nonempty normalized links by $B$. Normalization
multiplies a link by $q^{k-|T|}$. For nonnegative budgets and a nonnegative finite law with
inclusion masses $q^{|T|}$, the marked count reaches the degree-$(k+1)$ cutoff with budgets
$qm,qB+(k+1)GL$ with mass at most $4^{-r}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem tail {E ι Ω : Type*} [DecidableEq E] [Fintype Ω] (I : Finset ι) (F : ι → Finset (Finset E))
    (g : ι → E) (a : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) {k : ℕ}
    (uni : ∀ i ∈ I, ∀ S ∈ F i, S.card = k) {L G B m q : ℝ} (hl : 0 ≤ L) (hG : 0 ≤ G)
    (hB : 0 ≤ B) (hm : 0 ≤ m) (hq : 0 ≤ q) (X : Ω → Finset E) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (law : ∀ T : Finset E, (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card)
    (column : ∀ x, (∑ i ∈ I with g i = x, a i) ≤ G)
    (single : ∀ i ∈ I, ∀ T : Finset E, T.card ≤ k →
      ((link (F i) T).card : ℝ) * q ^ (k - T.card) ≤ L)
    (mean : linkMass I F a ∅ * q ^ k ≤ m) (pins : ∀ T : Finset E, T.Nonempty → T.card ≤ k →
      linkMass I F a T * q ^ (k - T.card) ≤ B) (r : ℕ) :
    let W := fun i => attach (g i) (F i)
    (∑ ω, if cutoff (k + 1) r (q * m) (q * B + (k + 1 : ℕ) * G * L) ≤ count I W a (X ω)
      then w ω else 0) ≤ (1 / 4 : ℝ) ^ r := by
  classical
  intro W
  have uniform' (i : ι) (hi : i ∈ I) (S : Finset E) (hs : S ∈ W i) : S.card = k + 1 := by
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hs
    rw [card_insert_of_notMem (mem_filter.mp hu).2,uni i hi U (mem_filter.mp hu).1]
  apply GroupedMoment.tail I W a ha uniform' X w hw hq (by positivity) (by positivity) law
  · have hcard (i : ι) : (W i).card ≤ (F i).card := card_image_le.trans (card_filter_le ..)
    have lower : linkMass I W a ∅ ≤ linkMass I F a ∅ := by
      simp only [linkMass,empty_subset,filter_true]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by exact_mod_cast hcard i) (ha i hi)
    calc
      _ = linkMass I W a ∅ * q ^ k * q := by rw [pow_succ]; ring
      _ ≤ m*q := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right lower (by positivity)).trans mean) hq
      _ = _ := mul_comm ..
  · intro T ht hc
    let d := k + 1 - T.card
    have s (i : ι) (hi : i ∈ I) (hgi : g i ∈ T) : ((link (W i) T).card : ℝ) * q ^ d ≤ L := by
      have he := card_erase_of_mem hgi
      have eq : k - (T.erase (g i)).card = d := by dsimp [d]; have hcard := card_pos.mpr ht; omega
      have hpin : ((link (W i) T).card : ℝ) ≤ (link (F i) (T.erase (g i))).card := by
        exact_mod_cast pin_le (F i) (g i) T
      apply le_trans (mul_le_mul_of_nonneg_right hpin (pow_nonneg hq d))
      rw [← eq]; exact single i hi _ (by omega)
    have y (i : ι) (hgi : g i ∉ T) : (link (W i) T).card ≤ (link (F i) T).card :=
      (pin_le (F i) (g i) T).trans_eq (by rw [erase_eq_of_notMem hgi])
    have all : linkMass I F a T * q ^ d ≤ q * B := by
      by_cases htk : T.card ≤ k
      · have eq : d = k - T.card + 1 := by dsimp [d]; omega
        rw [eq,pow_succ,← mul_assoc,mul_comm q]
        exact mul_le_mul_of_nonneg_right (pins T ht htk) hq
      · have empty (i : ι) (hi : i ∈ I) : link (F i) T = ∅ := eq_empty_iff_forall_notMem.mpr
          fun U h => htk ((card_le_card (mem_filter.mp h).2).trans_eq
            (uni i hi _ (mem_filter.mp h).1))
        have zero : linkMass I F a T = 0 := by
          apply sum_eq_zero
          intro i hi
          change a i * ((link (F i) T).card : ℝ) = 0
          rw [empty i hi,card_empty,Nat.cast_zero,mul_zero]
        rw [zero,zero_mul]; positivity
    have loads : (∑ i ∈ I, if g i ∈ T then a i else 0) ≤ (k + 1 : ℕ) * G := by
      rw [← sum_filter,← sum_fiberwise_eq_sum_filter I T g a]
      refine (sum_le_sum fun x _ => column x).trans ?_
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hG
    calc
      _ ≤ linkMass I F a T * q ^ d + (∑ i ∈ I, if g i ∈ T then a i else 0) * L := by
        simp only [linkMass,sum_mul,← sum_add_distrib]
        apply sum_le_sum
        intro i hi
        change a i * ((link (W i) T).card : ℝ) * q ^ d ≤ _
        by_cases h : g i ∈ T
        · have hv := ha i hi
          rw [ite_eq_left h,mul_assoc]; apply le_add_of_nonneg_of_le (by positivity) ?_
          exact mul_le_mul_of_nonneg_left (s i hi h) (ha i hi)
        · rw [ite_eq_right h,zero_mul,add_zero]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast y i h)
            (ha i hi)) (by positivity)
      _ ≤ _ := add_le_add all (mul_le_mul_of_nonneg_right loads hl)

end ExtraSlot

end FourFiveColouring
