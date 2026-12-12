/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Restricted signed fourfold sumsets with unequal first and third gaps

For five strictly increasing positive integers, if no consecutive gap equals twice the
least element and the first and third gaps differ, there are at least 26 restricted signed
sums of four elements. The proof selects thirteen positive sums by cases on collisions,
then counts their negatives as well.

## References

* Mohan, Raj Kumar Mistri, and Ram Krishna Pandey, *Some Direct and Inverse Problems for the
  Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81,
  Lemma 6, pp. 27–29. https://math.colgate.edu/~integers/y81/y81.pdf
-/

namespace MetaMathlibExt

private theorem mem_four_of_indexed_coefficients {a : Fin 5 → ℤ} (ha : Function.Injective a)
    (c : Fin 5 → ℤ) (hc : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1)
    (hcard : ∑ i, |c i| = 4) : (∑ i, c i * a i) ∈ restrictedSignedSumset 4 (orderedFinset a) := by
  classical
  let w x := c (Function.invFun a x)
  have hw (i : Fin 5) : w (a i) = c i := congrArg c (Function.leftInverse_invFun ha i)
  apply (mem_restrictedSignedSumset_iff _ _ _).mpr
  simp only [orderedFinset]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simpa only [hw] using hc i
  · rw [Finset.sum_image (fun i _ j _ h => ha h)]
    change ∑ i : Fin 5, |w (a i)| = (4 : ℤ)
    simpa only [hw] using hcard
  · rw [Finset.sum_image (fun i _ j _ h => ha h)]
    simp only [hw]

private theorem neg_mem_signed {h : ℕ} {A : Finset ℤ} {x : ℤ}
    (hx : x ∈ restrictedSignedSumset h A) : -x ∈ restrictedSignedSumset h A := by
  obtain ⟨c, hc, hcard, hsum⟩ := (mem_restrictedSignedSumset_iff _ _ _).mp hx
  refine (mem_restrictedSignedSumset_iff _ _ _).mpr ⟨fun z => -c z, ?_, ?_, ?_⟩
  · intro z hz
    rcases hc z hz with h | h | h <;> simp [h]
  · simpa only [abs_neg] using hcard
  · simpa only [Finset.sum_neg_distrib, neg_mul] using congrArg Neg.neg hsum

private theorem abs_mem_signed {h : ℕ} {A : Finset ℤ} {x : ℤ}
    (hx : x ∈ restrictedSignedSumset h A) : |x| ∈ restrictedSignedSumset h A := by
  rcases le_or_gt 0 x with hnonneg | hneg
  · rwa [abs_of_nonneg hnonneg]
  · rw [abs_of_neg hneg]
    exact neg_mem_signed hx

private theorem card_ge_of_positive_sums {A : Finset ℤ} (xs : List ℤ)
    (hlen : xs.length = 13) (hd : xs.Nodup) (hp : ∀ x ∈ xs, 0 < x)
    (hm : ∀ x ∈ xs, x ∈ restrictedSignedSumset 4 A) :
    ((restrictedSignedSumset 4 A).card : ℤ) ≥ 26 := by
  let P := xs.toFinset
  have hP : P.card = 13 := by
    simpa only [P, List.toFinset_card_of_nodup hd] using hlen
  have hmem (x : ℤ) (hx : x ∈ P) : x ∈ restrictedSignedSumset 4 A :=
    hm x (List.mem_toFinset.mp hx)
  let N := P.map (Equiv.neg ℤ).toEmbedding
  have hdisjoint : Disjoint P N := by
    refine Finset.disjoint_left.mpr fun x hx hxN => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxN
    have hneg : 0 < -y := hp _ (List.mem_toFinset.mp hx)
    have hpos : 0 < y := hp _ (List.mem_toFinset.mp hy)
    omega
  have hNsub : N ⊆ restrictedSignedSumset 4 A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact neg_mem_signed (hmem y hy)
  have hsub : P ∪ N ⊆ restrictedSignedSumset 4 A := Finset.union_subset hmem hNsub
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisjoint, show N.card = P.card from Finset.card_map _, hP]
    at hcard
  exact_mod_cast hcard

-- Expanded in the arithmetic checks so that each row is a linear form in the five inputs.
private def signedValue (a c : Fin 5 → ℤ) : ℤ :=
  c 0 * a 0 + (c 1 * a 1 + (c 2 * a 2 + (c 3 * a 3 + c 4 * a 4)))

private theorem card_ge_of_coefficients {a : Fin 5 → ℤ} (ha : Function.Injective a)
    (r : Fin 5 → ℤ) (rows : List (Fin 5 → ℤ)) (hlen : rows.length = 12)
    (hvalid : ∀ c ∈ r :: rows, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ ∑ i, |c i| = 4)
    (hd : (|signedValue a r| :: rows.map (signedValue a)).Nodup)
    (hp : ∀ x ∈ |signedValue a r| :: rows.map (signedValue a), 0 < x) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have hmem (c : Fin 5 → ℤ) (hc : c ∈ r :: rows) :
      signedValue a c ∈ restrictedSignedSumset 4 (orderedFinset a) := by
    obtain ⟨hcoeff, hsum⟩ := hvalid c hc
    have heq : (∑ i, c i * a i) = signedValue a c := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rfl
    exact heq ▸ mem_four_of_indexed_coefficients ha c hcoeff hsum
  refine card_ge_of_positive_sums (A := orderedFinset a)
    (|signedValue a r| :: rows.map (signedValue a)) ?_ hd hp ?_
  · simp [hlen]
  · simp only [List.forall_mem_cons, List.forall_mem_map]
    exact ⟨abs_mem_signed (hmem r List.mem_cons_self),
      fun c hc => hmem c (List.mem_cons_of_mem r hc)⟩

set_option maxHeartbeats 1200000 in
-- The seven collision cases check the pairwise inequalities of their respective lists.
attribute [local simp] List.nodup_cons in
/-- **Restricted signed fourfold sumsets when no gap equals twice the least element and the first
and third gaps differ.** Let $a_1 < a_2 < a_3 < a_4 < a_5$ be integers with $a_1 > 0$, let
$A = \{a_1, \ldots, a_5\}$ and let $4^{\wedge}_{\pm} A$ be the restricted signed sumset of $A$. If
none of the four gaps $a_{i+1} - a_i$ ($1 \le i \le 4$) equals $2a_1$ and
$a_4 - a_3 \ne a_2 - a_1$, then $|4^{\wedge}_{\pm} A| \ge 26$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Lemma 6. -/
public theorem card_restrictedSignedSumset_four_ge_of_unequal_outer_gaps
    (a : Fin 5 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hnone : ∀ i : Fin 4, a i.succ - a i.castSucc ≠ 2 * a 0)
    (hneq : a 3 - a 2 ≠ a 1 - a 0) :
    ((restrictedSignedSumset 4 (orderedFinset a)).card : ℤ) ≥ 26 := by
  have ha01 : a 0 < a 1 := ha (by decide)
  have ha12 : a 1 < a 2 := ha (by decide)
  have ha23 : a 2 < a 3 := ha (by decide)
  have ha34 : a 3 < a 4 := ha (by decide)
  have hg12 : a 2 - a 1 ≠ 2 * a 0 := hnone 1
  have hg23 : a 3 - a 2 ≠ 2 * a 0 := hnone 2
  have hg34 : a 4 - a 3 ≠ 2 * a 0 := hnone 3
  -- The row names match Lemma 6. Columns are in the order of the five elements.
  let γ1 : Fin 5 → ℤ := ![-1, 1, 1, -1, 0]
  let x1 : Fin 5 → ℤ := ![-1, 1, -1, 1, 0]
  let x2 : Fin 5 → ℤ := ![1, 1, -1, 1, 0]
  let β1 : Fin 5 → ℤ := ![-1, -1, 1, 1, 0]
  let x3 : Fin 5 → ℤ := ![1, -1, 1, 1, 0]
  let x4 : Fin 5 → ℤ := ![-1, 1, 1, 1, 0]
  let x5 : Fin 5 → ℤ := ![1, 1, 1, 1, 0]
  let z5 : Fin 5 → ℤ := ![-1, 1, 1, 0, 1]
  let x6 : Fin 5 → ℤ := ![1, 1, 1, 0, 1]
  let x7 : Fin 5 → ℤ := ![1, 1, 0, 1, 1]
  let x8 : Fin 5 → ℤ := ![1, 0, 1, 1, 1]
  let x9 : Fin 5 → ℤ := ![0, 1, 1, 1, 1]
  let y5 : Fin 5 → ℤ := ![1, -1, 0, 1, 1]
  let y6 : Fin 5 → ℤ := ![-1, 1, 0, 1, 1]
  let y7 : Fin 5 → ℤ := ![-1, 0, 1, 1, 1]
  let ε1 : Fin 5 → ℤ := ![-1, 0, 1, 1, -1]
  let δ2 : Fin 5 → ℤ := ![-1, 1, -1, 0, 1]
  let z3 : Fin 5 → ℤ := ![1, 1, -1, 0, 1]
  let z4 : Fin 5 → ℤ := ![1, -1, 1, 0, 1]
  have hgpos : 0 < |signedValue a γ1| := by
    apply abs_pos.mpr
    simp [γ1, signedValue]
    omega
  have hglt : |signedValue a γ1| < signedValue a x1 := by
    rw [abs_lt]
    simp [γ1, x1, signedValue]
    omega
  by_cases hCaseB : a 2 = a 1 + a 0
  case' neg =>
    by_cases h65 : signedValue a y6 = signedValue a x5
    case' neg =>
      apply card_ge_of_coefficients ha.injective γ1
        [x1, x2, β1, x3, x4, z5, x5, y6, x6, x7, x8, x9] rfl
    case' pos =>
      by_cases h76 : signedValue a y7 = signedValue a x6
      case' neg =>
        apply card_ge_of_coefficients ha.injective γ1
          [x1, x2, β1, x3, x4, z5, y6, y7, x6, x7, x8, x9] rfl
      case' pos =>
        have heps : 0 < signedValue a ε1 := by
          simp [ε1, y6, x5, y7, x6, signedValue] at h65 h76 ⊢
          omega
        apply card_ge_of_coefficients ha.injective ε1
          [x1, δ2, x2, β1, x3, x4, z5, x5, x6, x7, x8, x9] rfl
        case' hd => rw [abs_of_pos heps]
        case' hp => rw [abs_of_pos heps]
  case' pos =>
    by_cases h76 : signedValue a y7 = signedValue a x6
    case' neg =>
      apply card_ge_of_coefficients ha.injective γ1
        [x1, x2, δ2, z3, z4, z5, x6, y6, x7, y7, x8, x9] rfl
    case' pos =>
      by_cases hyz : signedValue a y5 = signedValue a z5
      case' neg =>
        apply card_ge_of_coefficients ha.injective γ1
          [x1, x2, δ2, z3, z4, z5, y5, y6, x6, x7, x8, x9] rfl
      case' pos =>
        by_cases hxδ : signedValue a x3 = signedValue a δ2
        case' neg =>
          apply card_ge_of_coefficients ha.injective γ1
            [x1, x2, δ2, z3, x3, z4, z5, x6, y6, x7, x8, x9] rfl
        case' pos =>
          -- The collisions force a dilate of {2, 3, 5, 7, 15}; these same rows suffice.
          apply card_ge_of_coefficients ha.injective γ1
            [x1, x2, x3, x4, z3, x5, z4, z5, y6, x6, x7, x8] rfl
  all_goals
    first
    | decide +kernel
    | simp +zetaDelta [signedValue] at *
      omega

end MetaMathlibExt
