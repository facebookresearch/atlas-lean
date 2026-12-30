/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The signed matrix obstruction

Orient each row in the support of `x` by its sign in `x`. Orient columns in the support
of `p` by `p`, and those in the rest of the support of `x` by `x`. The moment equations
rule out such a row supported only on the unit and the `p` columns. This forces the two
supports to be disjoint and leaves just one symmetric three-by-three block up to reordering.
-/

namespace BrauerSuzuki

open Finset

-- A row with no contribution outside the unit and the second triple would force the
-- degree and trace of one member of that triple to coincide.
private lemma singleColumn {d s w a b c : ℚ} (h : d * w = s ^ 2) (h' : a * c = b ^ 2)
    (hr : (2 * a = 1 - d ∧ -2 * b = 1 - s ∧ 2 * c = 1 - w) ∨
      (a = 1 + d ∧ -b = 1 + s ∧ c = 1 + w)) : d = s := by
  suffices (d - s) ^ 2 = 0 from sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  rcases hr with ⟨hd, hs, hw⟩ | ⟨hd, hs, hw⟩
  · have rel : (1 - d) * (1 - w) = (1 - s) ^ 2 := by
      rw [← hd, ← hw, ← hs]
      linear_combination 4 * h'
    linear_combination -d * rel - (1 - d) * h
  · have rel : (1 + d) * (1 + w) = (1 + s) ^ 2 := by
      rw [← hd, ← hw, ← hs]
      linear_combination h'
    linear_combination d * rel - (1 + d) * h

-- Either root forces (a + 1)(c + 1) > 0 and (a + 2)(c + 2) < 0, impossible for integers.
private lemma noIntegralRoot (a u v : ℤ) (hv : v ≠ 0) (hv' : v ≠ -1) (ha : a ≠ u)
    (hu : (u + 3 * v) * (u + 5 * v + 2) = 0)
    (hc : a * (2 * u + 8 * v * (1 + u + 2 * v) - a) = u ^ 2) : False := by
  let c := 2 * u + 8 * v * (1 + u + 2 * v) - a
  have h1 : (a + 1) * (c + 1) = (v + 1) ^ 2 := by
    unfold c
    linear_combination hc + hu
  have h2 : (a + 2) * (c + 2) < 0 := by
    rcases mul_eq_zero.mp hu with h | h
    · have : u = -3 * v := by omega
      subst u
      have hs : (a + 2) * (c + 2) = -7 * v ^ 2 + 4 * v + 4 := by
        unfold c
        linear_combination hc
      have he : v ≠ 1 := by
        rintro rfl
        have hh : (a + 3) ^ 2 = 0 := by linear_combination -hc
        exact ha (by linarith [sq_eq_zero_iff.mp hh])
      rw [hs]
      rcases (show v ≤ -2 ∨ 2 ≤ v by omega) with h' | h' <;> nlinarith
    · have : u = -5 * v - 2 := by omega
      subst u
      have hs : (a + 2) * (c + 2) = -23 * v ^ 2 - 16 * v := by
        unfold c
        linear_combination hc
      rw [hs]
      rcases (show v ≤ -1 ∨ 1 ≤ v by omega) with h' | h' <;> nlinarith
  have hpos : 0 < (a + 1) * (c + 1) := by
    rw [h1]
    exact sq_pos_of_ne_zero (by omega)
  rcases mul_neg_iff.mp h2 with h | h <;> rcases mul_pos_iff.mp hpos with h' | h' <;> omega

-- The first three values belong to the first triple. Each of the last three is the
-- value at the unique nonzero column of the corresponding row on the second triple.
private def Block (l x y z a b r : ℚ) : Prop :=
  x + y + z = l ∧ l * x = 1 - a + x - z ∧ l * y = 1 - b - y + z ∧ l * z = 1 - r - x + y

private lemma positiveBlock {x y z a b r : ℚ} (h : Block 2 x y z a b r) :
    x = -1 - 4 * a - b ∧ y = 1 + a ∧ z = 2 + 3 * a + b ∧ r = -1 - a - b := by
  obtain ⟨h, h₁, h₂, h₃⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma negativeBlock {x y z u v t : ℚ} (h : Block (-2) x y z u v t) :
    x = -1 - v ∧ y = 1 + 4 * v + u ∧ z = -2 - 3 * v - u ∧ t = -1 - u - v := by
  obtain ⟨h, h₁, h₂, h₃⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma noBlocks {x y z a b r X Y Z u v t x' y' z' c d r' : ℚ}
    (hd : Block 2 x y z a b r) (hs : Block (-2) X Y Z u v t) (hw : Block 2 x' y' z' c d r')
    (ha : a * c = u ^ 2) (hb : b * d = v ^ 2) (hr : r * r' = t ^ 2)
    (hx : x * x' = X ^ 2) (hy : y * y' = Y ^ 2) (hz : z * z' = Z ^ 2)
    (hne : a ≠ u) (hdist : X = 0 → Y ≠ 0)
    (hint : ∃ i j k : ℤ, a = i ∧ u = j ∧ v = k) : False := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := positiveBlock hd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := positiveBlock hw
  obtain ⟨rfl, rfl, rfl, rfl⟩ := negativeBlock hs
  -- Eliminate the mixed products, leaving a quadratic in the two integral traces.
  have hA : a + c - 2 * u = 8 * v * (1 + u + 2 * v) := by linear_combination hy - ha
  have hB : 3 * (b + d - 2 * v) = 8 * u * (1 + 2 * u + v) := by
    linear_combination 4 * hr - hx + 12 * ha - 3 * hb
  have hC : 3 * (a + c - 2 * u) - (b + d - 2 * v) = 8 * (v - u) * (1 + u + v) := by
    linear_combination hz - 3 * hr - 6 * ha + 2 * hb
  have hu : (u + 3 * v) * (u + 5 * v + 2) = 0 := by
    linear_combination (3 * hC - 9 * hA + hB) / 8
  have hv : v ≠ 0 := by
    rintro rfl
    apply hne
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination a * hA - ha
  have hv' : v ≠ -1 := by
    rintro rfl
    apply hdist (by norm_num)
    rcases mul_eq_zero.mp hu with h | h <;> linarith
  have hc : c = 2 * u + 8 * v * (1 + u + 2 * v) - a := by linarith only [hA]
  rw [hc] at ha
  obtain ⟨i, j, k, rfl, rfl, rfl⟩ := hint
  exact noIntegralRoot i j k (by exact_mod_cast hv) (by exact_mod_cast hv')
    (by exact_mod_cast hne) (by exact_mod_cast hu) (by exact_mod_cast ha)

variable {I : Type*}

/-- The zero case together with `Int.sq_eq_one_of_sq_le_three`. -/
private lemma smallEntry {a : ℤ} (h : a ^ 2 ≤ 3) : a = 0 ∨ a = 1 ∨ a = -1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  exact Or.inr (sq_eq_one_iff.mp (Int.sq_eq_one_of_sq_le_three h ha))

-- On three columns a row of sum -1 is either a single -1, or a permutation of (1,-1,-1).
-- The latter spends the entire remaining squared norm.
private lemma rowProfile {P : Finset I} (hp : P.card = 3) (B : I → ℤ) {r : ℤ} (hr : 0 ≤ r)
    (hs : ∑ j ∈ P, B j = -1) (hn : (∑ j ∈ P, B j ^ 2) + r ≤ 3) :
    (∃ j ∈ P, ∀ f : I → ℚ, ∑ k ∈ P, (B k : ℚ) * f k = -f j) ∨
      (r = 0 ∧ ∃ j ∈ P, ∀ f : I → ℚ,
        ∑ k ∈ P, (B k : ℚ) * f k = 2 * f j - ∑ k ∈ P, f k) := by
  classical
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp hp
  simp only [sum_insert (show i ∉ ({j, k} : Finset I) by simp [hij, hik]), sum_pair hjk] at hs hn ⊢
  have hi := smallEntry (a := B i) (by linarith [sq_nonneg (B j), sq_nonneg (B k)])
  have hj := smallEntry (a := B j) (by linarith [sq_nonneg (B i), sq_nonneg (B k)])
  have hk := smallEntry (a := B k) (by linarith [sq_nonneg (B i), sq_nonneg (B j)])
  have cases : (B i = -1 ∧ B j = 0 ∧ B k = 0) ∨ (B j = -1 ∧ B i = 0 ∧ B k = 0) ∨
      (B k = -1 ∧ B i = 0 ∧ B j = 0) ∨ (B i = 1 ∧ B j = -1 ∧ B k = -1) ∨
      (B j = 1 ∧ B i = -1 ∧ B k = -1) ∨ (B k = 1 ∧ B i = -1 ∧ B j = -1) := by
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      simp [hi, hj] at hs ⊢ <;> omega
  rcases cases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact .inl ⟨i, by simp, by simp [a, b, c]⟩
  · exact .inl ⟨j, by simp, by simp [a, b, c]⟩
  · exact .inl ⟨k, by simp, by simp [a, b, c]⟩
  all_goals
    right
    norm_num [a, b, c] at hn
    refine ⟨by omega, ?_⟩
  · exact ⟨i, by simp, fun f ↦ by norm_num [a, b, c]; ring⟩
  · exact ⟨j, by simp, fun f ↦ by norm_num [a, b, c]; ring⟩
  · exact ⟨k, by simp, fun f ↦ by norm_num [a, b, c]; ring⟩

section

variable [DecidableEq I]

-- If the two triples meet, orthogonality forces at least two common columns. This
-- leaves at most one column for three nonzero entries whose sum would have to vanish.
private lemma disjointRows {X P : Finset I} (hx : X.card = 3) (A : I → I → ℤ) (q : I → ℤ)
    (hq : ∀ i, q i ≠ 0 ↔ i ∈ P ∩ X) (hs : ∑ i ∈ P ∩ X, q i = 0)
    (hne : ∀ i ∈ X, ∃ j ∈ X \ P, A i j ≠ 0)
    (hc : ∀ j ∈ X \ P, ∑ i ∈ X, A i j = 0)
    (hn : ∀ i ∈ X, ∑ j ∈ X \ P, A i j ^ 2 ≤ 3) : X \ P = X := by
  have hR : 1 < (X \ P).card := by
    by_contra! hsmall
    obtain ⟨a, b, c, hab, hac, hbc, hX⟩ := card_eq_three.mp hx
    obtain ⟨j, hj, _⟩ := hne a (by simp [hX])
    have entry (i : I) (hi : i ∈ X) : A i j = 1 ∨ A i j = -1 := by
      obtain ⟨k, hk, h⟩ := hne i hi
      obtain rfl := card_le_one.mp hsmall k hk j hj
      exact sq_eq_one_iff.mp (Int.sq_eq_one_of_sq_le_three
        ((single_le_sum (fun l _ ↦ sq_nonneg (A i l)) hk).trans (hn i hi)) h)
    have ha := entry a (by simp [hX])
    have hb := entry b (by simp [hX])
    have hd := entry c (by simp [hX])
    have h := hc j hj
    rw [hX, sum_insert (by simp [hab, hac]), sum_pair hbc] at h
    omega
  have hcard : (P ∩ X).card ≠ 1 := by
    intro h
    obtain ⟨i, hi⟩ := card_eq_one.mp h
    exact (hq i).mpr (by simp [hi]) (by simpa [hi] using hs)
  rw [card_sdiff] at hR
  apply eq_of_subset_of_card_le sdiff_subset
  rw [card_sdiff]
  omega

-- A nonzero, zero-sum row has entries 1, -1, 0 in some order. Symmetry then
-- puts these same three values on the diagonal, which fixes all the other entries.
private lemma orderRows {X : Finset I} (hx : X.card = 3) (A : I → I → ℤ)
    (hsymm : ∀ i j, A i j = A j i) (hs : ∀ i ∈ X, ∑ j ∈ X, A i j = 0)
    (hn : ∀ i ∈ X, ∑ j ∈ X, A i j ^ 2 ≤ 3) (hne : ∀ i ∈ X, ∃ j ∈ X, A i j ≠ 0) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ X = {i, j, k} ∧
      A i i = 1 ∧ A j j = -1 ∧ A k k = 0 ∧ A i j = 0 ∧ A i k = -1 ∧ A j k = 1 := by
  obtain ⟨a, b, c, hab, hac, hbc, hX⟩ := card_eq_three.mp hx
  have row (i : I) (hi : i ∈ X) : A i a + (A i b + A i c) = 0 ∧
      (A i a = 1 ∨ A i b = 1 ∨ A i c = 1) ∧ (A i a = -1 ∨ A i b = -1 ∨ A i c = -1) := by
    have h := hs i hi
    rw [hX, sum_insert (by simp [hab, hac]), sum_pair hbc] at h
    have hsmall (j : I) (hj : j ∈ X) := smallEntry
      ((single_le_sum (fun l _ ↦ sq_nonneg (A i l)) hj).trans (hn i hi))
    have ha := hsmall a (by simp [hX])
    have hb := hsmall b (by simp [hX])
    have hc := hsmall c (by simp [hX])
    have h' := hne i hi
    simp [hX] at h'
    omega
  have ha := row a (by simp [hX])
  have hb := row b (by simp [hX])
  have hc := row c (by simp [hX])
  rw [hsymm b a] at hb
  rw [hsymm c a, hsymm c b] at hc
  have diag : (∃ i ∈ X, A i i = 1) ∧ (∃ j ∈ X, A j j = -1) ∧ (∃ k ∈ X, A k k = 0) := by
    simp [hX]
    omega
  obtain ⟨⟨i, hi, hii⟩, ⟨j, hj, hjj⟩, ⟨k, hk, hkk⟩⟩ := diag
  have hij : i ≠ j := by rintro rfl; omega
  have hik : i ≠ k := by rintro rfl; omega
  have hjk : j ≠ k := by rintro rfl; omega
  have hset : X = {i, j, k} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp [insert_subset_iff, hi, hj, hk]
    simp [hx, hij, hik, hjk]
  have hi' := hs i hi
  have hj' := hs j hj
  have hk' := hs k hk
  rw [hset, sum_insert (by simp [hij, hik]), sum_pair hjk] at hi' hj' hk'
  rw [hsymm j i] at hj'
  rw [hsymm k i, hsymm k j] at hk'
  exact ⟨i, j, k, hij, hik, hjk, hset, hii, hjj, hkk, by omega, by omega, by omega⟩

-- In the overlap we use the sign of the second triple, never both signs at once.
private def SignedEquations (X P : Finset I) (A B : I → I → ℤ) (l : ℚ) (u v : I → ℚ) : Prop :=
  (∑ i ∈ X, u i) = l ∧ (∑ j ∈ P, v j) = -1 ∧ ∀ i ∈ X,
    l * u i = 1 + (∑ j ∈ P, (B i j : ℚ) * v j) + ∑ j ∈ X \ P, (A i j : ℚ) * u j

private lemma matchRow {X P : Finset I} (hp : P.card = 3) {A B : I → I → ℤ}
    {D S W d s w : I → ℚ} (hd : SignedEquations X P A B 2 D d)
    (hs : SignedEquations X P A B (-2) S s) (hw : SignedEquations X P A B 2 W w)
    (hne : ∀ j ∈ P, d j ≠ s j) (hm : ∀ j ∈ P, d j * w j = s j ^ 2)
    {i : I} (hi : i ∈ X) (hi' : D i * W i = S i ^ 2) (hb : ∑ j ∈ P, B i j = -1)
    (hn : (∑ j ∈ P, B i j ^ 2) + ∑ j ∈ X \ P, A i j ^ 2 ≤ 3) :
    (∃ j ∈ X \ P, A i j ≠ 0) ∧
      ∃ j ∈ P, ∀ f : I → ℚ, ∑ k ∈ P, (B i k : ℚ) * f k = -f j := by
  have hd' := hd.2.2 i hi
  have hs' := hs.2.2 i hi
  have hw' := hw.2.2 i hi
  have vanish (h : ∀ j ∈ X \ P, A i j = 0) (u : I → ℚ) :
      ∑ j ∈ X \ P, (A i j : ℚ) * u j = 0 := sum_eq_zero fun j hj ↦ by simp [h j hj]
  rcases rowProfile hp (B i) (sum_nonneg fun j _ ↦ sq_nonneg (A i j)) hb hn with
    ⟨j, hj, h⟩ | ⟨hr, j, hj, h⟩
  · refine ⟨?_, j, hj, h⟩
    by_contra! hz
    rw [vanish hz, h, add_zero, ← sub_eq_add_neg] at hd' hs' hw'
    exact hne j hj (singleColumn (hm j hj) hi' (.inl ⟨hd', hs', hw'⟩))
  · have hz (k : I) (hk : k ∈ X \ P) : A i k = 0 :=
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (A i l)).mp hr k hk)
    rw [vanish hz, h, hd.2.1] at hd'
    rw [vanish hz, h, hs.2.1] at hs'
    rw [vanish hz, h, hw.2.1] at hw'
    exact (hne j hj (singleColumn (hm j hj) hi'
      (.inr ⟨by linarith only [hd'], by linarith only [hs'], by linarith only [hw']⟩))).elim

end

/-- On a finite index set with distinguished index `e`, there is no symmetric integral matrix
`M` of squared row norms at most four satisfying all of the following conditions.

* The vectors `x` and `p` are orthogonal, vanish at `e`, and each have exactly three nonzero
  entries, all `±1`. Column `e` is `x`, `M x` is three times the unit vector at `e` minus `p`,
  and `M p = -x`. Each row indexed by the support of `x` vanishes outside `e` and the two
  supports.
* The rational vectors `d, s, w` take value one at `e` and have eigenvalues `2, -2, 2`,
  respectively. Their dot products with `x` are `2, -2, 2` and with `p` are all `-1`.
* The entries of `d` and `s` are integral and differ off `e`. Pointwise `d * w = s²`, and
  the ratios `s i / d i` are pairwise distinct on the support of `x`. -/
public theorem no_signed_matrix {I : Type*} [Fintype I] [DecidableEq I] (e : I)
    (x p : I → ℤ) (M : I → I → ℤ) (d s w : I → ℚ)
    (hxe : x e = 0) (hpe : p e = 0)
    (hx : (univ.filter (fun i => x i ≠ 0)).card = 3)
    (hp : (univ.filter (fun i => p i ≠ 0)).card = 3)
    (hxsign : ∀ i, x i ≠ 0 → x i = 1 ∨ x i = -1)
    (hpsign : ∀ i, p i ≠ 0 → p i = 1 ∨ p i = -1)
    (hxp : ∑ i, x i * p i = 0)
    (hsymm : ∀ i j, M i j = M j i)
    (hnorm : ∀ i, ∑ j, M i j ^ 2 ≤ 4)
    (he : ∀ i, M i e = x i)
    (hmx : ∀ i, ∑ j, M i j * x j = (if i = e then 3 else 0) - p i)
    (hmp : ∀ i, ∑ j, M i j * p j = -x i)
    (hclosed : ∀ i j, x i ≠ 0 → j ≠ e → x j = 0 → p j = 0 → M i j = 0)
    (hint : ∀ i, ∃ a b : ℤ, d i = (a : ℚ) ∧ s i = (b : ℚ))
    (hds : ∀ i, i ≠ e → d i ≠ s i)
    (hdw : ∀ i, d i * w i = s i ^ 2)
    (hdist : ∀ i j, x i ≠ 0 → x j ≠ 0 → i ≠ j → s i / d i ≠ s j / d j)
    (hunit : d e = 1 ∧ s e = 1 ∧ w e = 1)
    (hxd : ∑ i, (x i : ℚ) * d i = 2) (hxs : ∑ i, (x i : ℚ) * s i = -2)
    (hxw : ∑ i, (x i : ℚ) * w i = 2)
    (hpd : ∑ i, (p i : ℚ) * d i = -1) (hps : ∑ i, (p i : ℚ) * s i = -1)
    (hpw : ∑ i, (p i : ℚ) * w i = -1)
    (hmd : ∀ i, ∑ j, (M i j : ℚ) * d j = 2 * d i)
    (hms : ∀ i, ∑ j, (M i j : ℚ) * s j = -2 * s i)
    (hmw : ∀ i, ∑ j, (M i j : ℚ) * w j = 2 * w i) : False := by
  let X := univ.filter (fun i ↦ x i ≠ 0)
  let P := univ.filter (fun i ↦ p i ≠ 0)
  let A (i j : I) := x i * M i j * x j
  let B (i j : I) := x i * M i j * p j
  let U (f : I → ℚ) (i : I) := (x i : ℚ) * f i
  let V (f : I → ℚ) (i : I) := (p i : ℚ) * f i
  have mx (i : I) : i ∈ X ↔ x i ≠ 0 := by simp [X]
  have mp (i : I) : i ∈ P ↔ p i ≠ 0 := by simp [P]
  have x2 (i : I) (hi : i ∈ X) : x i ^ 2 = 1 := sq_eq_one_iff.mpr (hxsign i ((mx i).mp hi))
  have p2 (i : I) (hi : i ∈ P) : p i ^ 2 = 1 := sq_eq_one_iff.mpr (hpsign i ((mp i).mp hi))
  have hA (i j : I) : A i j = A j i := by unfold A; rw [hsymm i j]; ring
  have splitRow {T : Type} [AddCommMonoid T] (i : I) (hi : i ∈ X)
      (F : I → T) (hF : ∀ j, M i j = 0 → F j = 0) :
      ∑ j, F j = F e + ((∑ j ∈ P, F j) + ∑ j ∈ X \ P, F j) := by
    have he' : e ∉ P ∪ (X \ P) := by simp [P, X, hpe, hxe]
    rw [← sum_union disjoint_sdiff, ← sum_insert he']
    symm
    refine sum_subset (subset_univ _) fun j _ hj ↦ hF j ?_
    rw [union_sdiff_self_eq_union] at hj
    simp only [mem_insert, mem_union, mx, mp, ne_eq, not_or, not_not] at hj
    exact hclosed i j ((mx i).mp hi) hj.1 hj.2.2 hj.2.1
  have norm (i : I) (hi : i ∈ X) :
      (∑ j ∈ P, B i j ^ 2) + ∑ j ∈ X \ P, A i j ^ 2 ≤ 3 := by
    have h := hnorm i
    rw [splitRow i hi _ (by intro j hj; simp [hj]), he, x2 i hi] at h
    have hB : ∑ j ∈ P, B i j ^ 2 = ∑ j ∈ P, M i j ^ 2 := by
      refine sum_congr rfl fun j hj ↦ ?_
      simp [B, mul_pow, x2 i hi, p2 j hj]
    have hX : ∑ j ∈ X \ P, A i j ^ 2 = ∑ j ∈ X \ P, M i j ^ 2 := by
      refine sum_congr rfl fun j hj ↦ ?_
      simp [A, mul_pow, x2 i hi, x2 j (mem_sdiff.mp hj).1]
    rw [hB, hX]
    omega
  have bsum (i : I) (hi : i ∈ X) : ∑ j ∈ P, B i j = -1 := by
    have h : ∑ j ∈ P, M i j * p j = -x i := by
      rw [← hmp]
      exact sum_subset (subset_univ _) fun j _ hj ↦ by simp [not_not.mp (mt (mp j).mpr hj)]
    simp only [B, mul_assoc, ← mul_sum, h, mul_neg, ← sq, x2 i hi]
  have asum (i : I) (hi : i ∈ X \ P) : ∑ j ∈ X, A i j = 0 := by
    obtain ⟨hiX, hiP⟩ := mem_sdiff.mp hi
    have hie : i ≠ e := fun h ↦ (mx i).mp hiX (h ▸ hxe)
    have h : ∑ j ∈ X, M i j * x j = ∑ j, M i j * x j :=
      sum_subset (subset_univ _) fun j _ hj ↦ by simp [not_not.mp (mt (mx j).mpr hj)]
    simp only [A, mul_assoc, ← mul_sum, h, hmx, ite_eq_right hie, not_not.mp (mt (mp i).mpr hiP),
      sub_zero, mul_zero]
  -- Change signs in both the coefficient and the value at each column.
  have eigen (l : ℚ) (f : I → ℚ) (hf : f e = 1) (hX : ∑ i, U f i = l)
      (hP : ∑ j, V f j = -1) (hM : ∀ i, ∑ j, (M i j : ℚ) * f j = l * f i) :
      SignedEquations X P A B l (U f) (V f) := by
    refine ⟨?_, ?_, fun i hi ↦ ?_⟩
    · rw [← hX]
      exact sum_subset (subset_univ _) fun j _ hj ↦ by simp [U, not_not.mp (mt (mx j).mpr hj)]
    · rw [← hP]
      exact sum_subset (subset_univ _) fun j _ hj ↦ by simp [V, not_not.mp (mt (mp j).mpr hj)]
    have entry (j : I) (q : ℤ) (h : q ^ 2 = 1) :
        (x i : ℚ) * ((M i j : ℚ) * f j) = ((x i * M i j * q : ℤ) : ℚ) * (q * f j) := by
      rcases sq_eq_one_iff.mp h with rfl | rfl <;> simp [mul_assoc]
    change l * ((x i : ℚ) * f i) = _
    rw [mul_left_comm, ← hM i, mul_sum, splitRow i hi _ (by intro j hj; simp [hj]),
      he, hf, mul_one, ← sq, ← Int.cast_pow, x2 i hi, Int.cast_one, add_assoc]
    refine congrArg (1 + ·) (congrArg₂ (· + ·) ?_ ?_)
    · exact sum_congr rfl fun j hj ↦ entry j (p j) (p2 j hj)
    · exact sum_congr rfl fun j hj ↦ entry j (x j) (x2 j (mem_sdiff.mp hj).1)
  have hd := eigen 2 d hunit.1 hxd hpd hmd
  have hs := eigen (-2) s hunit.2.1 hxs hps hms
  have hw := eigen 2 w hunit.2.2 hxw hpw hmw
  have moment (i : I) (q : ℚ) : q * d i * (q * w i) = (q * s i) ^ 2 := by
    rw [mul_mul_mul_comm, hdw, mul_pow, sq q]
  have different (j : I) (hj : j ∈ P) : V d j ≠ V s j := by
    have hj' := (mp j).mp hj
    exact fun h ↦ hds j (fun hje ↦ hj' (hje ▸ hpe)) (mul_left_cancel₀ (Int.cast_ne_zero.mpr hj') h)
  have matching (i : I) (hi : i ∈ X) := matchRow (P := P) hp hd hs hw different
    (fun j _ ↦ moment j (p j)) hi (moment i (x i)) (bsum i hi) (norm i hi)
  have outside (i : I) (hi : i ∈ X) := (matching i hi).1
  have bound (i : I) (hi : i ∈ X) : ∑ j ∈ X \ P, A i j ^ 2 ≤ 3 :=
    (le_add_of_nonneg_left (sum_nonneg fun j _ ↦ sq_nonneg (B i j))).trans (norm i hi)
  have orth : ∑ i ∈ P ∩ X, x i * p i = 0 := by
    rw [← hxp]
    refine sum_subset (subset_univ _) fun j _ hj ↦ ?_
    by_contra! h
    exact hj (mem_inter.mpr ⟨(mp j).mpr (mul_ne_zero_iff.mp h).2,
      (mx j).mpr (mul_ne_zero_iff.mp h).1⟩)
  have cols (j : I) (hj : j ∈ X \ P) : ∑ i ∈ X, A i j = 0 := by
    rw [← asum j hj]
    exact sum_congr rfl fun i _ ↦ hA i j
  have hR := disjointRows (X := X) (P := P) hx A (fun i ↦ x i * p i)
    (fun i ↦ by simp [mx, mp, and_comm]) orth outside cols bound
  rw [hR] at asum outside bound
  obtain ⟨i, j, k, hij, hik, hjk, hset, hii, hjj, hkk, hij', hik', hjk'⟩ :=
    orderRows (X := X) hx A hA asum bound outside
  have hi : i ∈ X := by simp [hset]
  have hj : j ∈ X := by simp [hset]
  have hk : k ∈ X := by simp [hset]
  obtain ⟨a, ha, hia⟩ := (matching i hi).2
  obtain ⟨b, _, hjb⟩ := (matching j hj).2
  obtain ⟨c, _, hkc⟩ := (matching k hk).2
  have block {l : ℚ} {u v : I → ℚ} (h : SignedEquations X P A B l u v) :
      Block l (u i) (u j) (u k) (v a) (v b) (v c) := by
    have hx' := h.1
    have hi' := h.2.2 i hi
    have hj' := h.2.2 j hj
    have hk' := h.2.2 k hk
    rw [hia, hR] at hi'
    rw [hjb, hR] at hj'
    rw [hkc, hR] at hk'
    rw [hset, sum_insert (by simp [hij, hik]), sum_pair hjk] at hx' hi' hj' hk'
    rw [hA j i] at hj'
    rw [hA k i, hA k j] at hk'
    norm_num [hii, hjj, hkk, hij', hik', hjk'] at hi' hj' hk'
    exact ⟨by linarith only [hx'], by linarith only [hi'], by linarith only [hj'],
      by linarith only [hk']⟩
  refine noBlocks (block hd) (block hs) (block hw) (moment a (p a)) (moment b (p b))
    (moment c (p c)) (moment i (x i)) (moment j (x j)) (moment k (x k)) (different a ha) ?_ ?_
  · intro h₁ h₂
    apply hdist i j ((mx i).mp hi) ((mx j).mp hj) hij
    have si := (mul_eq_zero.mp h₁).resolve_left (Int.cast_ne_zero.mpr ((mx i).mp hi))
    have sj := (mul_eq_zero.mp h₂).resolve_left (Int.cast_ne_zero.mpr ((mx j).mp hj))
    rw [si, sj, zero_div, zero_div]
  · obtain ⟨m, n, hm, hn⟩ := hint a
    obtain ⟨_, t, _, ht⟩ := hint b
    exact ⟨p a * m, p a * n, p b * t, by simp [V, hm], by simp [V, hn], by simp [V, ht]⟩

end BrauerSuzuki
