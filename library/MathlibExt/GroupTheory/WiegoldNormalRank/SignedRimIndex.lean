/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.RimSurgery

/-!
# Identifying the primitive-word juncture at a signed rim cut

For a positive winding the extra mark is last, and for a negative winding it is first. At a true
cut the mark can be erased from the rotated word without changing its value. Reversal changes the
index as well as the exponent. This makes the based-word equality used for surgery exact.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod Ribbon

private abbrev wind {X : Type*} (u : List X) (d : ℕ) := (List.replicate d u).flatten

private theorem slide {X : Type*} (a b : List X) (d : ℕ) :
    wind (a ++ b) d ++ a = a ++ wind (b ++ a) d := by
  induction d with
  | zero => simp [wind]
  | succ d ih => simpa only [wind, List.replicate_succ, List.flatten_cons, List.append_assoc]
      using congrArg (fun t ↦ (a ++ b) ++ t) ih

private theorem rotate_wind_one {X : Type*} (u : List X) (d : ℕ) :
    (wind u d).rotate 1 = wind (u.rotate 1) d := by
  cases d with
  | zero => simp [wind]
  | succ d =>
    cases u with
    | nil => simp [wind]
    | cons x u =>
      change (x :: (u ++ wind (x :: u) d)).rotate 1 = wind ((x :: u).rotate 1) (d + 1)
      simpa [wind, List.replicate_succ, List.append_assoc] using
        congrArg (fun t ↦ u ++ t) (slide [x] u d)

private theorem rotate_wind {X : Type*} (u : List X) (d j : ℕ) :
    (wind u d).rotate j = wind (u.rotate j) d := by
  induction j with
  | zero => simp
  | succ j ih => rw [← List.rotate_rotate, ih, rotate_wind_one, List.rotate_rotate]

/-- Index in the positively oriented word that names the start of the rim syllable at `j`.
The sole left mark on a backwards rim accounts for the `j - 1`. -/
@[expose] public def rimIndex (n : ℕ) (k : ℤ) (j : ℕ) : ℕ :=
  if k < 0 then (n - (j - 1) % n) % n else j % n

variable {A : Type*} [Group A]

private theorem rotate_neg (w : List (Syllable A)) (i : ℕ) :
    (reverseSpelling w).rotate i = reverseSpelling (w.rotate (w.length - i % w.length)) := by
  unfold reverseSpelling
  rw [List.rotate_reverse, List.length_map, List.map_rotate]

private theorem strip_last (v : List (Syllable A)) (j : ℕ) (hj : j ≤ v.length) :
    spellingValue ((v ++ [(⟨false, 1⟩ : Syllable A)]).rotate j) = spellingValue (v.rotate j) := by
  rw [List.rotate_eq_drop_append_take (by simp; omega), List.rotate_eq_drop_append_take hj,
    List.drop_append_of_le_length hj, List.take_append_of_le_length hj]
  simp [spellingValue, syllableValue]

private theorem strip_first (v : List (Syllable A)) (j : ℕ) (hj : j ≤ v.length) :
    spellingValue ((⟨false, 1⟩ :: v).rotate (j + 1)) = spellingValue (v.rotate j) := by
  rw [List.rotate_eq_drop_append_take (by simpa using hj), List.rotate_eq_drop_append_take hj]
  simp [spellingValue, syllableValue]

/-- At a true juncture, the based positive-orientation rim word is the *signed* power of a
specific cyclic rotation of the original word. This includes the cut against the padding. -/
public theorem signed_rim_at (w : List (Syllable A)) (k : ℤ) (j : ℕ) (hj : 0 < j)
    (hj' : j < (paddedRim w k).length) : spellingValue ((paddedRim w k).rotate j) =
      spellingValue (w.rotate (rimIndex w.length k j)) ^ k := by
  cases k with
  | ofNat d =>
    have pos : ¬(d : ℤ) < 0 := by omega
    change j < (wind w d ++ [(⟨false, 1⟩ : Syllable A)]).length at hj'
    simp only [List.length_append, List.length_singleton] at hj'
    change spellingValue ((wind w d ++ [(⟨false, 1⟩ : Syllable A)]).rotate j) = _
    rw [strip_last _ _ (by omega), rotate_wind, value_replicate]
    simp [rimIndex, pos, List.rotate_mod]
  | negSucc d =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have neg : Int.negSucc d < 0 := by omega
    simp only [paddedRim, powerSpelling, neg, ite_true, List.length_cons] at hj' ⊢
    change j + 1 < (wind (reverseSpelling w) (d + 1)).length + 1 at hj'
    change spellingValue ((⟨false, 1⟩ :: wind (reverseSpelling w) (d + 1)).rotate (j + 1)) = _
    rw [strip_first _ _ (by omega), rotate_wind, value_replicate, rotate_neg, value_reverse]
    simp [rimIndex, neg, List.rotate_mod, zpow_negSucc]

omit [Group A] in
private theorem phase_get {b c : Bool} {u : List (Syllable A)} (h : Phase b u c)
    (i : Fin u.length) : (u.get i).1 = if i.val % 2 = 0 then b else !b := by
  induction h with
  | nil => exact Fin.elim0 i
  | @cons b c a u h ih =>
    induction i using Fin.cases with
    | zero => simp
    | succ j =>
      change (u.get j).1 = (if (j.val + 1) % 2 = 0 then b else !b)
      rw [ih]
      by_cases he : j.val % 2 = 0
      · simp [he, show (j.val + 1) % 2 ≠ 0 by omega]
      · simp [he, show (j.val + 1) % 2 = 0 by omega]

private theorem index_parity {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) (k : ℤ) (j : ℕ) :
    rimIndex n k j % 2 = if k < 0 then (j - 1) % 2 else j % 2 := by
  have div := Nat.dvd_of_mod_eq_zero he
  by_cases hk : k < 0
  · simp only [rimIndex, hk, ite_true, Nat.mod_mod_of_dvd _ div]
    have bound := Nat.mod_lt (j - 1) hn
    have par := Nat.mod_mod_of_dvd (j - 1) div
    omega
  · simp [rimIndex, hk, Nat.mod_mod_of_dvd _ div]

/-- No matched turn has equal word-juncture indices on a minimum diagram. For a single rim,
the two outgoing colors distinguish the parity of the cuts. For different rims, use the based
power identities at *these* two cuts and the neutral path between the exterior darts. -/
public theorem matched_indices_ne {n : ℕ} (w : List (Syllable A)) (hw : Phase false w false)
    (pw : 0 < w.length) (even : w.length % 2 = 0) (a : A) (k : Fin n → ℤ)
    (st : Fin n → List (Syllable A)) (hn : 0 < n) (hs : ∀ i, 0 < (st i).length)
    (hm : ∀ ds : List (ConjugateFactor (A ∗ A)),
      (ds.map (factorValue (spellingValue w))).prod = inl a → n ≤ ds.length) :
    let ri (i : Fin n) := paddedRim w (k i)
    let s (i : Fin n) := (st i).length
    let r (i : Fin n) := (ri i).length
    let lab := cutLabel (fun i ↦ if i.val = 0 then a⁻¹ else 1) st ri
    ∀ arcs fs, EarLayout lab (cutDarts s r) arcs fs → ∀ x y : RimJunctures r,
      (lab (rimCorner s x)).1 ≠ (lab (rimCorner s y)).1 →
      patchPath (stemBands s r) arcs (borderList s r) (cutDarts s r).formPerm (borderOrder s r) lab
        (exteriorCorner s x) (exteriorCorner s y) →
      rimIndex w.length (k x.1) x.2.val.val ≠ rimIndex w.length (k y.1) y.2.val.val := by
  intro ri s r lab arcs fs layout x y color path eq
  let idx (z : RimJunctures r) := rimIndex w.length (k z.1) z.2.val.val
  by_cases same : x.1 = y.1
  · have parity := congrArg (· % 2) eq
    simp only [index_parity pw even] at parity
    have hx := x.2.property
    have hy := y.2.property
    rw [congrArg k same] at parity
    have par : x.2.val.val % 2 = y.2.val.val % 2 := by
      split at parity <;> omega
    have col (z : RimJunctures r) : (lab (rimCorner s z)).1 =
        (if z.2.val.val % 2 = 0 then false else true) :=
      phase_get (rim_phase hw (k z.1)) z.2.val
    exact color (by rw [col, col, par])
  · have hr (i : Fin n) : 0 < r i := by unfold r ri paddedRim; split <;> simp
    have other (i : Fin n) : ∃ t : ℤ, IsConj (spellingValue w ^ t) (spellingValue (ri i)) :=
      ⟨k i, (rim_value w (k i)) ▸ IsConj.refl _⟩
    have exactWord (z : RimJunctures r) :=
      signed_rim_at w (k z.1) z.2.val.val z.2.property z.2.val.isLt
    have no := no_equal_based_rims (spellingValue w) (spellingValue (w.rotate (idx x))) a
      (spelling_rotate_isConj ..) st ri hn hs hr hm arcs fs layout x y same path other
      (k x.1) (k y.1) (exactWord x)
    exact no ((exactWord y).trans (congrArg (fun t ↦ spellingValue (w.rotate t) ^ k y.1) eq.symm))

end MathlibExt.GroupTheory.WiegoldNormalRank
