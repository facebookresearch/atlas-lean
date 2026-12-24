/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircularConsecutiveSetsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort

/-!
# CIRCULAR CONSECUTIVE SETS belongs to NP

The certificate gives a word and, for each input set, a decomposition of the doubled word
into a prefix, a block and a suffix. A fourth list in each row witnesses that the block and
the input set are permutations: it is strictly increasing, has their common length and is
contained in both. Comparing it with its shift by one, with the alphabet size appended as a
sentinel, checks strict increase and the alphabet bound together.

The length bound in the input is binary. If it permits the concatenation of the input sets,
that concatenation already works; otherwise any solution is shorter. Thus even including all
the decompositions costs only polynomially many bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Row := List ℕ × List ℕ × List ℕ × List ℕ
private abbrev Certificate := List ℕ × List Row

private def RowOK (s : ℕ) (w S : List ℕ) (r : Row) : Prop :=
  r.1 ++ r.2.1 ++ r.2.2.1 = w ++ w ∧ (r.2.2.2 ++ [s]).Pairwise (· < ·) ∧
    r.2.2.2.Perm S ∧ r.2.2.2.Perm r.2.1

private def Valid (i : CircularConsecutiveSetsInstance) (c : Certificate) : Prop :=
  0 < i.2.2 ∧ c.1.length ≤ i.2.2 ∧ (∀ x ∈ c.1, x < i.1) ∧
    List.Forall₂ (RowOK i.1 c.1) i.2.1 c.2

private theorem sound {s k : ℕ} {sets : List (List ℕ)} {w : List ℕ} {rs : List Row}
    (h : Valid (s, sets, k) (w, rs)) :
    WellFormed (s, sets, k) ∧ CircularConsecutiveSetsFeasible (s, sets, k) := by
  obtain ⟨hk, hl, hw, hr⟩ := h
  have each (S) (hS : S ∈ sets) : ∃ r, RowOK s w S r := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hS
    exact ⟨_, (List.forall₂_iff_get.mp hr).2 j hj (hr.length_eq ▸ hj)⟩
  refine ⟨⟨?_, hk⟩, w, hl, hw, ?_⟩
  · intro S hS
    obtain ⟨r, -, ht, hp, -⟩ := each S hS
    obtain ⟨hd, -, hb⟩ := List.pairwise_append.mp ht
    exact ⟨hp.nodup hd.nodup, fun x hx => hb x (hp.mem_iff.mpr hx) s (by simp)⟩
  · intro S hS
    obtain ⟨r, he, -, hp, hb⟩ := each S hS
    exact ⟨r.2.1, ⟨r.1, r.2.2.1, he⟩, hb.symm.trans hp⟩

private theorem short_word {s k : ℕ} {sets : List (List ℕ)}
    (hw : WellFormed (s, sets, k)) (hf : CircularConsecutiveSetsFeasible (s, sets, k)) :
    ∃ w : List ℕ, w.length ≤ sets.flatten.length ∧ w.length ≤ k ∧ (∀ x ∈ w, x < s) ∧
      ∀ S ∈ sets, ∃ b : List ℕ, b <:+: w ++ w ∧ b.Perm S := by
  by_cases h : sets.flatten.length ≤ k
  · refine ⟨sets.flatten, le_rfl, h, ?_, ?_⟩
    · intro x hx
      obtain ⟨S, hS, hx⟩ := List.mem_flatten.mp hx
      exact (hw.1 S hS).2 x hx
    · intro S hS
      obtain ⟨p, q, e⟩ := List.mem_iff_append.mp hS
      have hin : [S] <:+: sets := ⟨p, q, by simp [e]⟩
      have hb : S <:+: sets.flatten := by simpa using hin.flatten
      exact ⟨S, hb.trans List.infix_append_left, .refl _⟩
  · obtain ⟨w, hl, ha, hb⟩ := hf
    exact ⟨w, hl.trans (le_of_not_ge h), hl, ha, hb⟩

private theorem make_rows {s : ℕ} {sets : List (List ℕ)} {w : List ℕ}
    (hs : ∀ S ∈ sets, S.Nodup ∧ ∀ x ∈ S, x < s)
    (hb : ∀ S ∈ sets, ∃ b : List ℕ, b <:+: w ++ w ∧ b.Perm S) :
    ∃ rs, List.Forall₂ (RowOK s w) sets rs := by
  induction sets with
  | nil => exact ⟨[], .nil⟩
  | cons S sets ih =>
    obtain ⟨rs, hr⟩ := ih (fun a ha => hs a (by simp [ha])) (fun a ha => hb a (by simp [ha]))
    obtain ⟨b, ⟨p, q, he⟩, hp⟩ := hb S (by simp)
    obtain ⟨hd, ha⟩ := hs S (by simp)
    let t := S.mergeSort (· ≤ ·)
    have ht : t.Perm S := List.mergeSort_perm _ _
    refine ⟨(p, b, q, t) :: rs, .cons ⟨he, ?_, ht, ht.trans hp.symm⟩ hr⟩
    apply List.pairwise_append.mpr
    refine ⟨(List.sortedLE_mergeSort.sortedLT_of_nodup (ht.symm.nodup hd)).pairwise,
      by simp, ?_⟩
    intro a h b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ha a (ht.mem_iff.mp h)

/-! ### Comparing decoded lists without assuming canonical inputs -/

private theorem join_words {x y : List Bool} {u v : List ℕ}
    (hx : bitDecode x = some u) (hy : bitDecode y = some v) :
    bitDecode (x ++ y) = some (u ++ v) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some u at hx
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some v at hy
  obtain ⟨a, ha, hu⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨b, hb, hv⟩ := Option.bind_eq_some_iff.mp hy
  change (undelimitBlocks (x ++ y)).bind (List.mapM bitDecode) = _
  rw [blocks_decode_sound ha, blocks_decode_sound hb, ← List.flatten_append, ← List.map_append,
    undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hu, hv]
  rfl

private theorem rest_word {x : List Bool} {u : List ℕ} (hx : bitDecode x = some u) :
    bitDecode (afterFrame x) = some u.tail := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some u at hx
  obtain ⟨a, ha, hu⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound ha]
  cases a with
  | nil => cases hu; rfl
  | cons b a =>
    rw [List.map_cons, List.flatten_cons, afterFrame_delimit]
    change (undelimitBlocks (a.map delimit).flatten).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    have hrel := List.mapM_eq_some_iff_forall₂.mp hu
    obtain ⟨_, _, _, htail, rfl⟩ := List.forall₂_cons_left_iff.mp hrel
    exact List.mapM_eq_some_iff_forall₂.mpr htail

private theorem parallel_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y c : List Bool} {as : List α} {bs : List β} {P : List Bool → List Bool → List Bool → Bool}
    (R : α → β → Prop) (hx : bitDecode x = some as) (hy : bitDecode y = some bs)
    (h : ∀ p q a b, bitDecode p = some a → bitDecode q = some b → (P c p q = true ↔ R a b)) :
    all2 P c x y = true ↔ List.Forall₂ R as bs := by
  classical
  rw [all2_decode hx hy (Q := fun a b => decide (R a b)) (fun p q a b hp hq =>
    Bool.eq_iff_iff.mpr (by simpa using h p q a b hp hq))]
  simp [List.forall₂_iff_zip, List.all_eq_true, Prod.forall]

-- Walking `t` and `u` in lockstep checks the lengths. At each step search *all* of `u`
-- for the current entry of `t`, not just the entry at the corresponding position.
private def cover (t u : List Bool) : Bool :=
  all2 (fun xs a _ => anyF (fun i j => decide (decodeNat i = decodeNat j)) a xs) u t u

private theorem cover_iff {t u : List Bool} {T U : List ℕ}
    (ht : bitDecode t = some T) (hu : bitDecode u = some U) (hd : T.Nodup) :
    cover t u = true ↔ T.Perm U := by
  unfold cover
  rw [parallel_iff (fun a _ => a ∈ U) ht hu ?_, List.forall₂_iff_get]
  · constructor
    · rintro ⟨hl, h⟩
      refine (hd.subperm ?_).perm_of_length_le hl.ge
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact h i hi (hl ▸ hi)
    · intro hp
      exact ⟨hp.length_eq, fun _ _ _ => hp.mem_iff.mp (List.get_mem _ _)⟩
  · intro p q a b hp _
    have ep : decodeNat p = a := Option.some.inj hp
    rw [anyF_decode hu (Q := fun j => decide (a = j)) (fun z j hz => by
      have ej : decodeNat z = j := Option.some.inj hz
      simp only [ep, ej])]
    simp

private def rising (n t : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] t (afterFrame (t ++ delimit n))

private theorem rising_iff {n t : List Bool} {s : ℕ} {T : List ℕ}
    (hn : bitDecode n = some s) (ht : bitDecode t = some T) :
    rising n t = true ↔ (T ++ [s]).Pairwise (· < ·) := by
  have h : bitDecode (delimit n) = some [s] := by
    change (undelimitBlocks (delimit n)).bind (List.mapM bitDecode) = _
    have e := undelimitBlocks_flatten_delimit [n]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at e
    rw [e, Option.bind_some, List.mapM_cons, hn]
    rfl
  unfold rising
  rw [← List.isChain_iff_pairwise, List.isChain_iff_forall₂, List.dropLast_concat]
  apply parallel_iff _ ht (rest_word (join_words ht h))
  intro p q a b hp hq
  have ea : decodeNat p = a := Option.some.inj hp
  have eb : decodeNat q = b := Option.some.inj hq
  simp [ea, eb]

/-! ### The verifier on raw bit strings -/

private def checkRow (ctx S r : List Bool) : Bool :=
  let w := afterFrame ctx
  let b := firstFrame (afterFrame r)
  let q := firstFrame (afterFrame (afterFrame r))
  let t := afterFrame (afterFrame (afterFrame r))
  all2 (fun _ a d => decide (decodeNat a = decodeNat d)) [] (firstFrame r ++ b ++ q) (w ++ w) &&
    rising (firstFrame ctx) t && cover t S && cover t b

private def verify (z : List Bool × List Bool) : Bool :=
  let n := firstFrame z.1
  let k := afterFrame (afterFrame z.1)
  let w := firstFrame z.2
  (bitDecode (α := CircularConsecutiveSetsInstance) z.1).isSome &&
    (bitDecode (α := Certificate) z.2).isSome && decide (decodeNat [] < decodeNat k) &&
    !frameLt k w && allF (fun a x => decide (decodeNat x < decodeNat a)) n w &&
    all2 checkRow (delimit n ++ w) (firstFrame (afterFrame z.1)) (afterFrame z.2)

private theorem checkRow_iff {n w u r : List Bool} {s : ℕ} {W S : List ℕ} {R : Row}
    (hn : bitDecode n = some s) (hw : bitDecode w = some W) (hu : bitDecode u = some S)
    (hr : bitDecode r = some R) : checkRow (delimit n ++ w) u r = true ↔ RowOK s W S R := by
  obtain ⟨p, b, q, t⟩ := R
  obtain ⟨hp, hr⟩ := decode_pair_fields hr
  obtain ⟨hb, hr⟩ := decode_pair_fields hr
  obtain ⟨hq, ht⟩ := decode_pair_fields hr
  simp only [checkRow, afterFrame_delimit, firstFrame_delimit, Bool.and_eq_true, and_assoc,
    RowOK, rising_iff hn ht]
  rw [parallel_iff Eq (join_words (join_words hp hb) hq) (join_words hw hw) ?_,
    List.forall₂_eq_eq_eq]
  · refine and_congr_right fun _ => and_congr_right fun h => ?_
    have hd := (List.pairwise_append.mp h).1.nodup
    rw [cover_iff ht hu hd, cover_iff ht hb hd]
  · intro x y a d hx hy
    have ex : decodeNat x = a := Option.some.inj hx
    have ey : decodeNat y = d := Option.some.inj hy
    simp [ex, ey]

private theorem verify_iff {x y : List Bool} {i : CircularConsecutiveSetsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hy : bitDecode y = some c) :
    verify (x, y) = true ↔ Valid i c := by
  obtain ⟨s, sets, k⟩ := i
  obtain ⟨w, rows⟩ := c
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨hs, hk⟩ := decode_pair_fields hrest
  obtain ⟨hw, hr⟩ := decode_pair_fields hy
  have ek : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  have en : decodeNat (firstFrame x) = s := Option.some.inj hn
  simp only [verify, hx, hy, Option.isSome_some, Bool.true_and, Bool.and_eq_true, and_assoc,
    frameLt_decode hw, ek, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, Valid]
  rw [parallel_iff (RowOK s w) hs hr (fun _ _ _ _ hu ht => checkRow_iff hn hw hu ht),
    allF_decode hw (Q := fun a => decide (a < s)) (fun p a hp => by
      have ep : decodeNat p = a := Option.some.inj hp
      simp only [ep, en])]
  simp [List.all_eq_true, show decodeNat [] = 0 from rfl]

private theorem polyCover {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => cover (f x) (g x) :=
  polyAll2 (P := fun xs a _ => anyF (fun i j => decide (decodeNat i = decodeNat j)) a xs)
    (polyAnyF (P := fun i j => decide (decodeNat i = decodeNat j))
      (polyNatEq polyFirstFrame polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)
      polyFirstFrame) hg hf hg

private theorem polyRow : IsPolyTime fun x => checkRow (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have r := a.comp a
  have w := f.comp a
  have b := (r.comp a).comp f
  have q := ((r.comp a).comp a).comp f
  have t := ((r.comp a).comp a).comp a
  have he := polyAll2 (P := fun _ x y => decide (decodeNat x = decodeNat y))
    (polyNatEq (a.comp f) r) (polyConst [])
    (polyAppend (polyAppend (r.comp f) b) q) (polyAppend w w)
  have hs := polyAll2 (P := fun _ x y => decide (decodeNat x < decodeNat y))
    (polyNatLt (a.comp f) r) (polyConst []) t
    ((polyAppend t ((f.comp f).comp polyDelimit)).comp a)
  exact combine Bool.and (combine Bool.and (combine Bool.and he hs) (polyCover t (a.comp f)))
    (polyCover t b)

private theorem polyVerify : IsPolyTime verify := by
  have word := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable CircularConsecutiveSetsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list word)
      polyDecodable_nat)
  have row : PolyDecodable Row :=
    polyDecodable_prod word (polyDecodable_prod word (polyDecodable_prod word word))
  have cert := polyDecodable_prod word (polyDecodable_list row)
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have y := polyAfterFrame.comp unpack
  have n := x.comp polyFirstFrame
  have k := (x.comp polyAfterFrame).comp polyAfterFrame
  have w := y.comp polyFirstFrame
  have guards := combine Bool.and (inst _ x) (cert _ y)
  have bounds := combine Bool.and (combine Bool.and guards (polyNatLt (polyConst []) k))
    (polyNotB (polyFrameLt k w))
  have alphabet := polyAllF (P := fun a i => decide (decodeNat i < decodeNat a))
    (polyNatLt polyAfterFrame polyFirstFrame) n w
  have rows := polyAll2 polyRow (polyPack n w) ((x.comp polyAfterFrame).comp polyFirstFrame)
    (y.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and bounds alphabet) rows) ?_
  rintro ⟨u, v⟩
  simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### A cubic bound in the length of the original input -/

-- Each part of a decomposition, and the sorted copy of its block, uses at most as many
-- symbols as the doubled word. `B` bounds the encoded length of any one of these lists.
private theorem rows_size {s B : ℕ} {w : List ℕ} {sets : List (List ℕ)} {rs : List Row}
    (bound : ∀ u : List ℕ, u.length ≤ (w ++ w).length → u ⊆ w → (bitEncode u).length ≤ B)
    (hr : List.Forall₂ (RowOK s w) sets rs) :
    (bitEncode rs).length ≤ sets.length * (14 * B + 7) := by
  induction hr with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | @cons S r sets rs h _ ih =>
    obtain ⟨p, b, q, t⟩ := r
    change p ++ b ++ q = w ++ w ∧ _ ∧ _ ∧ t.Perm b at h
    obtain ⟨he, -, -, ht⟩ := h
    have hsub : p ++ b ++ q ⊆ w := by
      rw [he]
      intro x hx
      simpa using hx
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen
    have hp := bound p (by rw [List.length_append]; omega) (fun x hx => hsub (by simp [hx]))
    have hbw : b ⊆ w := fun x hx => hsub (by simp [hx])
    have hb := bound b (by rw [List.length_append]; omega) hbw
    have hq := bound q (by rw [List.length_append]; omega) (fun x hx => hsub (by simp [hx]))
    have htm := bound t (by rw [ht.length_eq, List.length_append]; omega)
      (fun _ hx => hbw (ht.mem_iff.mp hx))
    change (delimit (delimit (bitEncode p) ++ (delimit (bitEncode b) ++
      (delimit (bitEncode q) ++ bitEncode t))) ++ bitEncode rs).length ≤ _
    rw [List.length_cons, Nat.succ_mul]
    simp only [List.length_append, length_delimit]
    omega

private theorem certificate_size {x : List Bool} {s k : ℕ} {sets : List (List ℕ)}
    {w : List ℕ} {rs : List Row} (hx : bitDecode x = some (s, sets, k))
    (hl : w.length ≤ sets.flatten.length) (hw : ∀ a ∈ w, a < s)
    (hr : List.Forall₂ (RowOK s w) sets rs) :
    (bitEncode (w, rs)).length ≤ 100 * (x.length + 1) ^ 3 := by
  have hsets := decoded_middle_list_length_le hx
  have hs : s.size ≤ x.length + 1 ∧ sets.flatten.length ≤ x.length := by
    obtain ⟨n, y, rfl, hn, hy⟩ := decoded_pair_parts hx
    obtain ⟨a, z, rfl, ha, -⟩ := decoded_pair_parts hy
    have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) ha
    have en : decodeNat n = s := Option.some.inj hn
    have hn' := Cslib.Complexity.FramedCNF.length_normalizeNat_le n
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, en,
      BinaryNatEncoding.length_encodeNat] at hn'
    simp only [List.length_flatten, List.length_append, length_delimit]
    omega
  let B := 2 * x.length * (2 * (x.length + 1) + 1)
  have bound (u : List ℕ) (hu : u.length ≤ (w ++ w).length) (hsub : u ⊆ w) :
      (bitEncode u).length ≤ B := by
    refine (list_nat_encode_length_le u (x.length + 1) (fun a h =>
      (Nat.size_le_size (hw a (hsub h)).le).trans hs.1)).trans (Nat.mul_le_mul_right _ ?_)
    rw [List.length_append] at hu
    omega
  have hw' := bound w (by simp) (by exact fun _ h => h)
  have hr' := (rows_size bound hr).trans (Nat.mul_le_mul_right _ hsets)
  change (delimit (bitEncode w) ++ bitEncode rs).length ≤ _
  rw [List.length_append, length_delimit]
  calc
    _ ≤ 2 * B + 1 + x.length * (14 * B + 7) := by omega
    _ ≤ _ := by
      unfold B
      nlinarith only [Nat.zero_le x.length, Nat.zero_le (x.length ^ 2), Nat.zero_le (x.length ^ 3)]

/-- **CIRCULAR CONSECUTIVE SETS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem circularConsecutiveSets_mem_NP :
    circularConsecutiveSetsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CircularConsecutiveSetsInstance) x with
  | none => simp [circularConsecutiveSetsDec, hx, verify]
  | some i =>
    obtain ⟨s, sets, k⟩ := i
    simp only [circularConsecutiveSetsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hl, hk, ha, hb⟩ := short_word hw hf
      obtain ⟨rs, hr⟩ := make_rows hw.1 hb
      refine ⟨bitEncode (w, rs), ?_, (verify_iff hx (bitDecode_bitEncode _)).mpr
        ⟨hw.2, hk, ha, hr⟩⟩
      simpa using certificate_size hx hl ha hr
    · rintro ⟨y, -, hv⟩
      cases hy : bitDecode (α := Certificate) y with
      | none => simp [verify, hy] at hv
      | some c => exact sound ((verify_iff hx hy).mp hv)

end MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets
