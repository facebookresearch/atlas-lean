/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumFragmentRemovalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HaplotypeInferencePureParsimonyMemNP
import CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessMemNP
import CSLibExt.Complexity.NPComplete.TwoDimensionalConsecutiveSetsMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# MINIMUM FRAGMENT REMOVAL belongs to NP

Each row gets two bits: a colour and a deletion flag. Encoding the pair takes four bits,
so its frame takes nine. The input spends at least one bit on every row, even an empty one.
Two nested loops walk the rows in lockstep with these labels, comparing the columns of every
two surviving rows of the same colour. A scan emits one empty frame per deletion for comparison
with the binary budget. The verifier never loops up to either binary input number: even a
matrix with no rows and an arbitrarily large declared width has an empty certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval

open MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open HaplotypeInferencePureParsimony (genoRaw genoRaw_eq polyGenoRaw length_bitEncode_list_of_eq)
open SerialBatchingTotalTardiness (Bits all2_iff asTable table_iff)
open TwoDimensionalConsecutiveSets (verifyOf polyVerifyOf)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Label := Bool × Bool
private abbrev Labels (i : MinimumErrorCorrectionInstance) := Fin i.2.1.length → Label

/-! ### From row comparisons to a colouring of the induced graph -/

private def Agree (X Y : List ℕ) : Prop :=
  List.Forall₂ (fun x y => ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) X Y

private theorem agree_iff {i : MinimumErrorCorrectionInstance} (hw : WellFormed i)
    (a b : Fin i.2.1.length) :
    Agree (i.2.1.get a) (i.2.1.get b) ↔ ¬ (fragmentConflictGraph i).Adj a b := by
  have ha := (hw _ (List.get_mem _ a)).1
  have hb := (hw _ (List.get_mem _ b)).1
  rw [Agree, List.forall₂_iff_get, fragmentConflictGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h⟩ ⟨-, hab⟩
    have clear (k : Fin i.1) : ¬ ConflictAt (i.2.1.get a) (i.2.1.get b) k := by
      have h₁ : k.val < (i.2.1.get a).length := ha.symm ▸ k.isLt
      have h₂ : k.val < (i.2.1.get b).length := hb.symm ▸ k.isLt
      rw [ConflictAt, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]
      simpa only [List.get_eq_getElem] using h k h₁ h₂
    rcases hab with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact clear k hk
    · exact clear k (hk.elim (fun h => .inr h.symm) (fun h => .inl h.symm))
  · intro h
    refine ⟨ha.trans hb.symm, fun k h₁ h₂ hc => ?_⟩
    have hk : ConflictAt (i.2.1.get a) (i.2.1.get b) k := by
      rw [ConflictAt, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]
      simpa only [List.get_eq_getElem] using hc
    refine h ⟨?_, .inl ⟨⟨k, ha ▸ h₁⟩, hk⟩⟩
    rintro rfl
    unfold ConflictAt at hk
    omega

private def Compatible (X : List ℕ) (p : Label) (Y : List ℕ) (q : Label) : Prop :=
  p.2 = true ∨ q.2 = true ∨ p.1 ≠ q.1 ∨ Agree X Y

private def Good (i : MinimumErrorCorrectionInstance) (t : Labels i) : Prop :=
  (Finset.univ.filter fun a => (t a).2 = true).card ≤ i.2.2 ∧
    ∀ a b, Compatible (i.2.1.get a) (t a) (i.2.1.get b) (t b)

private theorem feasible_iff {i : MinimumErrorCorrectionInstance} (hw : WellFormed i) :
    MinimumFragmentRemovalFeasible i ↔ ∃ t, Good i t := by
  constructor
  · rintro ⟨R, hK, hb⟩
    let c := hb.toColoring (α := Bool) (by simp)
    let t : Labels i := fun a => if h : a ∈ R then (false, true) else (c ⟨a, h⟩, false)
    refine ⟨t, ?_, fun a b => ?_⟩
    · have he : (Finset.univ.filter fun a => (t a).2 = true) = R := by
        ext a
        by_cases ha : a ∈ R <;> simp [t, ha]
      exact he.symm ▸ hK
    · by_cases ha : a ∈ R
      · exact .inl (by simp [t, ha])
      by_cases hb : b ∈ R
      · exact .inr (.inl (by simp [t, hb]))
      refine .inr (.inr ?_)
      rw [agree_iff hw]
      by_cases hab : (fragmentConflictGraph i).Adj a b
      · left
        simp only [t, dite_eq_right ha, dite_eq_right hb]
        exact c.valid hab
      · exact .inr hab
  · rintro ⟨t, hK, ht⟩
    let R := Finset.univ.filter fun a => (t a).2 = true
    refine ⟨R, hK, ?_⟩
    let G := (fragmentConflictGraph i).induce ((↑R : Set (Fin i.2.1.length))ᶜ)
    suffices h : Nonempty (G.Coloring Bool) by
      simpa only [Fintype.card_bool] using h.some.colorable
    refine ⟨SimpleGraph.Coloring.mk (fun a => (t a.val).1) ?_⟩
    intro a b hab
    rcases ht a b with ha | hb | hne | he
    · exact (a.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)).elim
    · exact (b.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).elim
    · exact hne
    · exact ((agree_iff hw a b).mp he hab).elim

/-! ### The verifier on raw bit strings -/

private def siteRaw (_ x y : Bits) : Bool :=
  !((decide (decodeNat x = 0) && decide (decodeNat y = 1)) ||
    (decide (decodeNat x = 1) && decide (decodeNat y = 0)))

/-- The context packs the first row and its label. The next two fields give the second row
and its label. Only retained rows of the same colour need a column check. -/
private def pairRaw (xp y q : Bits) : Bool :=
  let p := afterFrame xp
  (afterFrame p).headD false || (afterFrame q).headD false ||
    ((firstFrame p).headD false != (firstFrame q).headD false) ||
    all2 siteRaw [] (firstFrame xp) y

private def rowRaw (rowsLabels x p : Bits) : Bool :=
  all2 pairRaw (delimit x ++ p) (firstFrame rowsLabels) (afterFrame rowsLabels)

/-- The last bit of a label's payload is its deletion flag. Emit one empty frame for each
set flag. -/
private def deletions : Bits → Bits :=
  blocks [] (fun _ => []) fun last => if last.getD false then [false] else []

private def checkRaw (x w : Bits) : Bool :=
  let rows := firstFrame (afterFrame x)
  allF genoRaw (firstFrame x) rows && !frameLt (afterFrame (afterFrame x)) (deletions w) &&
    all2 rowRaw (delimit rows ++ w) rows w

private def verify := verifyOf MinimumErrorCorrectionInstance (List Label) checkRaw

private theorem pairRaw_iff {x p y q : Bits} {X Y : List ℕ} {a b : Label}
    (hx : bitDecode x = some X) (hp : bitDecode p = some a)
    (hy : bitDecode y = some Y) (hq : bitDecode q = some b) :
    pairRaw (delimit x ++ p) y q = true ↔ Compatible X a Y b := by
  have hs : all2 siteRaw [] x y = true ↔ Agree X Y := by
    refine all2_iff hx hy fun u v i j hu hv => ?_
    simp only [siteRaw, (Option.some.inj hu : decodeNat u = i),
      (Option.some.inj hv : decodeNat v = j), Bool.not_eq_true', ← Bool.not_eq_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  obtain ⟨ha, hd⟩ := decode_pair_fields hp
  obtain ⟨hb, he⟩ := decode_pair_fields hq
  simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, bool_eq_of_decode ha,
    bool_eq_of_decode hd, bool_eq_of_decode hb, bool_eq_of_decode he, List.headD_cons,
    Bool.or_eq_true, bne_iff_ne, hs, or_assoc, Compatible]

private theorem deletions_eq {w : Bits} {c : List Label} (hw : bitDecode w = some c) :
    deletions w = ((List.replicate (c.countP Prod.snd) ([] : Bits)).map delimit).flatten := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some c at hw
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hbs]
  have h := List.mapM_eq_some_iff_forall₂.mp hm
  clear hw hbs hm
  induction h with
  | nil => simp [deletions]
  | @cons p a ps cs hp _ ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts (a := a.1) (b := a.2) hp
    rw [bool_eq_of_decode hu, bool_eq_of_decode hv, List.map_cons, List.flatten_cons,
      List.countP_cons]
    unfold deletions at ih ⊢
    rw [blocks_frame, ih]
    cases h : a.2 <;> simp [List.replicate_succ, delimit]

private theorem rows_iff {r w : Bits} {rows : List (List ℕ)} {c : List Label}
    (hr : bitDecode r = some rows) (hw : bitDecode w = some c) :
    all2 rowRaw (delimit r ++ w) r w = true ↔
      List.Forall₂ (fun X a => List.Forall₂ (Compatible X a) rows c) rows c := by
  refine all2_iff hr hw fun x p X a hx hp => ?_
  rw [rowRaw, firstFrame_delimit, afterFrame_delimit]
  exact all2_iff hr hw fun _ _ _ _ hy hq => pairRaw_iff hx hp hy hq

private theorem checkRaw_iff {x w : Bits} {i : MinimumErrorCorrectionInstance} {c : List Label}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = true ↔ WellFormed i ∧ ∃ t : Labels i, c = List.ofFn t ∧ Good i t := by
  obtain ⟨hm, hrk⟩ := decode_pair_fields hx
  obtain ⟨hr, hk⟩ := decode_pair_fields hrk
  have hrow (t : Labels i) (P : List ℕ → Label → Prop) :
      List.Forall₂ P i.2.1 (List.ofFn t) ↔ ∀ j, P (i.2.1.get j) (t j) := by
    simpa only [List.ofFn_get] using (table_iff (P := P) (f := i.2.1.get) (g := t))
  simp only [checkRaw, allF_decode hr (fun _ _ hg => genoRaw_eq _ hg),
    (Option.some.inj hm : decodeNat (firstFrame x) = i.1), rows_iff hr hw, deletions_eq hw,
    frameLt, undelimitBlocks_flatten_delimit, List.length_replicate,
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = i.2.2), Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, hK⟩, hp⟩
    obtain ⟨t, rfl⟩ := asTable hp.length_eq.symm
    rw [List.countP_ofFn] at hK
    simp only [hrow] at hp
    exact ⟨h, t, rfl, hK, hp⟩
  · rintro ⟨h, t, rfl, hK, hp⟩
    simp only [List.countP_ofFn, hrow]
    exact ⟨⟨h, hK⟩, hp⟩

/-! ### Running time and certificate length -/

private theorem polyCheckRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have Y := A.comp F
  have Q := A.comp A
  have P := F.comp A
  have hSite : IsPolyTime fun s =>
      siteRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNotB (combine Bool.or
      (combine Bool.and (polyNatEq Y (polyConst [])) (polyNatEq Q (polyConst [true])))
      (combine Bool.and (polyNatEq Y (polyConst [true])) (polyNatEq Q (polyConst []))))
  have hPair : IsPolyTime fun s =>
      pairRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or
      (combine Bool.or (polyHead (P.comp A)) (polyHead (Q.comp A)))
      (combine bne (polyHead (P.comp F)) (polyHead (Q.comp F))))
      (polyAll2 hSite (polyConst []) (F.comp F) Y)
  have hRow : IsPolyTime fun s =>
      rowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hPair (polyPack Y Q) (F.comp F) P
  have rows := hx.comp Y
  have hd : IsPolyTime deletions := polyBlocks _ _ _
  exact combine Bool.and (combine Bool.and (polyAllF polyGenoRaw (hx.comp F) rows)
    (polyNotB (polyFrameLt (hx.comp Q) (hw.comp hd))))
    (polyAll2 hRow (polyPack rows hw) rows hw)

private theorem polyVerify : IsPolyTime verify :=
  polyVerifyOf (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_bool)) polyCheckRaw

/-- **MINIMUM FRAGMENT REMOVAL belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumFragmentRemoval_mem_NP :
    minimumFragmentRemovalDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * Polynomial.C 9, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumErrorCorrectionInstance) x with
  | none => simp [minimumFragmentRemovalDec, hx, verify, verifyOf]
  | some i =>
    simp only [minimumFragmentRemovalDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨t, ht⟩ := (feasible_iff hw).mp hf
      refine ⟨bitEncode (List.ofFn t), ?_, ?_⟩
      · rw [length_bitEncode_list_of_eq _ 4 (fun _ _ => rfl), List.length_ofFn]
        have hl : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
        simpa using Nat.mul_le_mul_right 9 hl
      · simp only [verify, verifyOf, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (checkRaw_iff hx (bitDecode_bitEncode _)).mpr ⟨hw, t, rfl, ht⟩
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := List Label) w with
      | none => simp [verify, verifyOf, hc] at hv
      | some c =>
        simp only [verify, verifyOf, hx, hc, Option.isSome_some, Bool.true_and] at hv
        obtain ⟨hw, t, -, ht⟩ := (checkRaw_iff hx hc).mp hv
        exact ⟨hw, (feasible_iff hw).mpr ⟨t, ht⟩⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval
