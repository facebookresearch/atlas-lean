/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.HPFoldingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Protein folding in the cubic HP model belongs to NP

The certificate lists sites in residue order, then pairs of residue indices witnessing contacts.
The verifier checks that both lists have distinct, canonically encoded entries, that the sites
form a walk, and that the listed contacts are valid and meet the binary threshold.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D

open HPFolding StatMech.Lattice Computability
open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameCount
open Cslib.Complexity.FramedCNF

private abbrev Bits := List Bool

private def frames (ps : List Bits) : Bits := (ps.map delimit).flatten

private def writeSite (v : Site 3) : Bits :=
  delimit (encodeNat (v 0).toNat) ++ (delimit (encodeNat (v 1).toNat) ++ encodeNat (v 2).toNat)

private def site (p : Bits) : Site 3 :=
  ![↑(decodeNat (firstFrame p)), ↑(decodeNat (firstFrame (afterFrame p))),
    ↑(decodeNat (afterFrame (afterFrame p)))]

private theorem read_site {v : Site 3} (h : ∀ i, 0 ≤ v i) : site (writeSite v) = v := by
  funext i
  fin_cases i <;> simp [site, writeSite, h]

private def writePair (a b : ℕ) : Bits := delimit (encodeNat a) ++ encodeNat b

private def unitGap (a b : Bits) : Bool :=
  decide (decodeNat a + 1 = decodeNat b) || decide (decodeNat b + 1 = decodeNat a)

private def near (p q : Bits) : Bool :=
  let x := firstFrame p
  let y := firstFrame (afterFrame p)
  let z := afterFrame (afterFrame p)
  let u := firstFrame q
  let v := firstFrame (afterFrame q)
  let w := afterFrame (afterFrame q)
  let eqX := decide (decodeNat x = decodeNat u)
  let eqY := decide (decodeNat y = decodeNat v)
  let eqZ := decide (decodeNat z = decodeNat w)
  (unitGap x u && eqY && eqZ) || (eqX && unitGap y v && eqZ) || (eqX && eqY && unitGap z w)

private theorem near_iff (p q : Bits) :
    near p q = true ↔ (hypercubicLattice 3).Adj (site p) (site q) := by
  simp [near, unitGap, hypercubicLattice_adj, Fin.sum_univ_succ, site]
  omega

-- An empty payload is not a site code. Append one as an end marker before shifting the list.
private def walk (r : Bits) : Bool :=
  countCheck false r [true, true] && allF (fun _ p => decide (writeSite (site p) = p)) [] r &&
    all2 (fun _ p q => q.isEmpty || near p q) [] r (afterFrame (r ++ delimit []))

private def hit (context p : Bits) : Bool :=
  let s := firstFrame context
  let r := afterFrame context
  let a := firstFrame p
  let b := afterFrame p
  decide (writePair (decodeNat a) (decodeNat b) = p) &&
    decide (decodeNat a + 1 < decodeNat b) && frameLt b s &&
    (frameAt a s).headD false && (frameAt b s).headD false && near (frameAt a r) (frameAt b r)

private def verify (q : Bits × Bits) : Bool :=
  let s := firstFrame q.1
  let r := firstFrame q.2
  let c := afterFrame q.2
  (bitDecode (α := HPFoldingInstance) q.1).isSome &&
    all2 (fun _ _ _ => true) [] s r && walk r && countCheck false c [true, true] &&
    frameLt (afterFrame q.1) (c ++ delimit []) && allF hit (delimit s ++ r) c

/-! ### Polynomial time on arbitrary input and certificate bits -/

-- Appending a high one makes numeric comparison sensitive to every bit of both operands.
private theorem polyExact {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun x => decide (p x = q x) := by
  have inj : Function.Injective fun a : Bits => decodeNat (a ++ [true]) := by
    intro a b h
    have he := congrArg encodeNat h
    simp only [← normalizeNat_eq_encode_decode, normalizeNat, List.getLast?_concat,
      Option.some.injEq, Bool.true_eq_false, ↓reduceIte] at he
    exact List.append_cancel_right he
  simpa only [inj.eq_iff] using polyNatEq (polyAppend hp (polyConst [true]))
    (polyAppend hq (polyConst [true]))

private theorem polyCanon {p : Bits → Bits} (hp : IsPolyTime p) :
    IsPolyTime fun x => encodeNat (decodeNat (p x)) := by
  simp_rw [← normalizeNat_eq_encode_decode]
  exact hp.comp NormalizeMachine.isPolyTime_normalizeNat

private theorem polySucc {p : Bits → Bits} (hp : IsPolyTime p) :
    IsPolyTime fun x => encodeNat (decodeNat (p x) + 1) :=
  polyEncodeAdd hp (polyConst [true])

private theorem polyGap {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun x => unitGap (p x) (q x) := by
  simpa only [unitGap, decode_encodeNat] using combine Bool.or (polyNatEq (polySucc hp) hq)
    (polyNatEq (polySucc hq) hp)

private theorem polyNear {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun x => near (p x) (q x) := by
  have hx := hp.comp polyFirstFrame
  have hy := (hp.comp polyAfterFrame).comp polyFirstFrame
  have hz := (hp.comp polyAfterFrame).comp polyAfterFrame
  have hu := hq.comp polyFirstFrame
  have hv := (hq.comp polyAfterFrame).comp polyFirstFrame
  have hw := (hq.comp polyAfterFrame).comp polyAfterFrame
  have ex := polyNatEq hx hu
  have ey := polyNatEq hy hv
  have ez := polyNatEq hz hw
  exact combine Bool.or (combine Bool.or
    (combine Bool.and (combine Bool.and (polyGap hx hu) ey) ez)
    (combine Bool.and (combine Bool.and ex (polyGap hy hv)) ez))
    (combine Bool.and (combine Bool.and ex ey) (polyGap hz hw))

private theorem polyDistinct {p : Bits → Bits} (hp : IsPolyTime p) :
    IsPolyTime fun x => countCheck false (p x) [true, true] :=
  (polyPair hp (polyConst [true, true])).comp (isPolyTime_countCheck false)

private theorem polyWalk {r : Bits → Bits} (hr : IsPolyTime r) :
    IsPolyTime fun x => walk (r x) := by
  have hp := polyAfterFrame
  have hq := hp.comp polyAfterFrame
  have hc : IsPolyTime fun x => decide (writeSite (site (afterFrame x)) = afterFrame x) := by
    simp only [writeSite, site, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.toNat_natCast]
    exact polyExact (polyPack (polyCanon (hp.comp polyFirstFrame))
      (polyPack (polyCanon (hq.comp polyFirstFrame)) (polyCanon (hq.comp polyAfterFrame)))) hp
  have hs := combine Bool.or (hq.comp polyIsEmpty) (polyNear (hp.comp polyFirstFrame) hq)
  exact combine Bool.and (combine Bool.and (polyDistinct hr)
    (polyAllF (P := fun _ p => decide (writeSite (site p) = p)) hc (polyConst []) hr))
    (polyAll2 (P := fun _ p q => q.isEmpty || near p q) hs (polyConst []) hr
      ((polyAppend hr (polyConst (delimit []))).comp polyAfterFrame))

private theorem polyHit : IsPolyTime fun x => hit (firstFrame x) (afterFrame x) := by
  have hs := polyFirstFrame.comp polyFirstFrame
  have hr := polyFirstFrame.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  have hlt := polyNatLt (polySucc ha) hb
  simp only [Function.comp_apply, decode_encodeNat] at hlt
  have hc := polyExact (polyPack (polyCanon ha) (polyCanon hb)) polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hc hlt) (polyFrameLt hb hs)) (polyHead (polyFrameAt ha hs)))
    (polyHead (polyFrameAt hb hs))) (polyNear (polyFrameAt ha hr) (polyFrameAt hb hr))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hs := hx.comp polyFirstFrame
  have hr := hw.comp polyFirstFrame
  have hc := hw.comp polyAfterFrame
  have hi : PolyDecodable HPFoldingInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat
  have hl := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hs hr
  have hk := polyFrameLt (hx.comp polyAfterFrame) (polyAppend hc (polyConst (delimit [])))
  have ht := polyAllF polyHit (polyPack hs hr) hc
  refine polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) hl) (polyWalk hr)) (polyDistinct hc)) hk) ht) ?_
  rintro ⟨x, w⟩
  have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Reading the two lists -/

private theorem distinct_iff (ps : List Bits) :
    countCheck false (frames ps) [true, true] = true ↔ ps.Nodup := by
  simp only [countCheck, frames, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
    List.nodup_iff_count_le_one]
  refine ⟨fun h p => ?_, fun h p _ => Nat.not_le.mpr (Nat.lt_succ_of_le (h p))⟩
  by_cases hp : p ∈ ps
  · exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (h p hp))
  · simp [List.count_eq_zero_of_not_mem hp]

private theorem shift (ps : List Bits) :
    afterFrame (frames ps ++ delimit []) = frames (ps ++ [[]]).tail := by
  cases ps with
  | nil => rfl
  | cons p ps => simp [frames]

private theorem walk_iff {s : Bits} (r : Fin s.length → Bits) :
    walk (frames (List.ofFn r)) = true ↔
      (∀ i, writeSite (site (r i)) = r i) ∧ IsFolding 3 s (site ∘ r) := by
  let rs := List.ofFn r
  have hl : (rs ++ [[]]).tail.length = s.length := by simp [rs]
  have hstep (a b : Fin s.length) (h : b.val = a.val + 1) :
      (rs.zip (rs ++ [[]]).tail)[a.val]'(by simp [hl, rs, a.isLt]) = (r a, r b) := by
    rw [List.getElem_zip, List.getElem_tail, List.getElem_append_left (by simp [rs]; omega)]
    simp [rs, ← h]
  unfold walk
  rw [shift, Bool.and_eq_true, Bool.and_eq_true, distinct_iff]
  have hr : rs.length = s.length := List.length_ofFn
  simp only [all2, allF, frames, undelimitBlocks_flatten_delimit, List.all_eq_true, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq, Bool.and_eq_true,
    List.nodup_ofFn]
  constructor
  · rintro ⟨⟨hinj, hc⟩, -, ht⟩
    refine ⟨hc, fun a b h => hinj ((hc a).symm.trans ((congrArg writeSite h).trans (hc b))),
      fun a b hab => ?_⟩
    have hm := List.getElem_mem (l := rs.zip (rs ++ [[]]).tail) (n := a.val)
      (by simp [hl, hr])
    rw [hstep a b hab] at hm
    have hn : r b ≠ [] := by
      intro h
      have hlen := congrArg List.length ((hc b).trans h)
      simp [writeSite, length_delimit] at hlen
    simpa only [Bool.or_eq_true, List.isEmpty_iff, hn, false_or, near_iff, Function.comp_apply]
      using ht _ hm
  · rintro ⟨hc, hinj, ht⟩
    refine ⟨⟨fun a b h => hinj (congrArg site h), hc⟩, hr.trans hl.symm, fun p hp => ?_⟩
    change p ∈ rs.zip (rs ++ [[]]).tail at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi' : i < s.length := by simpa only [List.length_zip, hl, hr, min_self] using hi
    by_cases hb : i + 1 < s.length
    · rw [hstep ⟨i, hi'⟩ ⟨i + 1, hb⟩ rfl]
      rw [Bool.or_eq_true, near_iff]
      exact Or.inr (ht ⟨i, hi'⟩ ⟨i + 1, hb⟩ rfl)
    · rw [List.getElem_zip, List.getElem_tail, List.getElem_append_right (by omega)]
      simp [show i + 1 - rs.length = 0 by omega]

private def key {n : ℕ} (ab : Fin n × Fin n) : Bits := writePair ab.1.val ab.2.val

private theorem key_injective {n : ℕ} : Function.Injective (key (n := n)) := by
  intro a b h
  have hf := congrArg (decodeNat ∘ firstFrame) h
  have hs := congrArg (decodeNat ∘ afterFrame) h
  simp only [Function.comp_apply, key, writePair, firstFrame_delimit, afterFrame_delimit,
    decode_encodeNat] at hf hs
  exact Prod.ext (Fin.ext hf) (Fin.ext hs)

private theorem hit_iff {b s : Bits} (hs : bitDecode b = some s) (r : Fin s.length → Bits)
    (p : Bits) : hit (delimit b ++ frames (List.ofFn r)) p = true ↔
      p ∈ (contacts 3 s (site ∘ r)).image key := by
  classical
  have bit (j : Bits) (hj : decodeNat j < s.length) :
      (frameAt j b).headD false = s[decodeNat j] := by
    rw [bool_eq_of_decode (frameAt_decode hs hj)]
    rfl
  have point (j : Bits) (hj : decodeNat j < s.length) :
      frameAt j (frames (List.ofFn r)) = r ⟨decodeNat j, hj⟩ := by
    rw [frameAt, frames, undelimitBlocks_flatten_delimit]
    simp [List.getD_eq_getElem?_getD, hj]
  simp only [hit, firstFrame_delimit, afterFrame_delimit, frameLt_decode hs,
    Bool.and_eq_true, decide_eq_true_eq, near_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨⟨⟨he, hlt⟩, hb⟩, hu⟩, hv⟩, ha⟩
    have hi : decodeNat (firstFrame p) < s.length := by omega
    rw [bit _ hi] at hu
    rw [bit _ hb] at hv
    rw [point _ hi, point _ hb] at ha
    exact ⟨(⟨_, hi⟩, ⟨_, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hu, hv, ha⟩, he⟩
  · rintro ⟨⟨i, j⟩, hm, rfl⟩
    obtain ⟨_, hl, hu, hv, ha⟩ := Finset.mem_filter.mp hm
    have hi : decodeNat (encodeNat i.val) < s.length := by simp
    have hj : decodeNat (encodeNat j.val) < s.length := by simp
    simp only [key, writePair, firstFrame_delimit, afterFrame_delimit, bit _ hi, bit _ hj,
      point _ hi, point _ hj, decode_encodeNat, Fin.eta]
    exact ⟨⟨⟨⟨⟨trivial, hl⟩, j.isLt⟩, hu⟩, hv⟩, ha⟩

private theorem same_length {b s : Bits} (hs : bitDecode b = some s) (ps : List Bits) :
    all2 (fun _ _ _ => true) [] b (frames ps) = true ↔ ps.length = s.length := by
  change (undelimitBlocks b).bind (List.mapM bitDecode) = some s at hs
  obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp hs
  rw [all2, hb, frames, undelimitBlocks_flatten_delimit, length_eq_of_mapM_eq_some _ hd]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, implies_true, and_true]
  exact eq_comm

private theorem verify_iff {x s : Bits} {k : ℕ} (hx : bitDecode x = some (s, k))
    (r : Fin s.length → Bits) (cs : List Bits) :
    verify (x, delimit (frames (List.ofFn r)) ++ frames cs) = true ↔
      (∀ i, writeSite (site (r i)) = r i) ∧ IsFolding 3 s (site ∘ r) ∧ cs.Nodup ∧
        k ≤ cs.length ∧ ∀ p ∈ cs, p ∈ (contacts 3 s (site ∘ r)).image key := by
  obtain ⟨hs, hk⟩ := decode_pair_fields hx
  have ht : frameLt (afterFrame x) (frames cs ++ delimit []) = true ↔ k ≤ cs.length := by
    rw [show frames cs ++ delimit [] = frames (cs ++ [[]]) by simp [frames]]
    rw [frameLt, frames, undelimitBlocks_flatten_delimit]
    simp [Option.some.inj hk]
  have hc (c : Bits) : allF hit c (frames cs) = true ↔ ∀ p ∈ cs, hit c p = true := by
    simp [allF, frames, undelimitBlocks_flatten_delimit]
  simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, Option.isSome_some,
    Bool.and_eq_true, same_length hs, List.length_ofFn, true_and, walk_iff r, distinct_iff,
    ht, hc, hit_iff hs r, and_assoc]

private theorem sound {x s w : Bits} {k : ℕ} (hx : bitDecode x = some (s, k))
    (hv : verify (x, w) = true) : HPFoldingFeasible 3 (s, k) := by
  have hv' := hv
  simp only [verify, Bool.and_eq_true] at hv'
  obtain ⟨⟨⟨⟨⟨_, hl⟩, _⟩, hd⟩, _⟩, _⟩ := hv'
  obtain ⟨rs, hr⟩ : ∃ rs, undelimitBlocks (firstFrame w) = some rs := by
    cases he : undelimitBlocks (firstFrame w) with
    | none => simp [all2, he] at hl
    | some rs => exact ⟨rs, rfl⟩
  obtain ⟨cs, hc⟩ : ∃ cs, undelimitBlocks (afterFrame w) = some cs := by
    cases he : undelimitBlocks (afterFrame w) with
    | none => simp [countCheck, he] at hd
    | some cs => exact ⟨cs, rfl⟩
  rw [blocks_decode_sound hr] at hl
  have hlen := (same_length (decode_pair_fields hx).1 rs).mp hl
  obtain ⟨r, he⟩ : ∃ r : Fin s.length → Bits, rs = List.ofFn r :=
    ⟨_, (List.ofFn_get rs).symm.trans (List.ofFn_congr hlen rs.get)⟩
  have hvw : verify (x, delimit (frames (List.ofFn r)) ++ frames cs) = true := by
    subst rs
    simpa only [verify, firstFrame_delimit, afterFrame_delimit, frames,
      blocks_decode_sound hr, blocks_decode_sound hc] using hv
  obtain ⟨_, hf, hd, hk, hsub⟩ := (verify_iff hx r cs).mp hvw
  refine ⟨site ∘ r, hf, hk.trans ?_⟩
  rw [← List.toFinset_card_of_nodup hd]
  exact (Finset.card_le_card (show cs.toFinset ⊆ (contacts 3 s (site ∘ r)).image key from
    fun p hp => hsub p (List.mem_toFinset.mp hp))).trans Finset.card_image_le

/-! ### Bounding a certificate -/

-- After translation each coordinate differs from the string length by at most the residue index.
private theorem bounded {s : Bits} {k : ℕ} (h : HPFoldingFeasible 3 (s, k)) :
    ∃ f : Fin s.length → Site 3, IsFolding 3 s f ∧ k ≤ (contacts 3 s f).card ∧
      ∀ a i, 0 ≤ f a i ∧ f a i ≤ 2 * (s.length : ℤ) := by
  obtain ⟨f, hf, hk⟩ := h
  by_cases hs : 0 < s.length
  · let v : Site 3 := fun i => s.length - f ⟨0, hs⟩ i
    let g := fun a => f a + v
    have ha (a b : Fin s.length) : (hypercubicLattice 3).Adj (g a) (g b) ↔
        (hypercubicLattice 3).Adj (f a) (f b) := by
      simp only [hypercubicLattice_adj, g, Pi.add_apply, add_sub_add_right_eq_sub]
    have he : contacts 3 s g = contacts 3 s f := by
      ext p
      simp only [contacts, Finset.mem_filter, ha]
    refine ⟨g, ⟨fun _ _ e => hf.1 (add_right_cancel e),
      fun a b hab => (ha a b).2 (hf.2 a b hab)⟩, he ▸ hk, fun a i => ?_⟩
    have dist (m : ℕ) (hm : m < s.length) :
        (f ⟨m, hm⟩ i - f ⟨0, hs⟩ i).natAbs ≤ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hm' : m < s.length := by omega
        have hprev := ih hm'
        have hstep := hf.2 ⟨m, hm'⟩ ⟨m + 1, hm⟩ rfl
        rw [hypercubicLattice_adj] at hstep
        have hu := Finset.single_le_sum (f := fun j => (f ⟨m, hm'⟩ j - f ⟨m + 1, hm⟩ j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
    have hdist := dist a.val a.isLt
    simp only [Fin.eta] at hdist
    simp only [g, v, Pi.add_apply]
    omega
  · exact ⟨f, hf, hk, fun a => False.elim (hs (Nat.zero_lt_of_lt a.isLt))⟩

private theorem frames_length (ps : List Bits) (m : ℕ) (h : ∀ p ∈ ps, p.length ≤ m) :
    (frames ps).length ≤ ps.length * (2 * m + 1) := by
  induction ps with
  | nil => simp [frames]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp h
    change (delimit p ++ frames ps).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul ps.length]
    have := ih ht
    omega

private theorem complete {x s : Bits} {k : ℕ} (hx : bitDecode x = some (s, k))
    (h : HPFoldingFeasible 3 (s, k)) :
    ∃ w : Bits, w.length ≤ 60 * (x.length + 1) ^ 3 ∧ verify (x, w) = true := by
  obtain ⟨f, hf, hk, hb⟩ := bounded h
  let r := writeSite ∘ f
  let pairs := (contacts 3 s f).image key
  have he : site ∘ r = f := funext fun i => read_site fun j => (hb i j).1
  have hlen : pairs.toList.length = (contacts 3 s f).card := by
    rw [Finset.length_toList, Finset.card_image_of_injective _ key_injective]
  refine ⟨delimit (frames (List.ofFn r)) ++ frames pairs.toList, ?_, ?_⟩
  · have hr := frames_length (List.ofFn r) (10 * s.length + 2) (by
      intro p hp
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
      have hd (j) : (f a j).toNat.size ≤ 2 * s.length := Nat.size_le.mpr
        (lt_of_le_of_lt (by have := hb a j; omega) Nat.lt_two_pow_self)
      simp only [r, Function.comp_apply, writeSite, List.length_append, length_delimit,
        BinaryNatEncoding.length_encodeNat]
      have := hd 0
      have := hd 1
      have := hd 2
      omega)
    have hc := frames_length pairs.toList (3 * s.length + 1) (by
      intro p hp
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hp)
      have hd (i : Fin s.length) : i.val.size ≤ s.length := Nat.size_le.mpr
        (i.isLt.trans Nat.lt_two_pow_self)
      simp only [key, writePair, List.length_append, length_delimit,
        BinaryNatEncoding.length_encodeNat]
      have := hd a
      have := hd b
      omega)
    have hcard : (contacts 3 s f).card ≤ s.length ^ 2 := by
      simpa [sq] using Finset.card_le_univ (contacts 3 s f)
    rw [List.length_ofFn] at hr
    rw [hlen] at hc
    have hc' := hc.trans (Nat.mul_le_mul_right _ hcard)
    rw [List.length_append, length_delimit]
    refine le_trans ?_ (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left
      (Nat.add_le_add_right (decoded_fst_list_length_le hx) 1) 3))
    nlinarith only [hr, hc', Nat.zero_le s.length, Nat.zero_le (s.length ^ 2),
      Nat.zero_le (s.length ^ 3)]
  · rw [verify_iff hx, he, hlen]
    exact ⟨fun i => congrArg writeSite (congrFun he i), hf, pairs.nodup_toList, hk,
      fun _ hp => Finset.mem_toList.mp hp⟩

/-- **PROTEIN FOLDING IN THE 3D HP MODEL belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hpFolding3D_mem_NP :
    HPFolding.hpFoldingDec 3 ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HPFoldingInstance) x with
  | none => simp [hpFoldingDec, verify, hx]
  | some i =>
    obtain ⟨s, k⟩ := i
    simp only [hpFoldingDec, hx, decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact ⟨complete hx, fun ⟨_, _, hv⟩ => sound hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D
