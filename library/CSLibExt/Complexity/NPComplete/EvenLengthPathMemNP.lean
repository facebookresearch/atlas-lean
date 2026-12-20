/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EvenLengthPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# EVEN LENGTH PATH (directed) belongs to NP

The certificate lists the internal vertices `w`. Zipping `s :: w` with `w ++ [t]` gives
exactly the arcs to check. For `s = t` the empty certificate suffices by the zero-arc path.
Each frame has odd length, so for a nontrivial path an odd number of certificate bits means
an even number of arcs. The path uses at most as many arcs as are listed in the input,
even when the vertex count is exponentially larger.

A duplicate check deletes the first frame only if its decoded value does not occur later.
Thus different binary representations of the same vertex or arc cannot evade the check.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EvenLengthPath

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MinimumEquivalentDigraph (arcOk size_decodeNat_le)

/-! ### Distinctness by bounded iteration -/

private def peel {α : Type} [DecidableEq α] (key : List Bool → α) (r : List Bool) : List Bool :=
  if anyF (fun p q => decide (key p = key q)) (firstFrame r) (afterFrame r) then r
  else afterFrame r

private def distinctKeys {α : Type} [DecidableEq α] (key : List Bool → α) (r : List Bool) : Bool :=
  ((peel key)^[(bitEncode r).length + 1] r).isEmpty

private theorem polyDistinctKeys {α : Type} [DecidableEq α] {key : List Bool → α}
    (h : IsPolyTime fun r => decide (key (firstFrame r) = key (afterFrame r))) :
    IsPolyTime (distinctKeys key) := by
  have hp : IsPolyTime (peel key) :=
    polyIte (polyAnyF (P := fun p q => decide (key p = key q)) h polyFirstFrame polyAfterFrame)
      (f := id) ⟨Turing.idComputableInPolyTime bitEncode⟩ polyAfterFrame
  refine (hp.iterate 0 ?_).comp polyIsEmpty
  intro r
  rw [length_bitEncode_bits, length_bitEncode_bits]
  unfold peel
  split <;> have := length_afterFrame_le r <;> omega

private theorem peel_frames {α : Type} [DecidableEq α] (key : List Bool → α)
    (bs : List (List Bool)) (k : ℕ) (hk : bs.length ≤ k) :
    (peel key)^[k] (bs.map delimit).flatten = [] ↔ (bs.map key).Nodup := by
  induction bs generalizing k with
  | nil =>
    have he : peel key [] = [] := rfl
    simp [Function.iterate_fixed he]
  | cons b bs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have ha : anyF (fun p q => decide (key p = key q)) b (bs.map delimit).flatten = true ↔
          key b ∈ bs.map key := by
        simp only [anyF, undelimitBlocks_flatten_delimit, List.any_eq_true,
          decide_eq_true_eq, List.mem_map]
        exact exists_congr fun _ => and_congr_right fun _ => eq_comm
      let r := delimit b ++ (bs.map delimit).flatten
      change (peel key)^[k + 1] r = [] ↔ _
      by_cases hb : key b ∈ bs.map key
      · have he : peel key r = r := by simp [peel, r, ha.mpr hb]
        rw [Function.iterate_fixed he]
        have hne : delimit b ≠ [] := List.ne_nil_of_length_pos (by rw [length_delimit]; omega)
        simp [r, hne, hb]
      · have he : peel key r = (bs.map delimit).flatten := by simp [peel, r, ha, hb]
        rw [Function.iterate_succ_apply, he, ih k (by simpa using hk)]
        simp [hb]

private theorem distinctKeys_decode {α : Type} [BitstringEncoding α] [DecidableEq α]
    {key : List Bool → α} (hkey : ∀ p a, bitDecode p = some a → key p = a)
    {r : List Bool} {as : List α} (hr : bitDecode r = some as) :
    distinctKeys key r = true ↔ as.Nodup := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at hr
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hr
  have he : bs.map key = as := by
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    clear hr hbs hm
    induction hf with
    | nil => rfl
    | cons h _ ih => simp [hkey _ _ h, ih]
  have hk := blocks_length_le hbs
  rw [distinctKeys, List.isEmpty_iff, ← he]
  have hlen : bs.length ≤ (bitEncode r).length + 1 := by rw [length_bitEncode_bits]; omega
  rw [blocks_decode_sound hbs] at hlen ⊢
  exact peel_frames key bs _ hlen

/-! ### The certificate on decoded instances -/

private def Fits (s t : ℕ) (E : List (ℕ × ℕ)) (w : List ℕ) : Prop :=
  s = t ∨ (s :: (w ++ [t])).Nodup ∧ (s :: w).zip (w ++ [t]) ⊆ E ∧ Even (w.length + 1)

private theorem steps_iff (E : List (ℕ × ℕ)) (s t : ℕ) (w : List ℕ) :
    (s :: w).zip (w ++ [t]) ⊆ E ↔ (s :: (w ++ [t])).IsChain (fun u v => (u, v) ∈ E) := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih => simp [List.cons_subset, ih, List.isChain_cons_cons]

-- The second projection of the checked arcs lists every vertex but the first.
private theorem destinations {s t : ℕ} {E : List (ℕ × ℕ)} {w : List ℕ}
    (hz : (s :: w).zip (w ++ [t]) ⊆ E) : w ++ [t] ⊆ E.map Prod.snd := by
  have he : ((s :: w).zip (w ++ [t])).map Prod.snd = w ++ [t] :=
    List.map_snd_zip (by simp)
  rw [← he]
  exact List.map_subset _ hz

private theorem sound {i : EvenLengthPathInstance} (hw : WellFormed i) {w : List ℕ}
    (h : Fits i.2.2.1 i.2.2.2 i.2.1 w) : EvenLengthPathFeasible i := by
  obtain ⟨n, E, s, t⟩ := i
  obtain ⟨-, hE, hs, ht⟩ := hw
  dsimp only at hE hs ht h
  refine ⟨⟨s, hs⟩, ⟨t, ht⟩, rfl, rfl, ?_⟩
  rcases h with rfl | ⟨hnd, hz, hp⟩
  · exact ⟨[⟨s, hs⟩], List.isChainFromTo_singleton, by simp, by simp⟩
  have hb : ∀ a ∈ w, a < n := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (destinations hz (List.mem_append_left _ ha))
    exact (hE e he).2.1
  let ws : List (Fin n) := w.attach.map fun a => ⟨a.val, hb a.val a.property⟩
  let p : List (Fin n) := ⟨s, hs⟩ :: (ws ++ [⟨t, ht⟩])
  have he : p.map Fin.val = s :: (w ++ [t]) := by simp [p, ws, Function.comp_def]
  have hc := (steps_iff E s t w).mp hz
  rw [← he, List.isChain_map] at hc
  rw [← he] at hnd
  exact ⟨p, ⟨hc, by simp [p], rfl, by simp [p]⟩, List.Nodup.of_map _ hnd,
    by simpa [p, ws] using hp⟩

private theorem complete {i : EvenLengthPathInstance} (hf : EvenLengthPathFeasible i) :
    ∃ w : List ℕ, Fits i.2.2.1 i.2.2.2 i.2.1 w ∧ w.length ≤ i.2.1.length ∧ ∀ a ∈ w, a < i.1 := by
  obtain ⟨n, E, s, t⟩ := i
  obtain ⟨u, v, hu, hv, p, hc, hnd, hp⟩ := hf
  dsimp only at hu hv ⊢
  rw [← hu, ← hv]
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
  have ha : a = u := hc.head_eq
  subst a
  by_cases hl : l = []
  · subst l
    have huv : u = v := hc.getLast_eq
    exact ⟨[], Or.inl (congrArg Fin.val huv), by simp, by simp⟩
  have he : l.dropLast ++ [v] = l := by
    have hv := hc.getLast_eq
    rw [List.getLast_cons hl] at hv
    rw [← hv, List.dropLast_append_getLast]
  let w := l.dropLast.map Fin.val
  have hm : (u :: l).map Fin.val = u.val :: (w ++ [v.val]) := by
    rw [List.map_cons, show w ++ [v.val] = l.map Fin.val from by
      simpa [w] using congrArg (List.map Fin.val) he]
  have hn := hnd.map Fin.val_injective
  have hchain : ((u :: l).map Fin.val).IsChain (fun x y => (x, y) ∈ E) :=
    (List.isChain_map _).mpr hc.isChain
  rw [hm] at hn hchain
  have hz := (steps_iff E _ _ _).mpr hchain
  have hlen := ((List.nodup_cons.mp hn).2.subperm (destinations hz)).length_le
  have hwl := congrArg List.length hm
  simp only [List.length_map, List.length_cons, List.length_append, List.length_nil] at hwl hlen hp
  refine ⟨w, Or.inr ⟨hn, hz, ?_⟩, by omega, ?_⟩
  · rwa [show w.length + 1 = l.length + 1 - 1 by omega]
  · intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact b.isLt

/-! ### Verification on raw bit strings -/

private def arcKey (a : List Bool) : ℕ × ℕ := (decodeNat (firstFrame a), decodeNat (afterFrame a))

private theorem arcKey_decode (p : List Bool) (a : ℕ × ℕ) (ha : bitDecode p = some a) :
    arcKey p = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields ha
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private def pathTest (e s t w : List Bool) : Bool :=
  decide (decodeNat s = decodeNat t) ||
    (distinctKeys decodeNat (delimit s ++ (w ++ delimit t)) &&
      all2 (fun arcs u v => anyF (fun a b => decide (arcKey a = arcKey b))
        (delimit u ++ v) arcs) e (delimit s ++ w) (w ++ delimit t) &&
      decide (w.length % 2 = 1))

private def checkFields (n e s t w : List Bool) : Bool :=
  distinctKeys arcKey e && allF (fun m a => arcOk (decodeNat m) (arcKey a)) n e &&
    decide (decodeNat s < decodeNat n) && decide (decodeNat t < decodeNat n) &&
    pathTest e s t w

private def verify (q : List Bool × List Bool) : Bool :=
  let st := afterFrame (afterFrame q.1)
  (bitDecode (α := EvenLengthPathInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    checkFields (firstFrame q.1) (firstFrame (afterFrame q.1)) (firstFrame st) (afterFrame st) q.2

private theorem pathTest_iff {e w : List Bool} {E : List (ℕ × ℕ)} {W : List ℕ}
    (he : bitDecode e = some E) (hw : bitDecode w = some W) (s t : List Bool) :
    pathTest e s t w = true ↔ Fits (decodeNat s) (decodeNat t) E W := by
  have hleft : bitDecode (delimit s ++ w) = some (decodeNat s :: W) := by
    rw [decode_list_delimit, hw]; rfl
  rw [decode_list_nat] at hw
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hright : bitDecode (w ++ delimit t) = some (bs.map decodeNat ++ [decodeNat t]) := by
    rw [decode_list_nat, blocks_decode_sound hbs,
      show (bs.map delimit).flatten ++ delimit t = ((bs ++ [t]).map delimit).flatten by simp,
      undelimitBlocks_flatten_delimit]
    simp
  have hwhole : bitDecode (delimit s ++ (w ++ delimit t)) =
      some (decodeNat s :: (bs.map decodeNat ++ [decodeNat t])) := by
    rw [decode_list_delimit, hright]; rfl
  have hpar : w.length % 2 = bs.length % 2 := by
    rw [blocks_decode_sound hbs]
    clear hw hbs hleft hright hwhole
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
        List.length_cons]
      omega
  have hmem (u v : List Bool) (a b : ℕ) (hu : bitDecode u = some a) (hv : bitDecode v = some b) :
      anyF (fun p q => decide (arcKey p = arcKey q)) (delimit u ++ v) e =
        decide ((a, b) ∈ E) := by
    rw [anyF_decode (Q := fun z => decide ((a, b) = z)) he]
    · rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      simp
    · intro p z hp
      rw [arcKey_decode p z hp]
      simp [arcKey, Option.some.inj hu, Option.some.inj hv]
  rw [pathTest, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.and_eq_true,
    distinctKeys_decode (key := decodeNat) (fun _ _ h => Option.some.inj h) hwhole,
    all2_decode (Q := fun a b => decide ((a, b) ∈ E)) hleft hright hmem]
  simp only [Fits, List.length_cons, List.length_append, List.length_nil, decide_true,
    Bool.true_and, List.all_eq_true, Prod.mk.eta, decide_eq_true_eq, List.length_map, hpar,
    Nat.even_iff, and_assoc]
  rw [show bs.length % 2 = 1 ↔ (bs.length + 1) % 2 = 0 by omega]
  rfl

private theorem verify_iff {x w : List Bool} {i : EvenLengthPathInstance} {W : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some W) :
    verify (x, w) = true ↔ WellFormed i ∧ Fits i.2.2.1 i.2.2.2 i.2.1 W := by
  obtain ⟨n, E, s, t⟩ := i
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hst⟩ := decode_pair_fields hrest
  obtain ⟨hs, ht⟩ := decode_pair_fields hst
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkFields, Bool.and_eq_true]
  rw [distinctKeys_decode arcKey_decode he,
    allF_decode (Q := arcOk (decodeNat (firstFrame x))) he (fun p a h => by
      rw [arcKey_decode p a h]), pathTest_iff he hw]
  simp only [Option.some.inj hn, Option.some.inj hs, Option.some.inj ht, List.all_eq_true,
    arcOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    WellFormed, ne_eq, and_assoc]

/-! ### Time and certificate bounds -/

private theorem polyOddBits : IsPolyTime fun w : List Bool => decide (w.length % 2 = 1) := by
  let flip (q : Bool) (_ : Bool) : Bool × List Bool := (!q, [])
  have he (w : List Bool) (q : Bool) :
      scan flip (fun b => [b]) q w = [decide (w.length % 2 = if q then 0 else 1)] := by
    induction w generalizing q with
    | nil => cases q <;> rfl
    | cons b w ih =>
      simp only [scan, flip, List.nil_append, ih, List.length_cons, List.cons.injEq, and_true]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      cases q <;> simp <;> omega
  have h := polyHead (polyScan flip (fun b => [b]) false)
  simpa only [he, Bool.false_eq_true, ite_false, List.headD_cons] using h

private theorem polyCheckFields {N E S T W : List Bool → List Bool}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hs : IsPolyTime S) (ht : IsPolyTime T)
    (hw : IsPolyTime W) : IsPolyTime fun r => checkFields (N r) (E r) (S r) (T r) (W r) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hpair : IsPolyTime fun r => decide (arcKey (firstFrame r) = arcKey (afterFrame r)) := by
    convert combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
      using 2 with r
    simp [arcKey, Prod.mk.injEq]
  have hvalid : IsPolyTime fun r => arcOk (decodeNat (firstFrame r)) (arcKey (afterFrame r)) :=
    combine Bool.and (combine Bool.and (polyNatLt (a.comp f) f) (polyNatLt (a.comp a) f))
      (polyNotB (polyNatEq (a.comp f) (a.comp a)))
  have hr := polyAppend hw (ht.comp polyDelimit)
  have hvertices := (polyPack hs hr).comp (polyDistinctKeys (key := decodeNat) (polyNatEq f a))
  have hsteps := polyAll2 (P := fun arcs u v =>
      anyF (fun p q => decide (arcKey p = arcKey q)) (delimit u ++ v) arcs)
    (polyAnyF (P := fun p q => decide (arcKey p = arcKey q)) hpair
      (polyPack (a.comp f) (a.comp a)) f) he (polyPack hs hw) hr
  have hpath := combine Bool.or (polyNatEq hs ht)
    (combine Bool.and (combine Bool.and hvertices hsteps) (hw.comp polyOddBits))
  have harcs := combine Bool.and (he.comp (polyDistinctKeys (key := arcKey) hpair))
    (polyAllF (P := fun m p => arcOk (decodeNat m) (arcKey p)) hvalid hn he)
  exact combine Bool.and (combine Bool.and (combine Bool.and harcs (polyNatLt hs hn))
    (polyNatLt ht hn)) hpath

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have rest := x.comp polyAfterFrame
  have st := rest.comp polyAfterFrame
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have input : PolyDecodable EvenLengthPathInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list pair) pair)
  have h := combine Bool.and
    (combine Bool.and (input _ x) (polyDecodable_list polyDecodable_nat _ w))
    (polyCheckFields (x.comp polyFirstFrame) (rest.comp polyFirstFrame)
      (st.comp polyFirstFrame) (st.comp polyAfterFrame) w)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h
  rintro ⟨r, c⟩
  rw [show bitEncode (r, c) = delimit (bitEncode r) ++ bitEncode c by rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem certificate_bound {x : List Bool} {i : EvenLengthPathInstance}
    (hx : bitDecode x = some i) {w : List ℕ} (hlen : w.length ≤ i.2.1.length)
    (hb : ∀ a ∈ w, a < i.1) : (bitEncode w).length ≤ x.length * (2 * x.length + 1) := by
  obtain ⟨n, E, s, t⟩ := i
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have he : decodeNat p = n := Option.some.inj hp
    rw [← he, List.length_append, length_delimit]
    have := size_decodeNat_le p
    omega
  exact (list_nat_encode_length_le w x.length fun a ha =>
    (Nat.size_le_size (hb a ha).le).trans hn).trans (Nat.mul_le_mul_right _ (hlen.trans hE))

/-- **EVEN LENGTH PATH (directed) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem evenLengthPath_mem_NP :
    evenLengthPathDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := EvenLengthPathInstance) x with
  | none => simp [evenLengthPathDec, hx, verify]
  | some i =>
    simp only [evenLengthPathDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, h, hl, hb⟩ := complete hf
      exact ⟨bitEncode w, by simpa using certificate_bound hx hl hb,
        (verify_iff hx (bitDecode_bitEncode w)).mpr ⟨hw, h⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some W =>
        obtain ⟨hi, h⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, sound hi h⟩

end MetaMathlibExt.Complexity.NPComplete.EvenLengthPath
