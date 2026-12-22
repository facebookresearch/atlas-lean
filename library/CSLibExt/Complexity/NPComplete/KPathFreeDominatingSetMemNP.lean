/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.KPathFreeDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Flatten
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Membership in NP for directed k-PATH-FREE DOMINATING SET

The certificate lists the complement of the dominating set. Each excluded vertex must occur
as the target of an arc from a vertex not on the list. Thus even the canonical certificate
obtained by filtering the list of targets is short, independently of the binary vertex count.

To search for a forbidden path, start at an arc source and extend along listed arcs, adding
each visited vertex to the exclusion list. The depth of this search is fixed before the input
is given. The separate reduction from SAT is in `KPathFreeDominatingSetHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet

open Kernel (KernelInstance Graph WellFormed)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw fstEqRaw polyFstEqRaw)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyFromRaw polyEncode polyDecode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Arcs := List (ℕ × ℕ)

/-! ### Checking well-formedness by consuming the arc list -/

-- Keep the vertex count at the front. A bad arc blocks all further progress.
private def removable (N a rest : Bits) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat N) &&
  decide (decodeNat (afterFrame a) < decodeNat N) &&
  !decide (decodeNat (firstFrame a) = decodeNat (afterFrame a)) &&
  allF (fun p q => !(fstEqRaw (firstFrame p) q &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)))) a rest

private def advance (x : Bits) : Bits :=
  if removable (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) then
    delimit (firstFrame x) ++ afterFrame (afterFrame x)
  else x

private def valid (x : Bits) : Bool :=
  (afterFrame (advance^[(bitEncode x).length + 1] x)).isEmpty

private theorem polyValid : IsPolyTime valid := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  have hp : IsPolyTime advance := by
    apply polyIte _ (polyPack polyFirstFrame hb) (polyDecode polyEncode)
    unfold removable
    refine combine Bool.and (combine Bool.and (combine Bool.and ?_ ?_) ?_) ?_
    · exact polyNatLt (ha.comp polyFirstFrame) polyFirstFrame
    · exact polyNatLt (ha.comp polyAfterFrame) polyFirstFrame
    · exact polyNotB (polyNatEq (ha.comp polyFirstFrame) (ha.comp polyAfterFrame))
    · apply polyAllF _ ha hb
      exact polyNotB (combine Bool.and
        (polyFstEqRaw (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
        (polyNatEq (polyFirstFrame.comp polyAfterFrame) hb))
  refine ((hp.iterate 3 ?_).comp polyAfterFrame).comp polyIsEmpty
  intro x
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := length_frames x
  have := length_afterFrame_le (afterFrame x)
  unfold advance
  split
  · rw [List.length_append, length_delimit]
    omega
  · omega

private theorem removable_iff {a r : Bits} {e : ℕ × ℕ} {es : Arcs}
    (ha : bitDecode a = some e) (hr : bitDecode r = some es) (N : Bits) :
    removable N a r = true ↔
      (e.1 < decodeNat N ∧ e.2 < decodeNat N ∧ e.1 ≠ e.2) ∧ e ∉ es := by
  have hu : decodeNat (firstFrame a) = e.1 := Option.some.inj (decode_pair_fields ha).1
  have hv : decodeNat (afterFrame a) = e.2 := Option.some.inj (decode_pair_fields ha).2
  rw [removable, allF_decode hr (Q := fun f => decide (f ≠ e))]
  · have hn : (∀ f ∈ es, f ≠ e) ↔ e ∉ es :=
      ⟨fun h hmem => h _ hmem rfl, fun h _ hmem heq => h (heq ▸ hmem)⟩
    simp only [List.all_eq_true, decide_eq_true_eq, hn, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, hu, hv, ne_eq, and_assoc]
  · intro b f hf
    have h₁ : decodeNat (firstFrame b) = f.1 := Option.some.inj (decode_pair_fields hf).1
    have h₂ : decodeNat (afterFrame b) = f.2 := Option.some.inj (decode_pair_fields hf).2
    simp [fstEqRaw, hu, hv, h₁, h₂, Prod.ext_iff, eq_comm]

private theorem advance_iff (N : Bits) (bs : List Bits) {es : Arcs}
    (h : bitDecode (bs.map delimit).flatten = some es) (t : ℕ) (ht : bs.length ≤ t) :
    (afterFrame (advance^[t] (delimit N ++ (bs.map delimit).flatten))).isEmpty = true ↔
      WellFormed (decodeNat N, es) := by
  induction bs generalizing es t with
  | nil =>
    change some [] = some es at h
    obtain rfl := Option.some.inj h
    have he : advance (delimit N ++ []) = delimit N ++ [] := by
      simp only [advance, firstFrame_delimit, afterFrame_delimit, afterFrame_nil, ite_self]
    simp only [List.map_nil, List.flatten_nil, Function.iterate_fixed he, afterFrame_delimit]
    simp [WellFormed]
  | cons a bs ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      simp only [List.map_cons, List.flatten_cons] at h ⊢
      rw [decode_list_delimit] at h
      obtain ⟨e, ha, hm⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨es, hr, rfl⟩ := Option.map_eq_some_iff.mp hm
      have he := removable_iff ha hr N
      by_cases ok : removable N a (bs.map delimit).flatten = true
      · rw [Function.iterate_succ_apply]
        simp only [advance, firstFrame_delimit, afterFrame_delimit, ok, ite_true]
        rw [ih hr t (by simpa using ht)]
        obtain ⟨⟨hu, hv, hn⟩, hne⟩ := he.mp ok
        simp [WellFormed, hne, hu, hv, hn]
      · have stuck : advance (delimit N ++ (delimit a ++ (bs.map delimit).flatten)) =
            delimit N ++ (delimit a ++ (bs.map delimit).flatten) := by simp [advance, ok]
        rw [Function.iterate_fixed stuck, afterFrame_delimit]
        have ne : delimit a ++ (bs.map delimit).flatten ≠ [] := by
          intro hz
          have := congrArg List.length hz
          simp [length_delimit] at this
        simp only [List.isEmpty_iff, ne, false_iff]
        exact fun hw => ok (he.mpr ⟨hw.2 e List.mem_cons_self, (List.nodup_cons.mp hw.1).1⟩)

private theorem valid_iff {x : Bits} {i : KernelInstance} (hx : bitDecode x = some i) :
    valid x = true ↔ WellFormed i := by
  obtain ⟨n, es⟩ := i
  obtain ⟨N, E, rfl, hn, he⟩ := decoded_pair_parts hx
  have hn' : decodeNat N = n := Option.some.inj hn
  subst n
  have hd := he
  change (undelimitBlocks E).bind (List.mapM bitDecode) = some es at hd
  obtain ⟨bs, hb, -⟩ := Option.bind_eq_some_iff.mp hd
  have hl := blocks_length_le hb
  rw [blocks_decode_sound hb] at he hl ⊢
  apply advance_iff N bs he
  rw [length_bitEncode_bits, List.length_append]
  omega

/-! ### Bounded-depth search, with the visited vertices excluded -/

private def PathFrom (d : ℕ) (es : Arcs) (w : List ℕ) (u : ℕ) : Prop :=
  ∃ p : Fin (d + 1) → ℕ, p 0 = u ∧ Function.Injective p ∧ (∀ j, p j ∉ w) ∧
    ∀ j : Fin d, (p j.castSucc, p j.succ) ∈ es

private theorem pathFrom_succ (d : ℕ) (es : Arcs) (w : List ℕ) (u : ℕ) :
    PathFrom (d + 1) es w u ↔
      u ∉ w ∧ ∃ e ∈ es, e.1 = u ∧ PathFrom d es (u :: w) e.2 := by
  unfold PathFrom
  rw [Fin.exists_fin_succ_pi]
  simp only [Fin.cons_zero, Fin.cons_injective_iff, Set.mem_range, not_exists,
    List.mem_cons, not_or, forall_and]
  constructor
  · rintro ⟨_, p, rfl, ⟨hne, hi⟩, hm, hadj⟩
    rw [Fin.forall_fin_succ] at hadj hm
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc] at hadj hm
    exact ⟨hm.1, (_, p 0), hadj.1, rfl, p, rfl, hi, ⟨hne, hm.2⟩, hadj.2⟩
  · rintro ⟨hu, ⟨a, b⟩, he, ha, p, hb, hi, ⟨hne, hp⟩, ht⟩
    dsimp only at ha hb
    subst a b
    refine ⟨u, p, rfl, ⟨hne, hi⟩, ?_, ?_⟩
    · rw [Fin.forall_fin_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ] using And.intro hu hp
    · rw [Fin.forall_fin_succ]
      simpa only [Fin.castSucc_zero, ← Fin.succ_castSucc, Fin.cons_zero, Fin.cons_succ]
        using And.intro he ht

-- `d` counts remaining arcs. In the recursive call the context is the graph followed
-- by the new exclusion list, whose first entry is the source we are leaving.
private def search : ℕ → Bits → Bits → Bits → Bool
  | 0, _, W, u => !natMemRaw W u
  | d + 1, E, W, u => !natMemRaw W u && anyF (fun c a =>
      fstEqRaw (firstFrame (afterFrame c)) a &&
        search d (firstFrame c) (afterFrame c) (afterFrame a)) (delimit E ++ (delimit u ++ W)) E

private theorem polySearch (d : ℕ) {E W U : Bits → Bits} (he : IsPolyTime E)
    (hw : IsPolyTime W) (hu : IsPolyTime U) :
    IsPolyTime fun x => search d (E x) (W x) (U x) := by
  induction d generalizing E W U with
  | zero => exact polyNotB (polyNatMemRaw hw hu)
  | succ d ih =>
    simp only [search]
    refine combine Bool.and (polyNotB (polyNatMemRaw hw hu)) ?_
    apply polyAnyF _ (polyPack he (polyPack hu hw)) he
    have hc := polyFirstFrame.comp polyAfterFrame
    exact combine Bool.and (polyFstEqRaw (hc.comp polyFirstFrame) polyAfterFrame)
      (ih (polyFirstFrame.comp polyFirstFrame) hc (polyAfterFrame.comp polyAfterFrame))

private theorem search_iff (d : ℕ) {E W : Bits} {es : Arcs} {w : List ℕ}
    (he : bitDecode E = some es) (hw : bitDecode W = some w) (u : Bits) :
    search d E W u = true ↔ PathFrom d es w (decodeNat u) := by
  classical
  induction d generalizing W w u with
  | zero =>
    rw [search, natMemRaw_eq hw, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem]
    exact ⟨fun h => ⟨fun _ => decodeNat u, rfl, fun i j _ => by omega, fun _ => h,
      Fin.elim0⟩, fun ⟨p, hp, _, h, _⟩ => hp ▸ h 0⟩
  | succ d ih =>
    have hw' : bitDecode (delimit u ++ W) = some (decodeNat u :: w) := by
      rw [decode_list_delimit, hw]
      rfl
    rw [search, pathFrom_succ, natMemRaw_eq hw, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.contains_iff_mem, anyF_decode he (Q := fun e =>
        decide (e.1 = decodeNat u ∧ PathFrom d es (decodeNat u :: w) e.2))]
    · simp [List.any_eq_true]
    · intro a e ha
      have h₁ : decodeNat (firstFrame a) = e.1 := Option.some.inj (decode_pair_fields ha).1
      have h₂ : decodeNat (afterFrame a) = e.2 := Option.some.inj (decode_pair_fields ha).2
      rw [Bool.eq_iff_iff]
      simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
        fstEqRaw, decide_eq_true_eq, ih hw', h₁, h₂]

private def chosen (n : ℕ) (w : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => v.val ∉ w

private theorem mem_chosen {n : ℕ} {w : List ℕ} {v : Fin n} :
    v ∈ chosen n w ↔ v.val ∉ w := by simp [chosen]

private def forbidden (k : ℕ) (E W : Bits) : Bool :=
  anyF (fun c a => search (k - 1) (firstFrame c) (afterFrame c) (firstFrame a))
    (delimit E ++ W) E

private theorem forbidden_iff {k : ℕ} (hk : 2 ≤ k) {i : KernelInstance} (hi : WellFormed i)
    {E W : Bits} {w : List ℕ} (he : bitDecode E = some i.2) (hw : bitDecode W = some w) :
    forbidden k E W = true ↔ HasPathIn (Graph i) (chosen i.1 w) k := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [forbidden, anyF_decode he (Q := fun e => decide (PathFrom (d + 1) i.2 w e.1)),
    List.any_eq_true]
  · simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨e, he', p, hp, hinj, hmem, hadj⟩
      have bound (j : Fin (d + 2)) : p j < i.1 := by
        cases j using Fin.cases with
        | zero => rw [hp]; exact (hi.2 e he').1
        | succ j => exact (hi.2 _ (hadj j)).2.1
      refine ⟨fun j => ⟨p j, bound j⟩, fun _ _ h => hinj (congrArg Fin.val h),
        fun j => mem_chosen.mpr (hmem j), fun j hj => ?_⟩
      exact hadj ⟨j.val, Nat.lt_of_succ_lt_succ hj⟩
    · rintro ⟨p, hinj, hmem, hadj⟩
      refine ⟨_, hadj 0 (by simp), fun j => (p j).val, rfl, Fin.val_injective.comp hinj,
        fun j => mem_chosen.mp (hmem j), fun j => ?_⟩
      exact hadj j.castSucc (Nat.succ_lt_succ j.isLt)
  · intro a e ha
    have hu : decodeNat (firstFrame a) = e.1 := Option.some.inj (decode_pair_fields ha).1
    rw [firstFrame_delimit, afterFrame_delimit, Bool.eq_iff_iff, decide_eq_true_eq,
      search_iff _ he hw, hu]
    rfl

/-! ### Domination and the certificate bound -/

private def covers (E W : Bits) : Bool :=
  allF (fun c v => anyF (fun b a =>
    decide (decodeNat (afterFrame a) = decodeNat (firstFrame b)) &&
      !natMemRaw (afterFrame b) (firstFrame a)) (delimit v ++ afterFrame c) (firstFrame c))
    (delimit E ++ W) W

private theorem covers_iff {E W : Bits} {es : Arcs} {w : List ℕ}
    (he : bitDecode E = some es) (hw : bitDecode W = some w) :
    covers E W = true ↔ ∀ v ∈ w, ∃ e ∈ es, e.2 = v ∧ e.1 ∉ w := by
  classical
  rw [covers, allF_decode hw (Q := fun v => decide (∃ e ∈ es, e.2 = v ∧ e.1 ∉ w))]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  · intro b v hb
    have hv : decodeNat b = v := Option.some.inj hb
    rw [afterFrame_delimit, firstFrame_delimit,
      anyF_decode he (Q := fun e => decide (e.2 = v ∧ e.1 ∉ w))]
    · rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq]
    · intro a e ha
      have h₁ : decodeNat (firstFrame a) = e.1 := Option.some.inj (decode_pair_fields ha).1
      have h₂ : decodeNat (afterFrame a) = e.2 := Option.some.inj (decode_pair_fields ha).2
      simp [natMemRaw_eq hw, h₁, h₂, hv]

private def certificate (i : KernelInstance) (S : Finset (Fin i.1)) : List ℕ :=
  (i.2.map Prod.snd).filter fun v => decide (v ∉ S.image Fin.val)

private theorem short {x : Bits} {i : KernelInstance} (hx : bitDecode x = some i)
    (S : Finset (Fin i.1)) : (bitEncode (certificate i S)).length ≤ 4 * x.length := by
  have hs : (certificate i S).Sublist (i.2.map Prod.snd) := List.filter_sublist
  have hl := ListNatPair.projection_length_le (decode_pair_fields hx).2
  have ht := length_afterFrame_le x
  exact ((hs.map bitEncode).map delimit).flatten.length_le.trans (by
    change (bitEncode (i.2.map Prod.snd)).length ≤ _
    omega)

private theorem certificate_spec {i : KernelInstance} {S : Finset (Fin i.1)}
    (hi : WellFormed i) (hd : ∀ y ∉ S, ∃ x ∈ S, (Graph i).Adj x y) :
    chosen i.1 (certificate i S) = S ∧
      ∀ v ∈ certificate i S, ∃ e ∈ i.2, e.2 = v ∧ e.1 ∉ certificate i S := by
  have hmem (y : Fin i.1) : y.val ∈ certificate i S ↔ y ∉ S := by
    simp only [certificate, List.mem_filter, List.mem_map, decide_eq_true_eq,
      Finset.mem_image, Fin.val_inj, exists_eq_right]
    exact ⟨And.right, fun hy => ⟨by obtain ⟨x, _, h⟩ := hd y hy; exact ⟨_, h, rfl⟩, hy⟩⟩
  constructor
  · ext y
    simp [mem_chosen, hmem]
  · intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
    have hb : e.2 < i.1 := (hi.2 e he).2.1
    obtain ⟨x, hx, ha⟩ := hd ⟨e.2, hb⟩ ((hmem _).mp hv)
    exact ⟨_, ha, rfl, fun h => (hmem x).mp h hx⟩

/-! ### The verifier on arbitrary bit strings -/

private def verify (k : ℕ) (q : Bits × Bits) : Bool :=
  (bitDecode (α := KernelInstance) q.1).isSome && (bitDecode (α := List ℕ) q.2).isSome &&
    valid q.1 && covers (afterFrame q.1) q.2 && !forbidden k (afterFrame q.1) q.2

open Cslib.Complexity.PolynomialEncoding.StreamScan in
private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  refine polyFromRaw (f := fun s => verify k (unframeBits (firstFrame s),
    unframeBits (afterFrame s))) ?_ ?_
  · have h : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp h
    have hw := polyAfterFrame.comp h
    have he := hx.comp polyAfterFrame
    have hi : PolyDecodable KernelInstance := polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    unfold verify
    refine combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (hi _ hx) (polyDecodable_list polyDecodable_nat _ hw))
      (hx.comp polyValid)) ?_) (polyNotB ?_)
    · unfold covers
      apply polyAllF _ (polyPack he hw) hw
      apply polyAnyF _ (polyPack polyAfterFrame (polyFirstFrame.comp polyAfterFrame))
        (polyFirstFrame.comp polyFirstFrame)
      exact combine Bool.and (polyNatEq (polyAfterFrame.comp polyAfterFrame)
        (polyFirstFrame.comp polyFirstFrame)) (polyNotB (polyNatMemRaw
          (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)))
    · unfold forbidden
      apply polyAnyF _ (polyPack he hw) he
      exact polySearch _ (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
        (polyAfterFrame.comp polyFirstFrame)
  · rintro ⟨x, w⟩
    change verify k (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)),
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-- **k-PATH-FREE DOMINATING SET belongs to NP for every fixed `k ≥ 2`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem kPathFreeDominatingSet_mem_NP (k : ℕ) (_hk : 2 ≤ k) :
    kPathFreeDominatingSetDec k ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 4 * Polynomial.X, verify k, polyVerify k, fun x => ?_⟩
  cases hx : bitDecode (α := KernelInstance) x with
  | none => simp [kPathFreeDominatingSetDec, hx, verify]
  | some i =>
    have he := (decode_pair_fields hx).2
    simp only [kPathFreeDominatingSetDec, hx, decide_eq_true_eq, verify, Option.isSome_some,
      Bool.true_and, Bool.and_eq_true, valid_iff hx, Bool.not_eq_true', Bool.eq_false_iff]
    constructor
    · rintro ⟨hi, S, hd, hp⟩
      have hw := bitDecode_bitEncode (certificate i S)
      obtain ⟨hs, hc⟩ := certificate_spec hi hd
      refine ⟨bitEncode (certificate i S), by simpa using short hx S,
        ⟨⟨by rw [hw]; rfl, hi⟩, (covers_iff he hw).mpr hc⟩, ?_⟩
      exact fun h => hp (hs ▸ (forbidden_iff _hk hi he hw).mp h)
    · rintro ⟨W, -, ⟨⟨hd, hi⟩, hc⟩, hp⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hd
      refine ⟨hi, chosen i.1 w, ?_, mt (forbidden_iff _hk hi he hw).mpr hp⟩
      intro y hy
      have hy' : y.val ∈ w := by simpa [mem_chosen] using hy
      obtain ⟨e, hem, htar, hsrc⟩ := (covers_iff he hw).mp hc _ hy'
      refine ⟨⟨e.1, (hi.2 _ hem).1⟩, mem_chosen.mpr hsrc, ?_⟩
      change (e.1, y.val) ∈ i.2
      rwa [← htar, Prod.mk.eta]

end MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet
