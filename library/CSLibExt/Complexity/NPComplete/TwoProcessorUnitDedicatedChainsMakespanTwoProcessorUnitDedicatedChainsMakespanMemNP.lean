/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Finset.Card
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Two-processor unit dedicated chain scheduling belongs to NP

* `twoProcessorUnitDedicatedChainsMakespan_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open FrameLoop FrameCount StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

section Helpers

private abbrev Bits := List Bool
private abbrev Row := ℕ × ℕ
-- Each certificate row pairs a job index with its start time.
private abbrev Certificate := List Row

private def pack (p q : Bits) : Bits := delimit p ++ q

private theorem fst_pack (p q : Bits) : firstFrame (pack p q) = p :=
  firstFrame_delimit p q

private theorem snd_pack (p q : Bits) : afterFrame (pack p q) = q :=
  afterFrame_delimit p q

private theorem nat_decoded {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    decodeNat p = n := Option.some.inj h

private theorem row_decoded {p : Bits} {r : Row} (h : bitDecode p = some r) :
    decodeNat (firstFrame p) = r.1 ∧ decodeNat (afterFrame p) = r.2 := by
  obtain ⟨a, b⟩ := r
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact ⟨nat_decoded ha, nat_decoded hb⟩

private def eqNat (p q : Bits) : Bool := decide (decodeNat p = decodeNat q)

private def ltNat (p q : Bits) : Bool := decide (decodeNat p < decodeNat q)

private def sameBits (p q : Bits) : Bool :=
  !countCheck false (pack p (pack q [])) [true, true]

private theorem sameBits_spec (p q : Bits) : sameBits p q = true ↔ p = q := by
  have h : undelimitBlocks (pack p (pack q [])) = some [p, q] :=
    undelimitBlocks_flatten_delimit [p, q]
  by_cases hpq : p = q
  · subst q
    simp [sameBits, countCheck, h]
  · simp [sameBits, countCheck, h, hpq, Ne.symm hpq]

private theorem polyCount {p : Bits → Bits} (hp : IsPolyTime p) :
    IsPolyTime fun x => countCheck false (p x) [true, true] :=
  (polyPair hp (polyConst [true, true])).comp (isPolyTime_countCheck false)

private theorem polySameBits {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun x => sameBits (p x) (q x) :=
  polyNotB (polyCount (polyPack hp (polyPack hq (polyConst []))))

-- Disallow repeated payloads, and require any two payloads with a common key to be identical.
-- The second check compares decoded values, including when their payloads are noncanonical.
private def distinctKeys (clash : Bits → Bits → Bool) (xs : Bits) : Bool :=
  countCheck false xs [true, true] &&
    allF (fun src p => allF (fun a q => !clash a q || sameBits a q) p src) xs xs

private theorem polyDistinctKeys {clash : Bits → Bits → Bool}
    (hc : IsPolyTime fun x => clash (firstFrame x) (afterFrame x))
    {p : Bits → Bits} (hp : IsPolyTime p) :
    IsPolyTime fun x => distinctKeys clash (p x) := by
  have hpair := combine Bool.or (polyNotB hc) (polySameBits polyFirstFrame polyAfterFrame)
  have hrow : IsPolyTime fun x =>
      allF (fun a q => !clash a q || sameBits a q) (afterFrame x) (firstFrame x) :=
    polyAllF hpair polyAfterFrame polyFirstFrame
  exact combine Bool.and (polyCount hp)
    (polyAllF (P := fun src p => allF (fun a q => !clash a q || sameBits a q) p src) hrow hp hp)

private theorem distinctKeys_spec {α : Type} [BitstringEncoding α]
    {clash : Bits → Bits → Bool} {R : α → α → Prop} (hrefl : ∀ a, R a a)
    (hsymm : ∀ {a b}, R a b → R b a)
    (hc : ∀ {p q a b}, bitDecode p = some a → bitDecode q = some b →
      (clash p q = true ↔ R a b))
    {xs : Bits} {as : List α} (hd : bitDecode xs = some as) :
    distinctKeys clash xs = true ↔ as.Pairwise (fun a b => ¬ R a b) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hd
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hd
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hget (i : ℕ) (hi : i < ps.length) :
      bitDecode ps[i] = some (as[i]'(hf.length_eq ▸ hi)) :=
    hf.get hi (hf.length_eq ▸ hi)
  have hcount : countCheck false xs [true, true] = true ↔ ps.Nodup := by
    simp only [countCheck, hps, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
      List.length_cons, List.length_nil, List.nodup_iff_count_le_one]
    constructor
    · intro h p
      by_cases hp : p ∈ ps
      · have := h p hp
        omega
      · simp [List.count_eq_zero_of_not_mem hp]
    · intro h p _
      have := h p
      omega
  simp only [distinctKeys, Bool.and_eq_true, hcount, allF, hps, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', sameBits_spec]
  rw [List.pairwise_iff_getElem]
  constructor
  · rintro ⟨hn, hall⟩ i j hi hj hij hr
    have hi' : i < ps.length := hf.length_eq.symm ▸ hi
    have hj' : j < ps.length := hf.length_eq.symm ▸ hj
    have he := hall ps[i] (List.getElem_mem hi') ps[j] (List.getElem_mem hj')
    have ht := (hc (hget i hi') (hget j hj')).mpr hr
    have hpq := he.resolve_left (by simp [ht])
    exact (List.pairwise_iff_getElem.mp hn i j hi' hj' hij) hpq
  · intro h
    have hne (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length) (hij : i < j) :
        ¬ R (as[i]'(hf.length_eq ▸ hi)) (as[j]'(hf.length_eq ▸ hj)) :=
      h i j _ _ hij
    refine ⟨List.pairwise_iff_getElem.mpr (fun i j hi hj hij he => ?_), ?_⟩
    · have hd' := hget j hj
      rw [← he, hget i hi, Option.some.injEq] at hd'
      exact hne i j hi hj hij (hd' ▸ hrefl _)
    · intro p hp q hq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      rcases lt_trichotomy i j with hij | rfl | hji
      · left
        cases hv : clash ps[i] ps[j]
        · rfl
        · exact False.elim (hne i j hi hj hij ((hc (hget i hi) (hget j hj)).1 hv))
      · exact Or.inr rfl
      · left
        cases hv : clash ps[i] ps[j]
        · rfl
        · exact False.elim (hne j i hj hi hji (hsymm ((hc (hget i hi) (hget j hj)).1 hv)))

private def arcClash (p q : Bits) : Bool :=
  eqNat (firstFrame p) (firstFrame q) || eqNat (afterFrame p) (afterFrame q)

private def rowClash (p q : Bits) : Bool := eqNat (firstFrame p) (firstFrame q)

private theorem procDistinct {p : Bits} {ks : List ℕ} (hp : bitDecode p = some ks) :
    distinctKeys eqNat p = true ↔ ks.Nodup :=
  distinctKeys_spec (fun _ => rfl) Eq.symm
    (fun ha hb => by simp [eqNat, nat_decoded ha, nat_decoded hb]) hp

private theorem arcDistinct {p : Bits} {es : List Row} (hp : bitDecode p = some es) :
    distinctKeys arcClash p = true ↔
      es.Pairwise (fun a b => ¬ (a.1 = b.1 ∨ a.2 = b.2)) :=
  distinctKeys_spec (clash := arcClash) (R := fun a b : Row => a.1 = b.1 ∨ a.2 = b.2)
    (fun _ => Or.inl rfl) (fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    (fun ha hb => by
      obtain ⟨ha₁, ha₂⟩ := row_decoded ha
      obtain ⟨hb₁, hb₂⟩ := row_decoded hb
      simp [arcClash, eqNat, ha₁, ha₂, hb₁, hb₂]) hp

private theorem rowDistinct {p : Bits} {cs : Certificate} (hp : bitDecode p = some cs) :
    distinctKeys rowClash p = true ↔ (cs.map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact distinctKeys_spec (clash := rowClash) (R := fun a b : Row => a.1 = b.1)
    (fun _ => rfl) Eq.symm
    (fun ha hb => by simp [rowClash, eqNat, (row_decoded ha).1, (row_decoded hb).1]) hp

private def processorsOk (p : Bits) : Bool :=
  !p.isEmpty && distinctKeys eqNat p &&
    allF (fun _ k => ltNat k (encodeNat 2)) [] p

private def endpointsOk (fixs e : Bits) : Bool :=
  frameLt (firstFrame e) fixs && frameLt (afterFrame e) fixs

private def rowOk (c p : Bits) : Bool :=
  frameLt (firstFrame p) (firstFrame c) && ltNat (afterFrame p) (afterFrame c)

private def sameArc (p e : Bits) : Bool :=
  eqNat (firstFrame p) (firstFrame e) && eqNat (afterFrame p) (afterFrame e)

private def disjointProcessors (ps qs : Bits) : Bool :=
  allF (fun qs k => allF (fun k l => !eqNat k l) k qs) qs ps

-- The context contains the processor lists, arcs, and the first schedule row.
private def checkPair (c q : Bits) : Bool :=
  let fixs := firstFrame c
  let arcs := firstFrame (afterFrame c)
  let p := afterFrame (afterFrame c)
  let j := firstFrame p
  let k := firstFrame q
  (!anyF sameArc (pack j k) arcs || ltNat (afterFrame p) (afterFrame q)) &&
    (eqNat j k || !eqNat (afterFrame p) (afterFrame q) ||
      disjointProcessors (frameAt j fixs) (frameAt k fixs))

private def checkRowPairs (c p : Bits) : Bool :=
  allF checkPair (pack (firstFrame c) (pack (firstFrame (afterFrame c)) p))
    (afterFrame (afterFrame c))

private def checkRaw (m fixs bound arcs rows : Bits) : Bool :=
  (eqNat m (encodeNat 2) && ltNat (encodeNat 0) bound &&
    allF (fun _ p => processorsOk p) [] fixs) &&
  (distinctKeys arcClash arcs && allF endpointsOk fixs arcs) &&
  (all2 (fun _ _ _ => true) [] fixs rows && distinctKeys rowClash rows &&
    allF rowOk (pack fixs bound) rows) &&
  allF checkRowPairs (pack fixs (pack arcs rows)) rows

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TwoProcessorUnitDedicatedChainsInstance) q.1).isSome &&
  (bitDecode (α := Certificate) q.2).isSome &&
  checkRaw (firstFrame (firstFrame q.1)) (firstFrame (afterFrame (firstFrame q.1)))
    (afterFrame (afterFrame (firstFrame q.1))) (afterFrame q.1) q.2

private theorem polyCheck {M F B E W : Bits → Bits}
    (hm : IsPolyTime M) (hf : IsPolyTime F) (hb : IsPolyTime B)
    (he : IsPolyTime E) (hw : IsPolyTime W) :
    IsPolyTime fun x => checkRaw (M x) (F x) (B x) (E x) (W x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have z := polyConst []
  have two := polyConst (encodeNat 2)
  have proc : IsPolyTime processorsOk := by
    have idp : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
    exact combine Bool.and (combine Bool.and (polyNotB polyIsEmpty)
      (polyDistinctKeys (clash := eqNat) (polyNatEq f a) idp))
      (polyAllF (P := fun _ k => ltNat k (encodeNat 2)) (polyNatLt a two) z idp)
  have procs := polyAllF (P := fun _ p => processorsOk p) (a.comp proc) z hf
  have ends : IsPolyTime fun x => endpointsOk (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyFrameLt (a.comp f) f) (polyFrameLt (a.comp a) f)
  have row : IsPolyTime fun x => rowOk (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyFrameLt (a.comp f) (f.comp f)) (polyNatLt (a.comp a) (f.comp a))
  have arc : IsPolyTime fun x => arcClash (firstFrame x) (afterFrame x) :=
    combine Bool.or (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  have edge : IsPolyTime fun x => sameArc (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  have disj := polyAllF (P := fun k l => !eqNat k l) (polyNotB (polyNatEq f a)) a f
  have p := (f.comp a).comp a
  have q := a
  have j := p.comp f
  have k := q.comp f
  have t := p.comp a
  have u := q.comp a
  have fixs := f.comp f
  have arcs := (f.comp a).comp f
  have pair : IsPolyTime fun x => checkPair (firstFrame x) (afterFrame x) :=
    combine Bool.and
      (combine Bool.or (polyNotB (polyAnyF edge (polyPack j k) arcs)) (polyNatLt t u))
      (combine Bool.or (combine Bool.or (polyNatEq j k) (polyNotB (polyNatEq t u)))
        (polyAllF (P := fun qs k => allF (fun k l => !eqNat k l) k qs)
          disj (polyFrameAt k fixs) (polyFrameAt j fixs)))
  have rowPairs : IsPolyTime fun x => checkRowPairs (firstFrame x) (afterFrame x) :=
    polyAllF (P := checkPair) pair
      (polyPack (f.comp f) (polyPack ((f.comp a).comp f) a)) ((f.comp a).comp a)
  have pairs := polyAllF (P := checkRowPairs) rowPairs (polyPack hf (polyPack he hw)) hw
  have trivialCheck : IsPolyTime (fun _ : Bits => true) := polyHead (polyConst [true])
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyNatEq hm two) (polyNatLt (polyConst []) hb)) procs)
    (combine Bool.and (polyDistinctKeys arc he) (polyAllF ends hf he)))
    (combine Bool.and (combine Bool.and
      (polyAll2 (P := fun _ _ _ => true) trivialCheck z hf hw)
      (polyDistinctKeys (clash := rowClash) (polyNatEq (f.comp f) (a.comp f)) hw))
      (polyAllF row (polyPack hf hb) hw))) pairs

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hr := polyDecodable_prod hn hn
  have hi : PolyDecodable TwoProcessorUnitDedicatedChainsInstance :=
    polyDecodable_prod (polyDecodable_prod hn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn))
        (polyDecodable_list hr)
  have hc : PolyDecodable Certificate := polyDecodable_list hr
  have hbase := hx.comp polyFirstFrame
  have htail := hbase.comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheck (hbase.comp polyFirstFrame) (htail.comp polyFirstFrame)
      (htail.comp polyAfterFrame) (hx.comp polyAfterFrame) hw)
  apply polyFromRaw h
  rintro ⟨x, w⟩
  simp [verify, Function.comp_def, show bitEncode (x, w) =
    delimit (bitEncode x) ++ bitEncode w from rfl, unframeBits_encode]

private theorem allF_spec {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → Prop} {c x : Bits} {as : List α} (h : bitDecode x = some as)
    (hP : ∀ b a, a ∈ as → bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hrel := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [allF, hb]
  clear h hb hm
  induction hrel with
  | nil => simp
  | cons ha _ ih =>
    rw [List.all_cons, Bool.and_eq_true, List.forall_mem_cons]
    exact and_congr (hP _ _ (by simp) ha) (ih fun b a ha' => hP b a (by simp [ha']))

private theorem allF_dep_spec {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c x : Bits} {as : List α} (h : bitDecode x = some as)
    {Q : ∀ a, a ∈ as → Prop}
    (hP : ∀ b a (ha : a ∈ as), bitDecode b = some a → (P c b = true ↔ Q a ha)) :
    allF P c x = true ↔ ∀ a (ha : a ∈ as), Q a ha := by
  have hf := allF_spec (P := P) (c := c) (Q := fun a => ∀ ha, Q a ha) h fun b a ha hd => by
    rw [forall_prop_of_true ha]
    exact hP b a ha hd
  exact hf.trans ⟨fun hp a ha => hp a ha ha, fun hp a _ ha => hp a ha⟩

private theorem decoded_empty {α : Type} [BitstringEncoding α] {p : Bits} {xs : List α}
    (h : bitDecode p = some xs) : p.isEmpty = true ↔ xs = [] := by
  constructor
  · intro hp
    have he : p = [] := List.isEmpty_iff.mp hp
    subst p
    exact (Option.some.inj h).symm
  · rintro rfl
    change (undelimitBlocks p).bind (List.mapM bitDecode) = some [] at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := length_eq_of_mapM_eq_some bitDecode hm
    have he : bs = [] := List.length_eq_zero_iff.mp hl.symm
    subst bs
    rw [blocks_decode_sound hb]
    rfl

private theorem processorsOk_spec {p : Bits} {ks : List ℕ} (hp : bitDecode p = some ks) :
    processorsOk p = true ↔ ks ≠ [] ∧ ks.Nodup ∧ ∀ k ∈ ks, k < 2 := by
  have hks : allF (fun _ k => ltNat k (encodeNat 2)) [] p = true ↔ ∀ k ∈ ks, k < 2 :=
    allF_spec hp (fun _ _ _ hk => by simp [ltNat, nat_decoded hk, decode_encodeNat])
  have hne : (!p.isEmpty) = true ↔ ks ≠ [] := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr (decoded_empty hp)
  simp only [processorsOk, Bool.and_eq_true, hne, procDistinct hp, hks, and_assoc]

private theorem checkPair_spec {f e p q : Bits} {fixs : List (List ℕ)} {arcs : List Row}
    {a b : Row} (hf : bitDecode f = some fixs) (he : bitDecode e = some arcs)
    (hp : bitDecode p = some a) (hq : bitDecode q = some b)
    (ha : a.1 < fixs.length) (hb : b.1 < fixs.length) :
    checkPair (pack f (pack e p)) q = true ↔
      (((a.1, b.1) ∈ arcs → a.2 < b.2) ∧
        (a.1 ≠ b.1 → (∃ k ∈ fixs[a.1], k ∈ fixs[b.1]) → a.2 ≠ b.2)) := by
  obtain ⟨ha₁, ha₂⟩ := row_decoded hp
  obtain ⟨hb₁, hb₂⟩ := row_decoded hq
  have hfa := frameAt_decode (j := firstFrame p) hf (ha₁.symm ▸ ha)
  have hfb := frameAt_decode (j := firstFrame q) hf (hb₁.symm ▸ hb)
  have hfa' : bitDecode (frameAt (firstFrame p) f) = some fixs[a.1] := by simpa [ha₁] using hfa
  have hfb' : bitDecode (frameAt (firstFrame q) f) = some fixs[b.1] := by simpa [hb₁] using hfb
  have harc : anyF sameArc (pack (firstFrame p) (firstFrame q)) e = true ↔
      (a.1, b.1) ∈ arcs := by
    rw [anyF_decode (Q := fun r => decide ((a.1, b.1) = r)) he]
    · simp [List.any_eq_true]
    · intro x r hr
      obtain ⟨hr₁, hr₂⟩ := row_decoded hr
      simp [sameArc, fst_pack, snd_pack, eqNat, ha₁, hb₁, hr₁, hr₂, Prod.ext_iff]
  have hd : disjointProcessors (frameAt (firstFrame p) f) (frameAt (firstFrame q) f) = true ↔
      ∀ k ∈ fixs[a.1], ∀ l ∈ fixs[b.1], k ≠ l := by
    apply allF_spec hfa'
    intro x k _ hk
    apply allF_spec hfb'
    intro y l _ hl
    simp [eqNat, nat_decoded hk, nat_decoded hl]
  have hnoArc : (!anyF sameArc (pack (firstFrame p) (firstFrame q)) e) = true ↔
      (a.1, b.1) ∉ arcs := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr harc
  simp only [checkPair, fst_pack, snd_pack, Bool.and_eq_true, Bool.or_eq_true, hnoArc,
    ltNat, eqNat, not_decide_eq_true, decide_eq_true_eq, ha₁, ha₂, hb₁, hb₂, hd]
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨fun he' => hs.resolve_left (fun h => h he'), ?_⟩
    rintro hj ⟨k, hka, hkb⟩
    rcases ht with (he' | ht') | h'
    · exact (hj he').elim
    · exact ht'
    · exact (h' k hka k hkb rfl).elim
  · rintro ⟨hs, ht⟩
    classical
    refine ⟨or_iff_not_imp_left.mpr (fun h => hs (not_not.mp h)), ?_⟩
    by_cases h : a.1 = b.1
    · exact Or.inl (Or.inl h)
    · by_cases h' : a.2 = b.2
      · refine Or.inr fun k hk l hl hkl => ?_
        subst l
        exact ht h ⟨k, hk, hl⟩ h'
      · exact Or.inl (Or.inr h')

private def CertificateValid (fixs : List (List ℕ)) (bound : ℕ) (arcs cs : List Row) : Prop :=
  ∃ h : ∀ a ∈ cs, a.1 < fixs.length ∧ a.2 < bound,
    cs.length = fixs.length ∧ (cs.map Prod.fst).Nodup ∧
      ∀ a (ha : a ∈ cs) b (hb : b ∈ cs),
        ((a.1, b.1) ∈ arcs → a.2 < b.2) ∧
        (a.1 ≠ b.1 → (∃ k ∈ fixs[a.1]'((h a ha).1), k ∈ fixs[b.1]'((h b hb).1)) →
          a.2 ≠ b.2)

private theorem arcs_pairwise {es : List Row} :
    es.Pairwise (fun a b => ¬ (a.1 = b.1 ∨ a.2 = b.2)) ↔
      es.Nodup ∧ (∀ a ∈ es, ∀ b ∈ es, a.1 = b.1 → a = b) ∧
        (∀ a ∈ es, ∀ b ∈ es, a.2 = b.2 → a = b) := by
  constructor
  · intro h
    refine ⟨h.imp (fun hab eq => hab (Or.inl (congrArg Prod.fst eq))), ?_, ?_⟩
    · intro a ha b hb he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (List.pairwise_iff_getElem.mp h i j hi hj hij (Or.inl he)).elim
      · rfl
      · exact (List.pairwise_iff_getElem.mp h j i hj hi hji (Or.inl he.symm)).elim
    · intro a ha b hb he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (List.pairwise_iff_getElem.mp h i j hi hj hij (Or.inr he)).elim
      · rfl
      · exact (List.pairwise_iff_getElem.mp h j i hj hi hji (Or.inr he.symm)).elim
  · rintro ⟨hn, h₁, h₂⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij hh
    have hne := List.pairwise_iff_getElem.mp hn i j hi hj hij
    exact hne (hh.elim (h₁ _ (List.getElem_mem hi) _ (List.getElem_mem hj))
      (h₂ _ (List.getElem_mem hi) _ (List.getElem_mem hj)))

private theorem checkRaw_spec {m f k e w : Bits} {n bound : ℕ} {fixs : List (List ℕ)}
    {arcs cs : List Row} (hm : bitDecode m = some n) (hf : bitDecode f = some fixs)
    (hk : bitDecode k = some bound) (he : bitDecode e = some arcs)
    (hw : bitDecode w = some cs) :
    checkRaw m f k e w = true ↔
      (n = 2 ∧ 0 < bound ∧ ∀ ps ∈ fixs, ps ≠ [] ∧ ps.Nodup ∧ ∀ p ∈ ps, p < 2) ∧
      (arcs.Nodup ∧ (∀ a ∈ arcs, ∀ b ∈ arcs, a.1 = b.1 → a = b) ∧
        (∀ a ∈ arcs, ∀ b ∈ arcs, a.2 = b.2 → a = b)) ∧
      (∀ a ∈ arcs, a.1 < fixs.length ∧ a.2 < fixs.length) ∧
      CertificateValid fixs bound arcs cs := by
  have hlen : all2 (fun _ _ _ => true) [] f w = true ↔ cs.length = fixs.length := by
    rw [all2_decode (Q := fun _ _ => true) hf hw (fun _ _ _ _ _ _ => rfl)]
    simpa only [Bool.and_eq_true, List.all_eq_true, implies_true, and_true,
      decide_eq_true_eq] using (eq_comm : fixs.length = cs.length ↔ cs.length = fixs.length)
  have hr : allF rowOk (pack f k) w = true ↔ ∀ a ∈ cs, a.1 < fixs.length ∧ a.2 < bound := by
    apply allF_spec hw
    intro p a _ hp
    obtain ⟨ha₁, ha₂⟩ := row_decoded hp
    simp [rowOk, fst_pack, snd_pack, frameLt_decode hf, ltNat, ha₁, ha₂, nat_decoded hk]
  have hp : allF (fun _ p => processorsOk p) [] f = true ↔
      ∀ ps ∈ fixs, ps ≠ [] ∧ ps.Nodup ∧ ∀ p ∈ ps, p < 2 :=
    allF_spec hf fun _ _ _ hp => processorsOk_spec hp
  have he' : allF endpointsOk f e = true ↔ ∀ a ∈ arcs, a.1 < fixs.length ∧ a.2 < fixs.length := by
    apply allF_spec he
    intro p a _ h
    obtain ⟨ha₁, ha₂⟩ := row_decoded h
    simp [endpointsOk, frameLt_decode hf, ha₁, ha₂]
  simp only [checkRaw, Bool.and_eq_true, eqNat, ltNat, decide_eq_true_eq, nat_decoded hm,
    nat_decoded hk, decode_encodeNat, hp, arcDistinct he, arcs_pairwise, he', hlen,
    rowDistinct hw, hr]
  let pairs := allF checkRowPairs (pack f (pack e w)) w
  have hs (h : ∀ a ∈ cs, a.1 < fixs.length ∧ a.2 < bound) :
      pairs = true ↔ ∀ a (ha : a ∈ cs) b (hb : b ∈ cs),
        ((a.1, b.1) ∈ arcs → a.2 < b.2) ∧
        (a.1 ≠ b.1 → (∃ j ∈ fixs[a.1]'((h a ha).1), j ∈ fixs[b.1]'((h b hb).1)) →
          a.2 ≠ b.2) := by
    apply allF_dep_spec (P := checkRowPairs) (c := pack f (pack e w)) hw
    intro p a ha hpa
    simp only [checkRowPairs, fst_pack, snd_pack]
    exact allF_dep_spec hw fun q b hb hqb => checkPair_spec hf he hpa hqb (h a ha).1 (h b hb).1
  constructor
  · rintro ⟨⟨⟨⟨⟨hm', hk'⟩, hp'⟩, ⟨harcs, hends⟩⟩, ⟨⟨hlen', hn⟩, hbound⟩⟩, hpairs⟩
    exact ⟨⟨hm', hk', hp'⟩, harcs, hends, hbound, hlen', hn, (hs hbound).mp hpairs⟩
  · rintro ⟨⟨hm', hk', hp'⟩, harcs, hends, hbound, hlen', hn, hpairs⟩
    exact ⟨⟨⟨⟨⟨hm', hk'⟩, hp'⟩, ⟨harcs, hends⟩⟩, ⟨⟨hlen', hn⟩, hbound⟩⟩,
      (hs hbound).mpr hpairs⟩

private theorem mem_rows {cs : List Row} {n : ℕ} (hl : cs.length = n)
    (hn : (cs.map Prod.fst).Nodup) (hb : ∀ a ∈ cs, a.1 < n) (j : Fin n) :
    ∃ t, (j.val, t) ∈ cs := by
  have hsub : (cs.map Prod.fst).toFinset ⊆ Finset.range n := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact Finset.mem_range.mpr (hb a ha)
  have he := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range, List.toFinset_card_of_nodup hn, List.length_map, hl])
  have hj : j.val ∈ (cs.map Prod.fst).toFinset := he ▸ Finset.mem_range.mpr j.isLt
  simp only [List.mem_toFinset, List.mem_map] at hj
  obtain ⟨⟨a, t⟩, ha, hja⟩ := hj
  exact ⟨t, hja ▸ ha⟩

private theorem acyclic_of_increasing {n : ℕ} {arcs : List Row} {s : Fin n → ℕ}
    (hb : ∀ a ∈ arcs, a.1 < n ∧ a.2 < n)
    (hs : ∀ j j' : Fin n, (j.val, j'.val) ∈ arcs → s j < s j') :
    ∀ i, ¬ Relation.TransGen (fun i j => (i, j) ∈ arcs) i i := by
  let t (j : ℕ) := if hj : j < n then s ⟨j, hj⟩ else 0
  have hlt {a b} (h : Relation.TransGen (fun i j => (i, j) ∈ arcs) a b) : t a < t b := by
    induction h with
    | single h =>
      obtain ⟨ha, hb'⟩ := hb _ h
      simpa [t, ha, hb'] using hs ⟨_, ha⟩ ⟨_, hb'⟩ h
    | tail _ h ih =>
      obtain ⟨ha, hb'⟩ := hb _ h
      exact ih.trans (by simpa [t, ha, hb'] using hs ⟨_, ha⟩ ⟨_, hb'⟩ h)
  exact fun i hi => (Nat.lt_irrefl (t i)) (hlt hi)

private theorem certificate_sound {fixs : List (List ℕ)} {bound : ℕ} {arcs cs : List Row}
    (he : ∀ a ∈ arcs, a.1 < fixs.length ∧ a.2 < fixs.length)
    (h : CertificateValid fixs bound arcs cs) :
    TwoProcessorUnitDedicatedChainsMakespanFeasible ((2, fixs, bound), arcs) ∧
      ∀ i, ¬ Relation.TransGen (fun i j => (i, j) ∈ arcs) i i := by
  classical
  obtain ⟨hb, hl, hn, hp⟩ := h
  have hr := mem_rows hl hn (fun a ha => (hb a ha).1)
  let s (j : Fin fixs.length) := (hr j).choose
  have hs (j : Fin fixs.length) : (j.val, s j) ∈ cs := (hr j).choose_spec
  have hprec (j k : Fin fixs.length) (hjk : (j.val, k.val) ∈ arcs) : s j < s k :=
    (hp _ (hs j) _ (hs k)).1 hjk
  refine ⟨⟨s, ⟨?_, fun j k h => Nat.succ_le_of_lt (hprec j k h)⟩,
    fun j => Nat.succ_le_of_lt (hb _ (hs j)).2⟩, acyclic_of_increasing he hprec⟩
  intro j k hjk hshare
  have hne := (hp _ (hs j) _ (hs k)).2 (fun eq => hjk (Fin.ext eq)) hshare
  omega

private def certificateOf {n : ℕ} (s : Fin n → ℕ) : Certificate :=
  List.ofFn fun j => (j.val, s j)

private theorem certificate_complete {i : TwoProcessorUnitDedicatedChainsInstance}
    {s : Fin i.1.2.1.length → ℕ} (hs : IsSchedule i s) (hb : ∀ j, s j + 1 ≤ i.1.2.2) :
    CertificateValid i.1.2.1 i.1.2.2 i.2 (certificateOf s) := by
  have hm {r : Row} (hr : r ∈ certificateOf s) :
      ∃ j : Fin i.1.2.1.length, (j.val, s j) = r := by
    simpa only [certificateOf, List.mem_ofFn] using hr
  refine ⟨fun a ha => ?_, by simp [certificateOf], ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := hm ha
    exact ⟨j.isLt, Nat.lt_of_succ_le (hb j)⟩
  · simp only [certificateOf, List.map_ofFn]
    exact List.nodup_ofFn.mpr Fin.val_injective
  · intro a ha b hb'
    obtain ⟨j, rfl⟩ := hm ha
    obtain ⟨k, rfl⟩ := hm hb'
    refine ⟨fun h => Nat.lt_of_succ_le (hs.2 j k h), ?_⟩
    intro hjk hshare
    have h := hs.1 j k (fun eq => hjk (congrArg Fin.val eq)) hshare
    omega

private theorem length_certificate {x : Bits} {i : TwoProcessorUnitDedicatedChainsInstance}
    (hx : bitDecode x = some i) {s : Fin i.1.2.1.length → ℕ}
    (h : ∀ j, s j + 1 ≤ i.1.2.2) :
    (bitEncode (certificateOf s)).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨i, arcs⟩ := i
  obtain ⟨m, fixs, k⟩ := i
  obtain ⟨base, ax, rfl, hb, -⟩ := decoded_pair_parts hx
  obtain ⟨mp, rest, rfl, -, hr⟩ := decoded_pair_parts hb
  obtain ⟨fp, kp, rfl, hf, hk⟩ := decoded_pair_parts hr
  have hfix := decoded_list_length_le hf
  have hk' : k.size ≤ kp.length + 1 := by
    rw [← nat_decoded hk, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le kp
  set n := (delimit (delimit mp ++ (delimit fp ++ kp)) ++ ax).length
  have hflen : fixs.length ≤ n := by
    simp only [n, List.length_append, length_delimit]
    omega
  have hksize : k.size ≤ n + 1 := by
    simp only [n, List.length_append, length_delimit]
    omega
  have hsize (a : Row) (ha : a ∈ certificateOf s) : a.1.size ≤ n + 1 ∧ a.2.size ≤ n + 1 := by
    simp only [certificateOf, List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    have hj : j.val < fixs.length := j.isLt
    have hs : s j + 1 ≤ k := h j
    exact ⟨(Nat.size_le.mpr (hj.trans Nat.lt_two_pow_self)).trans (by omega),
      (Nat.size_le_size (show s j ≤ k by omega)).trans hksize⟩
  have hlen (cs : Certificate) (hc : ∀ a ∈ cs, a.1.size ≤ n + 1 ∧ a.2.size ≤ n + 1) :
      (bitEncode cs).length ≤ cs.length * (6 * (n + 1) + 3) := by
    induction cs with
    | nil => exact Nat.zero_le _
    | cons a cs ih =>
      have ha := hc a (by simp)
      have ht := ih fun b hb => hc b (by simp [hb])
      change (delimit (bitEncode a) ++ bitEncode cs).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
        List.length_cons, Nat.add_mul]
      omega
  refine (hlen _ hsize).trans ?_
  rw [certificateOf, List.length_ofFn]
  exact (Nat.mul_le_mul hflen (show 6 * (n + 1) + 3 ≤ 9 * (n + 1) by omega)).trans (by
    rw [pow_two]
    nlinarith)

end Helpers

/-- **DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|C_max` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitDedicatedChainsMakespan_mem_NP :
    twoProcessorUnitDedicatedChainsMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TwoProcessorUnitDedicatedChainsInstance) x with
  | none => simp [twoProcessorUnitDedicatedChainsMakespanDec, verify, hx]
  | some i =>
    obtain ⟨⟨m, fixs, bound⟩, arcs⟩ := i
    obtain ⟨hb, he⟩ := decode_pair_fields hx
    obtain ⟨hm, hr⟩ := decode_pair_fields hb
    obtain ⟨hf, hk⟩ := decode_pair_fields hr
    simp only [twoProcessorUnitDedicatedChainsMakespanDec, hx, decide_eq_true_eq]
    have hv (w : Bits) {cs : Certificate} (hw : bitDecode w = some cs) :=
      checkRaw_spec hm hf hk he hw
    constructor
    · rintro ⟨⟨⟨-, hprocs, hk'⟩, rfl, hchain⟩, s, hs, hbound⟩
      refine ⟨bitEncode (certificateOf s), ?_, ?_⟩
      · simpa using length_certificate hx hbound
      · rw [verify, hx, bitDecode_bitEncode]
        simp only [Option.isSome_some, Bool.true_and]
        apply (hv _ (bitDecode_bitEncode _)).mpr
        exact ⟨⟨rfl, hk', hprocs⟩, ⟨hchain.1, hchain.2.2.1, hchain.2.2.2.1⟩,
          hchain.2.1, certificate_complete hs hbound⟩
    · rintro ⟨w, -, hw⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hc] at hw
      | some cs =>
        rw [verify, hx, hc] at hw
        simp only [Option.isSome_some, Bool.true_and] at hw
        obtain ⟨⟨rfl, hk', hp⟩, ⟨hn, h₁, h₂⟩, hends, hs⟩ := (hv w hc).mp hw
        obtain ⟨hfeas, hac⟩ := certificate_sound hends hs
        exact ⟨⟨⟨Nat.zero_lt_succ 1, hp, hk'⟩, rfl, hn, hends, h₁, h₂, hac⟩, hfeas⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan
