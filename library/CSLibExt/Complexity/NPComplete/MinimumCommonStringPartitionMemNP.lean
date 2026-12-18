/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCommonStringPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# MINIMUM COMMON STRING PARTITION belongs to NP

A certificate is a triple `(P, Q, τ)`: the blocks `P` of `A`, the blocks `Q` of `B`, and for each
block of `Q` the index in `P` of a block equal to it. The check `check i c` asks that `P`
concatenates to `A` and `Q` to `B`, that `P` has at most `K` blocks, as many as `Q`, and that `τ`
lists distinct indices of blocks of `P`, one for each block of `Q`, with the block of `Q` equal
to the block of `P` at its index. Then `τ` is a permutation of the indices of `P`, so `Q` is a
permutation of `P`, and the concatenations `A` and `B` are permutations of each other.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  common partition of at most `K` blocks, and a common partition of at most `K` blocks passes,
  with the index list of a bijection between the positions of its blocks. For a common partition
  without empty blocks, the certificate is at most `10 (|x| + 1)²` bits long on an encoding `x`
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the indices made canonical
  first, and the removal of one level of frames (`polyVerify`); `checkRaw_eq` relates it to
  `check`.
* `minimumCommonStringPartition_mem_NP`: MINIMUM COMMON STRING PARTITION belongs to NP.

`natStep`, `natFinish`, `scan_nat_aux`, `scan_nat` and `unframeBits_frames` are copied from the
private helpers of the same names in `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and
`verify`, `decodeNat_eq_of_decode`, `verify_of_decode_none_left` and
`verify_of_decode_none_right` from those in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: the blocks `P` of `A`, the blocks `Q` of `B`, and for each block of `Q` the
index in `P` of a block equal to it. -/
private abbrev Certificate := List (List ℕ) × List (List ℕ) × List ℕ

/-- The check of a certificate `(P, Q, τ)` against a decoded instance `(A, B, K)`. -/
private def check (i : MinimumCommonStringPartitionInstance) (c : Certificate) : Bool :=
  decide (c.1.flatten = i.1) && decide (c.2.1.flatten = i.2.1) && decide (c.1.length ≤ i.2.2) &&
    decide (c.1.length = c.2.1.length) && c.2.2.all (fun t => decide (c.2.2.count t < 2)) &&
    (decide (c.2.2.length = c.2.1.length) &&
      (c.2.2.zip c.2.1).all fun p => decide (p.1 < c.1.length) && decide (c.1.getD p.1 [] = p.2))

private theorem zip_getElem_mem {X Y : Type} {l₁ : List X} {l₂ : List Y} {k : ℕ}
    (h₁ : k < l₁.length) (h₂ : k < l₂.length) : (l₁[k], l₂[k]) ∈ l₁.zip l₂ := by
  have hk : k < (l₁.zip l₂).length := by simp [h₁, h₂]
  have h := List.getElem_mem hk
  rwa [List.getElem_zip] at h

-- The public `Cslib.Complexity.Karp.EmitClique.map_getD_range`, restated here: its module, the
-- emitter machine of the reduction from SAT to CLIQUE, would add 27 modules to the imports.
private theorem map_getD_range {X : Type} (l : List X) (d : X) :
    (List.range l.length).map (fun t => l.getD t d) = l := by
  apply List.ext_getElem (by simp)
  intro n h₁ h₂
  simp [List.getElem?_eq_getElem h₂]

/-- **Soundness.** A passing certificate gives a well-formed instance with a common partition of
at most `K` blocks. -/
private theorem check_sound {i : MinimumCommonStringPartitionInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinimumCommonStringPartitionFeasible i := by
  obtain ⟨A, B, K⟩ := i
  obtain ⟨P, Q, τ⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hA, hB⟩, hK⟩, hPQ⟩, hcount⟩, hτQ, hzip⟩ := h
  have hnodup : τ.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro t
    by_cases ht : t ∈ τ
    · have := hcount t ht
      omega
    · rw [List.count_eq_zero_of_not_mem ht]
      omega
  have hlt : ∀ t ∈ τ, t < P.length := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    exact (hzip _ (zip_getElem_mem hk (by omega))).1
  have hperm : τ.Perm (List.range P.length) := by
    have hsub : τ.Subperm (List.range P.length) :=
      hnodup.subperm fun t ht => List.mem_range.2 (hlt t ht)
    exact hsub.perm_of_length_le (by simp; omega)
  have hQ : Q = τ.map fun t => P.getD t [] := by
    apply List.ext_getElem (by simp; omega)
    intro k h₁ h₂
    have h := (hzip _ (zip_getElem_mem (by simpa using h₂) h₁)).2
    simp only at h
    rw [List.getElem_map, h]
  have hQP : Q.Perm P := by
    rw [hQ]
    conv_rhs => rw [← map_getD_range P []]
    exact hperm.map _
  refine ⟨?_, P, Q, hA, hB, hQP, hK⟩
  change A.Perm B
  rw [← hA, ← hB]
  exact hQP.flatten.symm

/-- The certificate of a common partition `⟨P, Q⟩`: its blocks `P` and `Q`, and the index list of
a bijection between the positions of the blocks of `Q` and of `P` that keeps each block. -/
private def certificateOf (P Q : List (List ℕ)) (h : Q.Perm P) : Certificate :=
  (P, Q, List.ofFn fun k : Fin Q.length => (h.idxBij k : ℕ))

private theorem nodup_index (P Q : List (List ℕ)) (h : Q.Perm P) :
    (List.ofFn fun k : Fin Q.length => (h.idxBij k : ℕ)).Nodup := by
  rw [List.nodup_ofFn]
  intro a b hab
  exact h.idxBij_injective (Fin.ext hab)

/-- **Completeness.** A common partition of at most `K` blocks passes. -/
private theorem check_complete {P Q : List (List ℕ)} {A B : List ℕ} {K : ℕ}
    (hA : P.flatten = A) (hB : Q.flatten = B) (hQP : Q.Perm P) (hK : P.length ≤ K) :
    check (A, B, K) (certificateOf P Q hQP) = true := by
  rw [check]
  dsimp only [certificateOf]
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.length_ofFn]
  refine ⟨⟨⟨⟨⟨decide_eq_true hA, decide_eq_true hB⟩, decide_eq_true hK⟩,
    decide_eq_true hQP.length_eq.symm⟩, fun t _ => decide_eq_true ?_⟩, trivial, fun p hp => ?_⟩
  · have := List.nodup_iff_count_le_one.1 (nodup_index P Q hQP) t
    omega
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hk' : k < Q.length := by simpa using hk
    simp only [List.getElem_zip, List.getElem_ofFn]
    refine ⟨decide_eq_true (hQP.idxBij ⟨k, hk'⟩).isLt, decide_eq_true ?_⟩
    rw [List.getD_eq_getElem _ _ (hQP.idxBij ⟨k, hk'⟩).isLt]
    exact hQP.getElem_idxBij_eq_getElem ⟨k, hk'⟩

/-! ### The check on raw bit strings -/

/-- Two binary natural numbers with the same value, read on `delimit c ++ delimit a ++ b`. -/
private def natEqRaw (_ a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)

/-- Two raw lists of natural numbers with the same entries. -/
private def listEqRaw (p q : List Bool) : Bool := all2 natEqRaw [] p q

/-- No condition, read on `delimit c ++ delimit a ++ b`. -/
private def trueRaw (_ _ _ : List Bool) : Bool := true

/-- A block `q` of `Q` equal to the block of `P` at the index `t`, read on
`delimit P ++ delimit t ++ q`. -/
private def blockRaw (P t q : List Bool) : Bool := frameLt t P && listEqRaw (frameAt t P) q

-- The scan that makes the binary code of a natural number canonical: it copies the bits and
-- appends `true` when the last bit is `false`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 natEqRaw [] (unframeBits (firstFrame w)) (firstFrame x) &&
    all2 natEqRaw [] (unframeBits (firstFrame (afterFrame w))) (firstFrame (afterFrame x)) &&
    !frameLt (afterFrame (afterFrame x)) (firstFrame w) &&
    all2 trueRaw [] (firstFrame w) (firstFrame (afterFrame w)) &&
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
      (frameMap natStep natFinish none (afterFrame (afterFrame w))) [true, true] &&
    all2 blockRaw (firstFrame w) (afterFrame (afterFrame w)) (firstFrame (afterFrame w))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumCommonStringPartitionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- A decoded list is the concatenation of the frames of raw payloads, one per element, each
-- decoding to its element.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Frames of payloads that decode to the elements of a list decode to the list.
private theorem decode_frames {α : Type} [BitstringEncoding α] {ps : List (List Bool)}
    {as : List α} (h : List.Forall₂ (fun p a => bitDecode p = some a) ps as) :
    bitDecode (α := List α) (ps.map delimit).flatten = some as := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
  rw [undelimitBlocks_flatten_delimit]
  exact List.mapM_eq_some_iff_forall₂.mpr h

-- Removing one level of frames from a sequence of frames concatenates their payloads.
private theorem unframeBits_frames (ps : List (List Bool)) :
    unframeBits (ps.map delimit).flatten = ps.flatten := by
  induction ps with
  | nil => simp [unframeBits]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

-- Removing one level of frames from a list of lists of natural numbers gives the concatenation
-- of its lists.
private theorem unframeBits_decode {r : List Bool} {L : List (List ℕ)}
    (h : bitDecode r = some L) : bitDecode (α := List ℕ) (unframeBits r) = some L.flatten := by
  obtain ⟨ps, rfl, hps⟩ := list_parts h
  rw [unframeBits_frames]
  clear h
  suffices ∃ qs : List (List Bool), ps.flatten = (qs.map delimit).flatten ∧
      List.Forall₂ (fun q a => bitDecode (α := ℕ) q = some a) qs L.flatten by
    obtain ⟨qs, hq, hf⟩ := this
    rw [hq]
    exact decode_frames hf
  induction hps with
  | nil => exact ⟨[], rfl, List.Forall₂.nil⟩
  | cons hp _ ih =>
    obtain ⟨qs₁, rfl, hf₁⟩ := list_parts hp
    obtain ⟨qs₂, hq₂, hf₂⟩ := ih
    refine ⟨qs₁ ++ qs₂, ?_, ?_⟩
    · simp [hq₂]
    · rw [List.flatten_cons]
      exact List.rel_append hf₁ hf₂

private theorem listEq_decide {l₁ l₂ : List ℕ} :
    (decide (l₁.length = l₂.length) && (l₁.zip l₂).all fun p => decide (p.1 = p.2)) =
      decide (l₁ = l₂) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem hl
    intro k h₁ h₂
    simpa using h _ (zip_getElem_mem h₁ h₂)
  · rintro rfl
    refine ⟨rfl, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simp [List.getElem_zip]

private theorem natEq_decode (c x y : List Bool) (a b : ℕ) (hx : bitDecode (α := ℕ) x = some a)
    (hy : bitDecode (α := ℕ) y = some b) : natEqRaw c x y = decide (a = b) := by
  rw [natEqRaw, decodeNat_eq_of_decode hx, decodeNat_eq_of_decode hy]

private theorem listEqRaw_eq {p q : List Bool} {l m : List ℕ} (hp : bitDecode p = some l)
    (hq : bitDecode q = some m) : listEqRaw p q = decide (l = m) := by
  rw [listEqRaw, all2_decode hp hq (Q := fun a b => decide (a = b)) (natEq_decode [])]
  exact listEq_decide

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) :
    scan natStep natFinish none p = Cslib.Complexity.FramedCNF.normalizeNat p := by
  rw [scan_nat_aux, Cslib.Complexity.FramedCNF.normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- The scan on every frame of a raw list of natural numbers gives the frames of their canonical
-- codes.
private theorem natCodes_eq {r : List Bool} {τ : List ℕ} (h : bitDecode r = some τ) :
    frameMap natStep natFinish none r = ((τ.map encodeNat).map delimit).flatten := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, frameMap_frames]
  simp only [scan_nat, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.map_map,
    Function.comp_def]

-- On the frames of the canonical codes of a list of natural numbers, the multiplicity check
-- says that each entry occurs fewer than twice.
private theorem countCheck_codes (τ : List ℕ) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
        ((τ.map encodeNat).map delimit).flatten [true, true] =
      τ.all fun t => decide (τ.count t < 2) := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun t _ => ?_
  simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
    decide_eq_true_eq]
  omega

private theorem blockRaw_eq {Pr t q : List Bool} {P : List (List ℕ)} {k : ℕ} {m : List ℕ}
    (hP : bitDecode Pr = some P) (ht : bitDecode (α := ℕ) t = some k)
    (hq : bitDecode q = some m) :
    blockRaw Pr t q = (decide (k < P.length) && decide (P.getD k [] = m)) := by
  rw [blockRaw, frameLt_decode hP, ← decodeNat_eq_of_decode ht]
  by_cases hlt : decodeNat t < P.length
  · rw [listEqRaw_eq (frameAt_decode hP hlt) hq, List.getD_eq_getElem _ _ hlt]
  · simp [hlt]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinimumCommonStringPartitionInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨A, B, K⟩ := i
  obtain ⟨P, Q, τ⟩ := c
  obtain ⟨hA, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hB, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hP, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hQ, hτ⟩ := decode_pair_fields hw₁
  rw [checkRaw, check,
    all2_decode (unframeBits_decode hP) hA (Q := fun a b => decide (a = b)) (natEq_decode []),
    listEq_decide,
    all2_decode (unframeBits_decode hQ) hB (Q := fun a b => decide (a = b)) (natEq_decode []),
    listEq_decide, frameLt_decode hP, decodeNat_eq_of_decode hK,
    all2_decode hP hQ (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl),
    natCodes_eq hτ, countCheck_codes,
    all2_decode hτ hQ (fun t q k m ht hq => blockRaw_eq hP ht hq)]
  have e₁ : ((P.zip Q).all fun _ => true) = true := by simp
  have e₂ : (!decide (K < P.length)) = decide (P.length ≤ K) := by
    rw [Bool.eq_iff_iff]
    simp
  rw [e₁, e₂, Bool.and_true]

private theorem verify_of_decode {x w : List Bool} {i : MinimumCommonStringPartitionInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MinimumCommonStringPartitionInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hNat : IsPolyTime fun s => natEqRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq (hA.comp hF) (hA.comp hA)
  have hTrue : IsPolyTime fun s => trueRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    Cslib.Complexity.isPolyTime_const true
  have hBlock : IsPolyTime fun s => blockRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameLt (hA.comp hF) hF)
      (polyAll2 hNat (polyConst []) (polyFrameAt (hA.comp hF) hF) (hA.comp hA))
  have hPw := hW.comp hF
  have hQw := (hW.comp hA).comp hF
  have hτw := (hW.comp hA).comp hA
  have h₁ := polyAll2 hNat (polyConst []) (hPw.comp hu) (hX.comp hF)
  have h₂ := polyAll2 hNat (polyConst []) (hQw.comp hu) ((hX.comp hA).comp hF)
  have h₃ := polyNotB (polyFrameLt ((hX.comp hA).comp hA) hPw)
  have h₄ := polyAll2 hTrue (polyConst []) hPw hQw
  have h₅ : IsPolyTime fun s => Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
      (frameMap natStep natFinish none (afterFrame (afterFrame (W s)))) [true, true] :=
    (polyPair (hτw.comp (polyFrameMap natStep natFinish none)) (polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  have h₆ := polyAll2 hBlock hPw hτw hQw
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and h₁ h₂) h₃) h₄) h₅) h₆

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MinimumCommonStringPartitionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        (polyDecodable_list polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

-- The encoding of a list of lists of natural numbers frames the encodings of its lists, which
-- together encode their concatenation.
private theorem length_bitEncode_blocks (L : List (List ℕ)) :
    (bitEncode L).length = 2 * (bitEncode L.flatten).length + L.length := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    have h₂ : bitEncode (l ++ L.flatten) = bitEncode l ++ bitEncode L.flatten := by
      simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append]
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, List.flatten_cons, h₂]
    simp only [List.length_append, length_delimit, ih, List.length_cons]
    ring

-- A list of nonempty blocks has at most as many blocks as letters.
private theorem length_le_length_flatten {L : List (List ℕ)} (h : ∀ b ∈ L, b ≠ []) :
    L.length ≤ L.flatten.length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have hl := List.length_pos_iff.2 (h l (by simp))
    have := ih fun b hb => h b (by simp [hb])
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- **The certificate is short.** The certificate of a common partition without empty blocks of
the strings of an instance is at most `10 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {A B : List ℕ} {K : ℕ}
    (hx : bitDecode x = some (A, B, K)) {P Q : List (List ℕ)} (hA : P.flatten = A)
    (hB : Q.flatten = B) (hne : ∀ b ∈ P, b ≠ []) (hQP : Q.Perm P) :
    (bitEncode (certificateOf P Q hQP)).length ≤ 10 * (x.length + 1) ^ 2 := by
  obtain ⟨Ar, r₁, rfl, hAr, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Br, Kr, rfl, hBr, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have hcA := Cslib.Complexity.PolynomialEncoding.decoded_list_nat_encode_length_le hAr
  have hcB := Cslib.Complexity.PolynomialEncoding.decoded_list_nat_encode_length_le hBr
  have hlA := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAr
  have hlB := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hBr
  have hPA : P.length ≤ A.length := hA ▸ length_le_length_flatten hne
  have hQB : Q.length ≤ B.length := by
    have h₁ : B.length = A.length := by
      rw [← hB, ← hA]
      exact hQP.flatten.length_eq
    rw [hQP.length_eq, h₁]
    exact hPA
  have hτ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.ofFn fun k : Fin Q.length => (hQP.idxBij k : ℕ)) P.length
    (by simp [hQP.length_eq]) (by
      intro t ht
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ht
      exact (hQP.idxBij k).isLt)
  have he : bitEncode (certificateOf P Q hQP) = delimit (bitEncode P) ++
      (delimit (bitEncode Q) ++ bitEncode (List.ofFn fun k : Fin Q.length => (hQP.idxBij k : ℕ))) :=
    rfl
  have hP2 : P.length * (2 * P.length + 1) ≤ Ar.length * (2 * Ar.length + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlen : (bitEncode (certificateOf P Q hQP)).length ≤
      14 * Ar.length + 14 * Br.length + 2 + Ar.length * (2 * Ar.length + 1) := by
    rw [he]
    simp only [List.length_append, length_delimit, length_bitEncode_blocks P,
      length_bitEncode_blocks Q, hA, hB]
    linarith
  refine hlen.trans ?_
  simp only [List.length_append, length_delimit]
  set X := 2 * Ar.length + 1 + (2 * Br.length + 1 + Kr.length) + 1
  have h₁ : Ar.length * (2 * Ar.length + 1) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 3 * X ≤ X * X := Nat.mul_le_mul_right _ (by omega)
  have h₃ : 14 * Ar.length + 14 * Br.length + 2 ≤ 9 * (3 * X) := by omega
  rw [sq]
  omega

/-- **MINIMUM COMMON STRING PARTITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCommonStringPartition_mem_NP :
    minimumCommonStringPartitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumCommonStringPartitionInstance) x with
  | none =>
    simp [minimumCommonStringPartitionDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨A, B, K⟩ := i
    simp only [minimumCommonStringPartitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨-, P, Q, hA, hB, hQP, hK⟩
      have hA' : (P.filter fun b => !b.isEmpty).flatten = A := by
        rw [List.flatten_filter_not_isEmpty]
        exact hA
      have hB' : (Q.filter fun b => !b.isEmpty).flatten = B := by
        rw [List.flatten_filter_not_isEmpty]
        exact hB
      have hQP' := hQP.filter fun b => !b.isEmpty
      have hK' := (List.length_filter_le (fun b => !b.isEmpty) P).trans hK
      have hne : ∀ b ∈ P.filter fun b => !b.isEmpty, b ≠ [] := by
        intro b hb
        simpa using (List.mem_filter.1 hb).2
      refine ⟨bitEncode (certificateOf _ _ hQP'), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hA' hB' hne hQP'
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hA' hB' hQP' hK'
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition
