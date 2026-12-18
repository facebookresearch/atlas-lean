/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedRuralPostmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# DIRECTED RURAL POSTMAN belongs to NP

A certificate is a walk, given as the list of the indices of its arcs, together with the list of
the lengths of those arcs. The verifier checks on the raw input that the instance is well formed,
that the indices name arcs, that each arc of the walk ends where the next one starts and the last
one where the first one starts, that the lengths are those of the arcs, that every required pair
is the pair of an arc of the walk, and that the lengths sum to at most the bound. For the
condition that no two arcs have the same pair, it writes the canonical code of the pair of each arc
(the raw input may write a number in more than one way) and applies the multiplicity check
`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`; it reads the sum of the lengths off
the PARTITION to SUBSET-SUM map `MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum`.

* `exists_short_qualifies`: a qualifying walk can be shortened to one with at most `|A| (k + 1)`
  arcs, where `|A|` is the number of arcs and `k` the number of distinct required pairs. If some
  arc occurs at least `k + 2` times, the walk has two occurrences of it with a stretch between them
  whose required pairs are all traversed outside the stretch and the second occurrence
  (`exists_cut`); removing the stretch and the second occurrence keeps the walk closed and covering
  and does not increase its length, as lengths are natural numbers (`qualifies_cut`).
* `instOkRaw_iff`, `walkOkRaw_iff`: the raw checks read the decoded instance and certificate.
* `polyVerify`: the verifier is polynomial-time; it is built from the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`.
* `length_certificate_le`: the certificate of a walk with at most `|A| (k + 1)` arcs has at most
  `7 (|x| + 1)³` bits on an encoding `x` of the instance.
* `directedRuralPostman_mem_NP`: DIRECTED RURAL POSTMAN belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedRuralPostman

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan field polyField field_delimit polyPair
  polyAppend polyDelimit polyBlocks unframeBits unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding (blocks_decode_sound decoded_pair_parts decode_list_nat
  decoded_middle_list_length_le decoded_fst_list_length_le list_nat_encode_length_le)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap
  delimit_append)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Short qualifying walks -/

-- The first occurrence of `j` splits a list that contains it.
private theorem exists_first_split {j : ℕ} :
    ∀ {w : List ℕ}, j ∈ w → ∃ a t, w = a ++ j :: t ∧ j ∉ a
  | x :: w, h => by
    by_cases hx : x = j
    · exact ⟨[], w, by simp [hx], by simp⟩
    · obtain ⟨a, t, rfl, ha⟩ := exists_first_split (List.mem_of_ne_of_mem (Ne.symm hx) h)
      exact ⟨x :: a, t, rfl, by simp [Ne.symm hx, ha]⟩

-- If `j` occurs at least `m + 2` times in `w` and `S` has at most `m` elements, then `w` has two
-- occurrences of `j` with a stretch `b` between them whose labels `π x` in `S` all also occur
-- outside `b` and the second occurrence: every stretch between consecutive occurrences that is not
-- of this kind holds a label of `S` found nowhere else, and these labels are distinct.
private theorem exists_cut (π : ℕ → ℕ × ℕ) (j : ℕ) :
    ∀ (m : ℕ) (S : Finset (ℕ × ℕ)) (w : List ℕ), S.card ≤ m → m + 2 ≤ w.count j →
      ∃ a b c, w = a ++ j :: (b ++ j :: c) ∧
        ∀ r ∈ S, (∃ x ∈ b, π x = r) → ∃ x ∈ a ++ j :: c, π x = r
  | m, S, w, hS, hc => by
    obtain ⟨a₀, t, rfl, ha₀⟩ :=
      exists_first_split (j := j) (w := w) (List.count_pos_iff.mp (by omega))
    have hct : m + 1 ≤ t.count j := by
      simp only [List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem ha₀]
        at hc
      omega
    obtain ⟨b₁, r, rfl, hb₁⟩ :=
      exists_first_split (j := j) (w := t) (List.count_pos_iff.mp (by omega))
    by_cases hgood : ∀ q ∈ S, (∃ x ∈ b₁, π x = q) → ∃ x ∈ a₀ ++ j :: r, π x = q
    · exact ⟨a₀, b₁, r, rfl, hgood⟩
    · push Not at hgood
      obtain ⟨p, hpS, hpb, hpn⟩ := hgood
      cases m with
      | zero =>
        rw [Nat.le_zero, Finset.card_eq_zero] at hS
        simp [hS] at hpS
      | succ m =>
        have hcr : m + 2 ≤ (j :: r).count j := by
          simp only [List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem hb₁]
            at hct
          simp only [List.count_cons_self]
          omega
        obtain ⟨a', b', c', he, hv⟩ := exists_cut π j m (S.erase p) (j :: r)
          (by rw [Finset.card_erase_of_mem hpS]; omega) hcr
        refine ⟨a₀ ++ j :: (b₁ ++ a'), b', c', by rw [he]; simp, fun q hq hqb => ?_⟩
        have hqp : q ≠ p := by
          rintro rfl
          obtain ⟨x, hx, hxq⟩ := hqb
          refine hpn x ?_ hxq
          have : x ∈ j :: r := by rw [he]; simp [hx]
          simp only [List.mem_append, List.mem_cons] at this ⊢
          tauto
        obtain ⟨x, hx, hxq⟩ := hv q (Finset.mem_erase.mpr ⟨hqp, hq⟩) hqb
        refine ⟨x, ?_, hxq⟩
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        tauto

-- A list of numbers below `L`, none occurring more than `K` times, has at most `L * K` entries.
private theorem length_le_of_count_le {w : List ℕ} {L K : ℕ} (hlt : ∀ x ∈ w, x < L)
    (hc : ∀ x, w.count x ≤ K) : w.length ≤ L * K := by
  classical
  calc w.length = ∑ x ∈ w.toFinset, w.count x := (List.sum_toFinset_count_eq_length w).symm
    _ ≤ ∑ x ∈ Finset.range L, w.count x :=
      Finset.sum_le_sum_of_subset fun x hx => Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    _ ≤ ∑ _x ∈ Finset.range L, K := Finset.sum_le_sum fun x _ => hc x
    _ = L * K := by simp

/-- A qualifying walk of an instance: a list of arc indices, each below the number of arcs, each
arc ending where the next starts and the last ending where the first starts, traversing every
required arc, with total length at most the bound. -/
private def Qualifies (i : DirectedRuralPostmanInstance) (walk : List ℕ) : Prop :=
  (∀ j ∈ walk, j < i.2.1.length) ∧
    walk.IsChain (fun j k => (arc i j).2.1 = (arc i k).1) ∧
    walk.getLast?.map (fun j => (arc i j).2.1) = walk.head?.map (fun j => (arc i j).1) ∧
    (∀ r ∈ i.2.2.1, ∃ j ∈ walk, ((arc i j).1, (arc i j).2.1) = r) ∧
    (walk.map fun j => (arc i j).2.2).sum ≤ i.2.2.2

-- Removing a stretch `b` and the second of two occurrences of an arc around it keeps a walk
-- qualifying, provided each required pair traversed in `b` is also traversed elsewhere.
private theorem qualifies_cut {i : DirectedRuralPostmanInstance} {a b c : List ℕ} {j : ℕ}
    (h : Qualifies i (a ++ j :: (b ++ j :: c)))
    (hb : ∀ r ∈ i.2.2.1, (∃ x ∈ b, ((arc i x).1, (arc i x).2.1) = r) →
      ∃ x ∈ a ++ j :: c, ((arc i x).1, (arc i x).2.1) = r) :
    Qualifies i (a ++ j :: c) := by
  obtain ⟨hlt, hchain, hclose, hcover, hsum⟩ := h
  refine ⟨fun x hx => hlt x ?_, ?_, ?_, fun r hr => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hx ⊢
    tauto
  · rw [List.isChain_split] at hchain ⊢
    have h2 := hchain.2
    rw [← List.cons_append, List.isChain_split] at h2
    exact ⟨hchain.1, h2.2⟩
  · have e : (j :: (b ++ j :: c)).getLast? = (j :: c).getLast? := by
      rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simpa [List.getLast?_append, List.head?_append, e] using hclose
  · obtain ⟨x, hx, hxr⟩ := hcover r hr
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx | rfl | hx
    · exact ⟨x, by simp [hx], hxr⟩
    · exact ⟨x, by simp, hxr⟩
    · exact hb r hr ⟨x, hx, hxr⟩
    · exact ⟨x, by simp, hxr⟩
    · exact ⟨x, by simp [hx], hxr⟩
  · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum ⊢
    omega

-- A qualifying walk can be shortened to one with at most `|A| (k + 1)` arcs, where `|A|` is the
-- number of arcs of the instance and `k` the number of distinct required pairs.
private theorem exists_short_qualifies {i : DirectedRuralPostmanInstance} :
    ∀ (n : ℕ) (w : List ℕ), w.length ≤ n → Qualifies i w →
      ∃ w', Qualifies i w' ∧ w'.length ≤ i.2.1.length * (i.2.2.1.toFinset.card + 1)
  | n, w, hn, hw => by
    by_cases hshort : w.length ≤ i.2.1.length * (i.2.2.1.toFinset.card + 1)
    · exact ⟨w, hw, hshort⟩
    · obtain ⟨j, hj⟩ : ∃ j, i.2.2.1.toFinset.card + 2 ≤ w.count j := by
        by_contra hno
        push Not at hno
        exact hshort (length_le_of_count_le hw.1 fun x => by have := hno x; omega)
      obtain ⟨a, b, c, rfl, hv⟩ := exists_cut (fun x => ((arc i x).1, (arc i x).2.1)) j _
        i.2.2.1.toFinset _ le_rfl hj
      have hlen : (a ++ j :: c).length < (a ++ j :: (b ++ j :: c)).length := by
        simp only [List.length_append, List.length_cons]
        omega
      cases n with
      | zero => simp at hn
      | succ n =>
        exact exists_short_qualifies n (a ++ j :: c) (by omega)
          (qualifies_cut hw fun r hr => hv r (List.mem_toFinset.mpr hr))

/-! ### Raw payloads -/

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
  exact ⟨ps, blocks_decode_sound hps,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- The raw payload `p` of a natural number is empty exactly when it encodes `0`.
private theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  cases p with
  | nil => rfl
  | cons b p => simp [decodeNat_eq_zero_iff]

/-- The tail `u` of an arc, read on its raw payload `δ(u) δ(v) l`. -/
private def arcFrom (a : List Bool) : List Bool := firstFrame a

/-- The head `v` of an arc, read on its raw payload `δ(u) δ(v) l`. -/
private def arcTo (a : List Bool) : List Bool := firstFrame (afterFrame a)

/-- The length `l` of an arc, read on its raw payload `δ(u) δ(v) l`. -/
private def arcLen (a : List Bool) : List Bool := afterFrame (afterFrame a)

private theorem arcFields_decode {a : List Bool} {e : ℕ × ℕ × ℕ} (h : bitDecode a = some e) :
    decodeNat (arcFrom a) = e.1 ∧ decodeNat (arcTo a) = e.2.1 ∧ decodeNat (arcLen a) = e.2.2 := by
  obtain ⟨u, v, l⟩ := e
  obtain ⟨hu, hvl⟩ := decode_pair_fields h
  obtain ⟨hv, hl⟩ := decode_pair_fields hvl
  exact ⟨decodeNat_eq_of_decode hu, decodeNat_eq_of_decode hv, decodeNat_eq_of_decode hl⟩

-- On a raw arc list that decodes, the fields of the payload at a binary index are those of the
-- arc at that index, read as `(0, 0, 0)` past the end, as `arc` reads them.
private theorem arcFields_frameAt {A : List Bool} {arcs : List (ℕ × ℕ × ℕ)}
    (hA : bitDecode A = some arcs) (j : List Bool) :
    decodeNat (arcFrom (frameAt j A)) = (arcs.getD (decodeNat j) (0, 0, 0)).1 ∧
      decodeNat (arcTo (frameAt j A)) = (arcs.getD (decodeNat j) (0, 0, 0)).2.1 ∧
        decodeNat (arcLen (frameAt j A)) = (arcs.getD (decodeNat j) (0, 0, 0)).2.2 := by
  by_cases hj : decodeNat j < arcs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact arcFields_decode (frameAt_decode hA hj)
  · have hlt := frameLt_decode hA j
    have h0 : frameAt j A = [] := by
      simp only [frameLt, frameAt] at hlt ⊢
      cases hb : undelimitBlocks A with
      | none => rfl
      | some bs =>
        rw [hb] at hlt
        simp only [decide_eq_decide] at hlt
        exact List.getD_eq_default _ _ (by omega)
    rw [h0, List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl, rfl⟩

/-! ### Distinct arc pairs -/

-- The bits that complete a raw payload whose last bit is `l` to the canonical code of the natural
-- number it decodes to: the decoder reads a missing leading bit as `1`.
private def closeBits : Option Bool → List Bool
  | some false => [true]
  | _ => []

private theorem normalizeNat_eq (q : List Bool) :
    normalizeNat q = q ++ closeBits q.getLast? := by
  unfold normalizeNat
  cases h : q.getLast? with
  | none => simp [closeBits]
  | some b => cases b <;> simp [closeBits]

-- The scan that sends the raw payload `δ(u) δ(v) l` of an arc to the canonical code `δ(u) v` of
-- the pair `(u, v)`. The state records whether both frames are over, whether the first one is,
-- whether a payload bit is due, and the last payload bit of the current frame, whose completion
-- `closeBits` it writes at the end of the frame.
private def pairStep :
    Bool × Bool × Bool × Option Bool → Bool → (Bool × Bool × Bool × Option Bool) × List Bool
  | (true, s), _ => ((true, s), [])
  | (false, f, true, _), e => ((false, f, false, some e), if f then [e] else [true, e])
  | (false, f, false, l), true => ((false, f, true, l), [])
  | (false, false, false, l), false => ((false, true, false, none), delimit (closeBits l))
  | (false, true, false, l), false => ((true, true, false, l), closeBits l)

private theorem scan_pairStep_done (s : Bool × Bool × Option Bool) :
    ∀ rest, scan pairStep (fun _ => []) (true, s) rest = []
  | [] => rfl
  | _ :: rest => by simpa [scan, pairStep] using scan_pairStep_done s rest

private theorem getLast?_cons_or (e : Bool) (q : List Bool) (l : Option Bool) :
    (e :: q).getLast?.or l = q.getLast?.or (some e) := by
  cases q with
  | nil => rfl
  | cons c q =>
    rw [List.getLast?_cons_cons]
    cases h : (c :: q).getLast? with
    | none => simp at h
    | some z => rfl

private theorem scan_pairStep_first (q rest : List Bool) (l : Option Bool) :
    scan pairStep (fun _ => []) (false, false, false, l) (delimit q ++ rest) =
      q.flatMap (fun e => [true, e]) ++ delimit (closeBits (q.getLast?.or l)) ++
        scan pairStep (fun _ => []) (false, true, false, none) rest := by
  induction q generalizing l with
  | nil => simp [delimit, scan, pairStep]
  | cons e q ih =>
    simp only [delimit, List.cons_append, scan, pairStep, Bool.false_eq_true, ↓reduceIte,
      List.nil_append, ih, getLast?_cons_or, List.flatMap_cons, List.append_assoc,
      List.cons_append]

private theorem scan_pairStep_second (q rest : List Bool) (l : Option Bool) :
    scan pairStep (fun _ => []) (false, true, false, l) (delimit q ++ rest) =
      q ++ closeBits (q.getLast?.or l) := by
  induction q generalizing l with
  | nil => simp [delimit, scan, pairStep, scan_pairStep_done]
  | cons e q ih =>
    simp only [delimit, List.cons_append, scan, pairStep, ↓reduceIte, List.nil_append, ih,
      getLast?_cons_or, List.cons_append]

-- On the raw payload of an arc `(u, v, l)`, the scan writes the canonical code of `(u, v)`.
private theorem scan_pairStep_arc {p : List Bool} {e : ℕ × ℕ × ℕ} (h : bitDecode p = some e) :
    scan pairStep (fun _ => []) (false, false, false, none) p = bitEncode (e.1, e.2.1) := by
  obtain ⟨u, v, l⟩ := e
  obtain ⟨U, r, rfl, hU, hr⟩ := decoded_pair_parts h
  obtain ⟨V, L, rfl, hV, -⟩ := decoded_pair_parts hr
  rw [scan_pairStep_first, scan_pairStep_second]
  change _ = delimit (encodeNat u) ++ encodeNat v
  rw [← decodeNat_eq_of_decode hU, ← decodeNat_eq_of_decode hV, ← normalizeNat_eq_encode_decode,
    ← normalizeNat_eq_encode_decode, normalizeNat_eq, normalizeNat_eq, delimit_append]
  simp

/-- The frames of the canonical codes of the pairs of the arcs, read on a raw arc list. -/
private def pairCodes (A : List Bool) : List Bool :=
  frameMap pairStep (fun _ => []) (false, false, false, none) A

private theorem pairCodes_eq {A : List Bool} {arcs : List (ℕ × ℕ × ℕ)}
    (hA : bitDecode A = some arcs) :
    pairCodes A = ((arcs.map fun a => bitEncode (a.1, a.2.1)).map delimit).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts hA
  rw [pairCodes, frameMap_frames]
  congr 1
  clear hA
  induction hf with
  | nil => rfl
  | cons ha _ ih => simp [scan_pairStep_arc ha, ih]

-- On the frames of the codes of the pairs of a list of arcs, the multiplicity check with a
-- counter of length `2` says that no two arcs have the same pair.
private theorem countCheck_pairs (arcs : List (ℕ × ℕ × ℕ)) :
    countCheck false ((arcs.map fun a => bitEncode (a.1, a.2.1)).map delimit).flatten
        [true, true] =
      decide (arcs.map fun a => (a.1, a.2.1)).Nodup := by
  have hm : (arcs.map fun a => bitEncode (a.1, a.2.1)) =
      (arcs.map fun a => (a.1, a.2.1)).map bitEncode := by
    simp [List.map_map, Function.comp_def]
  have hinj : Function.Injective (bitEncode (α := ℕ × ℕ)) := fun x y hxy => by
    simpa using congrArg (bitDecode (α := ℕ × ℕ)) hxy
  rw [hm]
  generalize (arcs.map fun a => (a.1, a.2.1)) = ps
  rw [countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ ps
    · have := h a ha
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h a _
    have := h a
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

/-! ### Sums -/

-- The VETO manipulation membership map (`VetoManipulationMembershipMap`) computes its sums the
-- same way, in a private helper.
/-- The binary sum of a raw list of natural numbers, read off the target that the PARTITION to
SUBSET-SUM map writes. -/
private def sumRaw (y : List Bool) : List Bool :=
  field true false (MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum y)

private theorem polySumRaw : IsPolyTime sumRaw :=
  MetaMathlibExt.Complexity.NPComplete.Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    (polyField true false)

private theorem sumRaw_decode {y : List Bool} {ls : List ℕ} (h : bitDecode y = some ls) :
    decodeNat (sumRaw y) = ls.sum := by
  rw [sumRaw, MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, field_delimit]

/-! ### The check on raw bit strings -/

/-- An arc `a` joins two distinct vertices below `n`, read on `δ(N) a` with `N` the raw `n`. -/
private def arcOkRaw (N a : List Bool) : Bool :=
  decide (decodeNat (arcFrom a) < decodeNat N) && decide (decodeNat (arcTo a) < decodeNat N) &&
    !decide (decodeNat (arcFrom a) = decodeNat (arcTo a))

/-- The arc `a` has the pair `r`, read on `δ(r) a`. -/
private def hasPairRaw (r a : List Bool) : Bool :=
  decide (decodeNat (arcFrom a) = decodeNat (firstFrame r)) &&
    decide (decodeNat (arcTo a) = decodeNat (afterFrame r))

/-- Some arc of the raw arc list `A` has the pair `r`, read on `δ(A) r`. -/
private def pairOkRaw (A r : List Bool) : Bool := anyF hasPairRaw r A

/-- The index `j` names an arc of the raw arc list `A`, read on `δ(A) j`. -/
private def indexOkRaw (A j : List Bool) : Bool := frameLt j A

/-- The arc of index `j` ends where the arc of index `k` starts, read on `δ(A) δ(j) k`. -/
private def stepOkRaw (A j k : List Bool) : Bool :=
  decide (decodeNat (arcTo (frameAt j A)) = decodeNat (arcFrom (frameAt k A)))

/-- The arc of index `j` has length `l`, read on `δ(A) δ(j) l`. -/
private def lengthOkRaw (A j l : List Bool) : Bool :=
  decide (decodeNat (arcLen (frameAt j A)) = decodeNat l)

/-- The arc of index `j` of the raw arc list `A` has the pair `r`, read on `δ(δ(r) A) j`. -/
private def hitRaw (c j : List Bool) : Bool :=
  hasPairRaw (firstFrame c) (frameAt j (afterFrame c))

/-- Some index of the raw walk `W` names an arc of the raw arc list `A` with the pair `r`, read
on `δ(δ(A) W) r`. -/
private def coverRaw (c r : List Bool) : Bool :=
  anyF hitRaw (delimit r ++ firstFrame c) (afterFrame c)

/-- Well-formedness, read on a raw instance `x`. -/
private def instOkRaw (x : List Bool) : Bool :=
  !(firstFrame x).isEmpty && allF arcOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    countCheck false (pairCodes (firstFrame (afterFrame x))) [true, true] &&
    allF pairOkRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x))) &&
    !(afterFrame (afterFrame (afterFrame x))).isEmpty

/-- The check of a raw certificate `w`, the walk and the lengths along it, against a raw instance
`x`. -/
private def walkOkRaw (x w : List Bool) : Bool :=
  allF indexOkRaw (firstFrame (afterFrame x)) (firstFrame w) &&
    ((firstFrame w).isEmpty || all2 stepOkRaw (firstFrame (afterFrame x)) (firstFrame w)
      (afterFrame (firstFrame w) ++ delimit (firstFrame (firstFrame w)))) &&
    all2 lengthOkRaw (firstFrame (afterFrame x)) (firstFrame w) (afterFrame w) &&
    allF coverRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame w)
      (firstFrame (afterFrame (afterFrame x))) &&
    !decide (decodeNat (afterFrame (afterFrame (afterFrame x))) < decodeNat (sumRaw (afterFrame w)))

/-! ### The raw check reads the decoded instance -/

/-- The decoded walk check: the indices name arcs, each arc ends where the next one starts and the
last where the first starts, the second list gives the arc lengths along the walk, every required
pair is the pair of an arc of the walk, and the lengths sum to at most the bound. -/
private def WalkOk (i : DirectedRuralPostmanInstance) (walk lens : List ℕ) : Prop :=
  (∀ j ∈ walk, j < i.2.1.length) ∧
    (walk = [] ∨ List.Forall₂ (fun j k => (arc i j).2.1 = (arc i k).1) walk
      (walk.tail ++ walk.take 1)) ∧
    List.Forall₂ (fun j l => (arc i j).2.2 = l) walk lens ∧
    (∀ r ∈ i.2.2.1, ∃ j ∈ walk, (arc i j).1 = r.1 ∧ (arc i j).2.1 = r.2) ∧
    lens.sum ≤ i.2.2.2

private theorem arcOkRaw_eq (N : List Bool) {a : List Bool} {e : ℕ × ℕ × ℕ}
    (h : bitDecode a = some e) :
    arcOkRaw N a =
      (decide (e.1 < decodeNat N) && decide (e.2.1 < decodeNat N) && !decide (e.1 = e.2.1)) := by
  obtain ⟨h1, h2, -⟩ := arcFields_decode h
  simp only [arcOkRaw, h1, h2]

private theorem hasPairRaw_eq {r a : List Bool} {p : ℕ × ℕ} {e : ℕ × ℕ × ℕ}
    (hr : bitDecode r = some p) (ha : bitDecode a = some e) :
    hasPairRaw r a = (decide (e.1 = p.1) && decide (e.2.1 = p.2)) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨h1, h2, -⟩ := arcFields_decode ha
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hr
  simp only [hasPairRaw, h1, h2, decodeNat_eq_of_decode hp₁, decodeNat_eq_of_decode hp₂]

private theorem pairOkRaw_eq {A r : List Bool} {arcs : List (ℕ × ℕ × ℕ)} {p : ℕ × ℕ}
    (hA : bitDecode A = some arcs) (hr : bitDecode r = some p) :
    pairOkRaw A r = arcs.any fun e => decide (e.1 = p.1) && decide (e.2.1 = p.2) :=
  anyF_decode hA fun _ _ ha => hasPairRaw_eq hr ha

private theorem instOkRaw_iff {x : List Bool} {i : DirectedRuralPostmanInstance}
    (hx : bitDecode x = some i) : instOkRaw x = true ↔ WellFormed i := by
  obtain ⟨n, arcs, req, B⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hR, hB⟩ := decode_pair_fields hx₂
  rw [instOkRaw, isEmpty_eq, isEmpty_eq, decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hB,
    allF_decode hA fun _ _ ha => arcOkRaw_eq _ ha, decodeNat_eq_of_decode hN, pairCodes_eq hA,
    countCheck_pairs, allF_decode hR fun _ _ hr => pairOkRaw_eq hA hr]
  simp only [WellFormed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_map, Prod.ext_iff,
    Nat.pos_iff_ne_zero, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨h0, harcs⟩, hnd⟩, hreq⟩, hB0⟩
    refine ⟨h0, fun a ha => ?_, hnd, fun r hr => ?_, hB0⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := harcs a ha
      exact ⟨h1, h2, h3⟩
    · obtain ⟨a, ha, h1, h2⟩ := hreq r hr
      exact ⟨a, ha, h1, h2⟩
  · rintro ⟨h0, harcs, hnd, hreq, hB0⟩
    refine ⟨⟨⟨⟨h0, fun a ha => ?_⟩, hnd⟩, fun r hr => ?_⟩, hB0⟩
    · obtain ⟨h1, h2, h3⟩ := harcs a ha
      exact ⟨⟨h1, h2⟩, h3⟩
    · obtain ⟨a, ha, h1, h2⟩ := hreq r hr
      exact ⟨a, ha, h1, h2⟩

-- A raw list that decodes is empty exactly when the decoded list is.
private theorem isEmpty_of_decode {W : List Bool} {walk : List ℕ} (h : bitDecode W = some walk) :
    W.isEmpty = walk.isEmpty := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => rfl
  | cons b bs => cases b <;> rfl

-- Moving the first frame of a raw list to its end rotates the decoded list.
private theorem rotate_decode {W : List Bool} {j : ℕ} {rest : List ℕ}
    (h : bitDecode W = some (j :: rest)) :
    bitDecode (α := List ℕ) (afterFrame W ++ delimit (firstFrame W)) = some (rest ++ [j]) := by
  rw [decode_list_nat] at h ⊢
  obtain ⟨bs, hb, he⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => simp at he
  | cons b bs =>
    simp only [List.map_cons, List.cons.injEq] at he
    have hf : (bs.map delimit).flatten ++ delimit b = ((bs ++ [b]).map delimit).flatten := by
      simp
    rw [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit, hf,
      undelimitBlocks_flatten_delimit]
    simp [he.1, he.2]

private theorem forall₂_eq_all {R : ℕ → ℕ → Prop} [DecidableRel R] (l₁ l₂ : List ℕ) :
    (decide (l₁.length = l₂.length) && (l₁.zip l₂).all fun p => decide (R p.1 p.2)) =
      decide (List.Forall₂ R l₁ l₂) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    List.forall₂_iff_zip, List.all_eq_true]
  simp only [decide_eq_true_eq, Prod.forall]

private theorem walkOkRaw_iff {x w : List Bool} {i : DirectedRuralPostmanInstance}
    {walk lens : List ℕ} (hx : bitDecode x = some i) (hw : bitDecode w = some (walk, lens)) :
    walkOkRaw x w = true ↔ WalkOk i walk lens := by
  obtain ⟨n, arcs, req, B⟩ := i
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hR, hB⟩ := decode_pair_fields hx₂
  obtain ⟨hW, hL⟩ := decode_pair_fields hw
  have hidx : allF indexOkRaw (firstFrame (afterFrame x)) (firstFrame w) =
      walk.all fun j => decide (j < arcs.length) :=
    allF_decode hW fun b j hb => by rw [indexOkRaw, frameLt_decode hA, decodeNat_eq_of_decode hb]
  have hstep : ∀ b c j k, bitDecode (α := ℕ) b = some j → bitDecode (α := ℕ) c = some k →
      stepOkRaw (firstFrame (afterFrame x)) b c =
        decide ((arcs.getD j (0, 0, 0)).2.1 = (arcs.getD k (0, 0, 0)).1) := by
    intro b c j k hb hc
    rw [stepOkRaw, (arcFields_frameAt hA b).2.1, (arcFields_frameAt hA c).1,
      decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hc]
  have hcyc : ((firstFrame w).isEmpty || all2 stepOkRaw (firstFrame (afterFrame x)) (firstFrame w)
      (afterFrame (firstFrame w) ++ delimit (firstFrame (firstFrame w)))) =
        decide (walk = [] ∨ List.Forall₂ (fun j k => (arcs.getD j (0, 0, 0)).2.1 =
          (arcs.getD k (0, 0, 0)).1) walk (walk.tail ++ walk.take 1)) := by
    rw [isEmpty_of_decode hW]
    cases walk with
    | nil => simp
    | cons j rest =>
      rw [all2_decode hW (rotate_decode hW) hstep, List.isEmpty_cons, Bool.false_or,
        forall₂_eq_all (R := fun j k => (arcs.getD j (0, 0, 0)).2.1 = (arcs.getD k (0, 0, 0)).1)]
      simp
  have hlen : all2 lengthOkRaw (firstFrame (afterFrame x)) (firstFrame w) (afterFrame w) =
      decide (List.Forall₂ (fun j l => (arcs.getD j (0, 0, 0)).2.2 = l) walk lens) := by
    rw [← forall₂_eq_all (R := fun j l => (arcs.getD j (0, 0, 0)).2.2 = l)]
    refine all2_decode (P := lengthOkRaw) (c := firstFrame (afterFrame x))
      (Q := fun j l => decide ((arcs.getD j (0, 0, 0)).2.2 = l)) hW hL ?_
    intro b c j l hb hc
    rw [lengthOkRaw, (arcFields_frameAt hA b).2.2, decodeNat_eq_of_decode hb,
      decodeNat_eq_of_decode hc]
  have hcov : allF coverRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame w)
      (firstFrame (afterFrame (afterFrame x))) =
        req.all fun r => walk.any fun j => decide ((arcs.getD j (0, 0, 0)).1 = r.1) &&
          decide ((arcs.getD j (0, 0, 0)).2.1 = r.2) := by
    refine allF_decode hR fun b r hb => ?_
    obtain ⟨r₁, r₂⟩ := r
    obtain ⟨hr₁, hr₂⟩ := decode_pair_fields hb
    rw [coverRaw, firstFrame_delimit, afterFrame_delimit]
    refine anyF_decode hW fun c j hc => ?_
    rw [hitRaw, firstFrame_delimit, afterFrame_delimit, hasPairRaw,
      (arcFields_frameAt hA c).1, (arcFields_frameAt hA c).2.1, decodeNat_eq_of_decode hc,
      decodeNat_eq_of_decode hr₁, decodeNat_eq_of_decode hr₂]
  rw [walkOkRaw, hidx, hcyc, hlen, hcov, sumRaw_decode hL, decodeNat_eq_of_decode hB]
  simp only [WalkOk, arc, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, not_lt]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, fun r hr => by simpa using h4 r hr, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun r hr => by simpa using h4 r hr⟩, h5⟩

/-! ### Soundness and completeness -/

-- Each arc of a nonempty walk ends where the next one starts, and the last one where the first one
-- starts, exactly when the walk is a chain whose last arc ends where its first arc starts.
private theorem cycle_iff (i : DirectedRuralPostmanInstance) (walk : List ℕ) :
    (walk = [] ∨ List.Forall₂ (fun j k => (arc i j).2.1 = (arc i k).1) walk
        (walk.tail ++ walk.take 1)) ↔
      walk.IsChain (fun j k => (arc i j).2.1 = (arc i k).1) ∧
        walk.getLast?.map (fun j => (arc i j).2.1) = walk.head?.map (fun j => (arc i j).1) := by
  cases walk with
  | nil => simp
  | cons j rest =>
    simp only [reduceCtorEq, false_or, List.tail_cons, List.take_succ_cons, List.take_zero]
    rw [← List.isChain_cons_append_singleton_iff_forall₂, List.isChain_append]
    obtain ⟨z, hz⟩ : ∃ z, (j :: rest).getLast? = some z :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    simp [hz]

private theorem qualifies_of_walkOk {i : DirectedRuralPostmanInstance} {walk lens : List ℕ}
    (h : WalkOk i walk lens) : Qualifies i walk := by
  obtain ⟨hlt, hcyc, hlen, hcov, hsum⟩ := h
  have hl : lens = walk.map fun j => (arc i j).2.2 := by
    clear hcyc hcov hsum hlt
    induction hlen with
    | nil => rfl
    | cons h _ ih => simp [← h, ih]
  subst hl
  obtain ⟨hchain, hclose⟩ := (cycle_iff i walk).mp hcyc
  refine ⟨hlt, hchain, hclose, fun r hr => ?_, hsum⟩
  obtain ⟨j, hj, h1, h2⟩ := hcov r hr
  exact ⟨j, hj, Prod.ext h1 h2⟩

private theorem walkOk_of_qualifies {i : DirectedRuralPostmanInstance} {walk : List ℕ}
    (h : Qualifies i walk) : WalkOk i walk (walk.map fun j => (arc i j).2.2) := by
  obtain ⟨hlt, hchain, hclose, hcov, hsum⟩ := h
  refine ⟨hlt, (cycle_iff i walk).mpr ⟨hchain, hclose⟩,
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => rfl), fun r hr => ?_, hsum⟩
  obtain ⟨j, hj, hjr⟩ := hcov r hr
  exact ⟨j, hj, by rw [← hjr], by rw [← hjr]⟩

/-! ### The verifier is polynomial-time -/

/-- The certificate: the walk, as arc indices, and the lengths of its arcs. -/
private abbrev Certificate := List ℕ × List ℕ

/-- **The verifier.** The instance and the certificate decode, and the raw checks pass. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DirectedRuralPostmanInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && (instOkRaw q.1 && walkOkRaw q.1 q.2)

private theorem polyHasPair {r a : List Bool → List Bool} (hr : IsPolyTime r)
    (ha : IsPolyTime a) : IsPolyTime fun s => hasPairRaw (r s) (a s) :=
  combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hr.comp polyFirstFrame))
    (polyNatEq ((ha.comp polyAfterFrame).comp polyFirstFrame) (hr.comp polyAfterFrame))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => instOkRaw (X s) && walkOkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hAs := (hX.comp hA).comp hF
  have hRs := ((hX.comp hA).comp hA).comp hF
  have hB := ((hX.comp hA).comp hA).comp hA
  have hWk := hW.comp hF
  have hLs := hW.comp hA
  have hArc : IsPolyTime fun s => arcOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) hF)
      (polyNatLt ((hA.comp hA).comp hF) hF))
      (polyNotB (polyNatEq (hA.comp hF) ((hA.comp hA).comp hF)))
  have hPair : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (polyHasPair hF hA) hA hF
  have hCount : IsPolyTime fun s =>
      countCheck false (pairCodes (firstFrame (afterFrame (X s)))) [true, true] :=
    (polyPair (hAs.comp (polyFrameMap _ _ _)) (polyConst [true, true])).comp
      (isPolyTime_countCheck false)
  have hInst := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (hN.comp polyIsEmpty)) (polyAllF hArc hN hAs)) hCount) (polyAllF hPair hAs hRs))
    (polyNotB (hB.comp polyIsEmpty))
  have hIdx : IsPolyTime fun s => indexOkRaw (firstFrame s) (afterFrame s) := polyFrameLt hA hF
  have hStep : IsPolyTime fun s =>
      stepOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq (((polyFrameAt (hA.comp hF) hF).comp hA).comp hF)
      ((polyFrameAt (hA.comp hA) hF).comp hF)
  have hLen : IsPolyTime fun s =>
      lengthOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq (((polyFrameAt (hA.comp hF) hF).comp hA).comp hA) (hA.comp hA)
  have hHit : IsPolyTime fun s => hitRaw (firstFrame s) (afterFrame s) :=
    polyHasPair (hF.comp hF) (polyFrameAt hA (hF.comp hA))
  have hCover : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hHit (polyPack hA (hF.comp hF)) (hF.comp hA)
  have hCycle := combine Bool.or (hWk.comp polyIsEmpty)
    (polyAll2 hStep hAs hWk (polyAppend (hWk.comp hA) ((hWk.comp hF).comp polyDelimit)))
  have hWalk := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hIdx hAs hWk) hCycle) (polyAll2 hLen hAs hWk hLs))
    (polyAllF hCover (polyPack hAs hWk) hRs)) (polyNotB (polyNatLt hB (hLs.comp polySumRaw)))
  exact combine Bool.and hInst hWalk

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable DirectedRuralPostmanInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

-- The length of every arc of a decoded instance has at most `|x|` binary digits.
private theorem size_length_le {x : List Bool} {i : DirectedRuralPostmanInstance}
    (hx : bitDecode x = some i) : ∀ a ∈ i.2.1, a.2.2.size ≤ x.length := by
  obtain ⟨n, arcs, req, B⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Ap, r₂, rfl, hAp, -⟩ := decoded_pair_parts hr₁
  have hf : ∀ (b : List Bool) (a : ℕ × ℕ × ℕ), bitDecode b = some a → a.2.2.size ≤ b.length := by
    intro b a hb
    obtain ⟨u, v, l⟩ := a
    obtain ⟨U, r, rfl, -, hr⟩ := decoded_pair_parts hb
    obtain ⟨V, L, rfl, -, hL⟩ := decoded_pair_parts hr
    have := size_decodeNat_le L
    rw [decodeNat_eq_of_decode hL] at this
    simp only [List.length_append, length_delimit]
    omega
  have hsum := sum_le_of_decode (fun a : ℕ × ℕ × ℕ => a.2.2.size) hf hAp
  intro a ha
  change a ∈ arcs at ha
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ × ℕ => a.2.2.size) ha)
  simp only [List.length_append, length_delimit]
  omega

/-- **The certificate is short.** The certificate of a qualifying walk with at most
`|A| (k + 1)` arcs is at most `7 (|x| + 1)³` bits long on an encoding `x` of the instance. -/
private theorem length_certificate_le {x : List Bool} {i : DirectedRuralPostmanInstance}
    (hx : bitDecode x = some i) {walk : List ℕ} (hq : Qualifies i walk)
    (hlen : walk.length ≤ i.2.1.length * (i.2.2.1.toFinset.card + 1)) :
    (bitEncode (walk, walk.map fun j => (arc i j).2.2)).length ≤ 7 * (x.length + 1) ^ 3 := by
  obtain ⟨n, arcs, req, B⟩ := i
  have hL : arcs.length ≤ x.length := decoded_middle_list_length_le hx
  have hk : req.toFinset.card ≤ x.length := by
    obtain ⟨Np, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hx
    obtain ⟨Ap, r₂, rfl, -, hr₂⟩ := decoded_pair_parts hr₁
    have := decoded_fst_list_length_le hr₂
    have := List.toFinset_card_le req
    simp only [List.length_append, length_delimit]
    omega
  have hW : (bitEncode walk).length ≤ walk.length * (2 * x.length + 1) :=
    list_nat_encode_length_le walk x.length fun j hj =>
      Nat.size_le.mpr ((hq.1 j hj).trans_le (hL.trans Nat.lt_two_pow_self.le))
  have hLs : (bitEncode (walk.map fun j => (arc (n, arcs, req, B) j).2.2)).length ≤
      walk.length * (2 * x.length + 1) := by
    have := list_nat_encode_length_le
      (walk.map fun j => (arc (n, arcs, req, B) j).2.2) x.length fun l hl => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
        have hj' : j < arcs.length := hq.1 j hj
        refine size_length_le hx _ ?_
        change arcs.getD j (0, 0, 0) ∈ arcs
        rw [List.getD_eq_getElem _ _ hj']
        exact List.getElem_mem hj'
    simpa using this
  have he : (bitEncode (walk, walk.map fun j => (arc (n, arcs, req, B) j).2.2)).length =
      2 * (bitEncode walk).length + 1 +
        (bitEncode (walk.map fun j => (arc (n, arcs, req, B) j).2.2)).length := by
    change (delimit (bitEncode walk) ++ _).length = _
    simp only [List.length_append, length_delimit]
  dsimp only at hlen
  have hwl : walk.length ≤ x.length * (x.length + 1) :=
    hlen.trans (Nat.mul_le_mul hL (by omega))
  rw [he]
  nlinarith

/-! ### Membership in NP -/

/-- **DIRECTED RURAL POSTMAN belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem directedRuralPostman_mem_NP :
    directedRuralPostmanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 7 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DirectedRuralPostmanInstance) x with
  | none => simp [directedRuralPostmanDec, hx, verify]
  | some i =>
    simp only [directedRuralPostmanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, walk₀, hq₀⟩
      obtain ⟨walk, hq, hlen⟩ := exists_short_qualifies _ walk₀ le_rfl hq₀
      refine ⟨bitEncode (walk, walk.map fun j => (arc i j).2.2), ?_, ?_⟩
      · simpa using length_certificate_le hx hq hlen
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          Bool.and_eq_true, instOkRaw_iff hx, walkOkRaw_iff hx (bitDecode_bitEncode _)]
        exact ⟨hw, walkOk_of_qualifies hq⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨walk, lens⟩ := c
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
          instOkRaw_iff hx, walkOkRaw_iff hx hw] at hv
        exact ⟨hv.1, walk, qualifies_of_walkOk hv.2⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedRuralPostman
