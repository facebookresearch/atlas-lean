/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# DIRECTED DISJOINT CONNECTING PATHS with `k = 2` belongs to NP

A certificate for an instance `(n, A, s₁, t₁, s₂, t₂)` is a triple `(m₁, m₂, I)` of lists of
natural numbers: the inner vertices of the two paths, which are `s₁ :: (m₁ ++ [t₁])` and
`s₂ :: (m₂ ++ [t₂])`, and one label for each arc. The check `check i c` asks that

* every arc has distinct endpoints below `n`, that positions of `A` holding the same arc hold the
  same label, and that the labels are distinct, so that the arcs are distinct (`arcOk`);
* each vertex of `s₁ :: m₁` is joined to the vertex at the same position of `m₁ ++ [t₁]` by an
  arc, and likewise for the second path (`stepsOk`);
* the two paths together list no vertex twice, which makes each path free of repeated vertices
  and the two paths vertex-disjoint (`List.nodup_append`).

The terminals need no separate test: they lie on the paths, so they are endpoints of arcs, hence
below `n`, and they are distinct because the paths list no vertex twice. The check compares
vertices without ever listing all of `0, …, n - 1`, so the certificate is short even when `n` is
much larger than the input.

* `check_sound`: a passing certificate gives a well-formed feasible instance.
* `check_complete`: a well-formed feasible instance passes the certificate of its two paths with
  the labels `0, …, |A| - 1`; such a certificate has at most `10 (|x| + 1)²` bits on an
  encoding `x` (`length_certificate_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`); `checkRaw_eq`
  relates it to `check`. Arcs are compared by their decoded values (`pairEqRaw`), and the
  distinctness of the labels and of the path vertices is tested on their canonical codes with the
  frame multiplicity check of `Cslib.Complexity.PolynomialEncoding.FrameCount`
  (`countCheck_normalizeFrames`).
* `directedTwoDisjointConnectingPaths_mem_NP`: DIRECTED DISJOINT CONNECTING PATHS with `k = 2`
  belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyAppend polyDelimit polyPair)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ## Helpers copied or adapted from other modules -/

-- Copy of the private `natStep` of `KAnonymityMemNP.lean`.
/-- The step of the normalizing scan: it copies a payload bit and remembers it. -/
private def normalizeStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `KAnonymityMemNP.lean`.
/-- The end of the normalizing scan: it appends `true` after a final `false`. -/
private def normalizeFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Adapted from the private `scan_nat_aux` and `scan_nat` of `KAnonymityMemNP.lean`.
/-- The normalizing scan gives the canonical encoding of the binary value of a payload. -/
private theorem scan_normalize (p : List Bool) :
    scan normalizeStep normalizeFinish none p = Cslib.Complexity.FramedCNF.normalizeNat p := by
  have h (q : Option Bool) :
      scan normalizeStep normalizeFinish q p = p ++ normalizeFinish (p.getLast?.or q) := by
    induction p generalizing q with
    | nil => rfl
    | cons b p ih =>
      simp only [scan, normalizeStep, ih, List.cons_append]
      cases p <;> simp [List.getLast?_cons]
  rw [h, Cslib.Complexity.FramedCNF.normalizeNat]
  cases p.getLast? with
  | none => simp [normalizeFinish]
  | some b => cases b <;> simp [normalizeFinish]

-- Adapted from the private `canonRows` of `KAnonymityMemNP.lean`.
/-- The numbers of a raw list of numbers, each written in its canonical binary code. -/
private def normalizeFrames : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap normalizeStep normalizeFinish none

-- Adapted from the private `canon_iff` and `countCheck_frames` of `KAnonymityMemNP.lean`.
/-- On a raw list that decodes to the list `as` of numbers, the frame-multiplicity test on the
normalized numbers says that `as` has no repeated entry. -/
private theorem countCheck_normalizeFrames {R : List Bool} {as : List ℕ}
    (h : bitDecode R = some as) :
    countCheck false (normalizeFrames R) [true, true] = decide as.Nodup := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  have he : normalizeFrames R = (((bs.map decodeNat).map bitEncode).map delimit).flatten := by
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, normalizeFrames,
      Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
    simp [scan_normalize, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.bitEncode_nat, Function.comp_def]
  have hinj : Function.Injective (bitEncode : ℕ → List Bool) :=
    (BitstringEncoding.toEncoding (α := ℕ)).encode_injective
  rw [he, countCheck, undelimitBlocks_flatten_delimit, Bool.eq_iff_iff, List.all_eq_true,
    decide_eq_true_iff, ← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ (bs.map decodeNat).map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

-- Copy of the private `pairEqRaw` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- The raw pair of numbers `p` equals the raw pair of numbers `k`, read on `delimit k ++ p`:
both components have the same values. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

-- Adapted from the private `pairEqRaw_eq` of `MaximumLeafSpanningTreeMemNP.lean`.
/-- On decoded pairs of numbers, `pairEqRaw` is equality. -/
private theorem pairEqRaw_eq {k p : List Bool} {a b : ℕ × ℕ} (hk : bitDecode k = some a)
    (hp : bitDecode p = some b) : pairEqRaw k p = decide (b = a) := by
  obtain ⟨hk₁, hk₂⟩ := decode_pair_fields hk
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  rw [pairEqRaw, Option.some.inj hk₁, Option.some.inj hk₂, Option.some.inj hp₁,
    Option.some.inj hp₂, Bool.eq_iff_iff]
  simp [Prod.ext_iff]

-- Adapted from the `hPair` step of the private `polyCheckRaw` of
-- `MinimumEquivalentDigraphMemNP.lean`.
private theorem isPolyTime_pairEqRaw :
    IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
    (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))

-- Written for this module: the label test that `arcRaw` below runs at each position of the arc
-- list.
/-- For an arc `f` at a position labelled `j`, read on `delimit d ++ delimit f ++ j` with
`d = delimit e ++ k`: if `f` is the arc `e`, then `j` has the value of the label `k`. -/
private def sameLabelRaw (d f j : List Bool) : Bool :=
  !pairEqRaw (firstFrame d) f || decide (decodeNat j = decodeNat (afterFrame d))

-- The endpoint test is adapted from the private `arcOkRaw` of
-- `MinimumEquivalentDigraphMemNP.lean`.
/-- The arc `e` at a position labelled `k`, read on `delimit c ++ delimit e ++ k` with
`c = delimit N ++ delimit A ++ I`: the endpoints of `e` are distinct and below `N`, and every
position of `A` holding `e` is labelled `k` in `I`. -/
private def arcRaw (c e k : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)) &&
      !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))) &&
    all2 sameLabelRaw (delimit e ++ k) (firstFrame (afterFrame c)) (afterFrame (afterFrame c))

-- Adapted from the private `verify`, `verify_of_decode`, `verify_of_decode_none_left`,
-- `verify_of_decode_none_right` and `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`, and from
-- the proof of its `conjunctiveBooleanQuery_mem_NP`.
/-- Membership in NP from a polynomial-time raw check that reads a check on decoded values, with
soundness and completeness for certificates of polynomial size. -/
private theorem mem_NP_of_check {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {L : DecisionProblem} {P : α → Prop}
    (hL : ∀ x, L x = true ↔ ∃ i, bitDecode (α := α) x = some i ∧ P i)
    {check : α → β → Bool} {R : List Bool → List Bool → Bool}
    (hR : ∀ {x w : List Bool} {i : α} {c : β}, bitDecode x = some i → bitDecode w = some c →
      R x w = check i c)
    (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hpoly : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s))
    (q : Polynomial ℕ) (hsound : ∀ i c, check i c = true → P i)
    (hcomplete : ∀ x i, bitDecode x = some i → P i →
      ∃ c : β, check i c = true ∧ (bitEncode c).length ≤ q.eval x.length) :
    L ∈ Cslib.Complexity.NP := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hV := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hpoly hX hW)
  refine ⟨q, fun z => (bitDecode (α := α) z.1).isSome && (bitDecode (α := β) z.2).isSome &&
    R z.1 z.2, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hV fun z => ?_,
    fun x => ?_⟩
  · obtain ⟨x, w⟩ := z
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  · rw [hL]
    constructor
    · rintro ⟨i, hx, hP⟩
      obtain ⟨c, hc, hlen⟩ := hcomplete x i hx hP
      exact ⟨bitEncode c, hlen, by simp [hx, hR hx (bitDecode_bitEncode c), hc]⟩
    · rintro ⟨w, -, hv⟩
      cases hx : bitDecode (α := α) x with
      | none => simp [hx] at hv
      | some i =>
        cases hw : bitDecode (α := β) w with
        | none => simp [hw] at hv
        | some c =>
          simp only [hx, hw, Option.isSome_some, Bool.true_and, hR hx hw] at hv
          exact ⟨i, rfl, hsound i c hv⟩

/-! ## The check on decoded instances -/

/-- The certificate: the inner vertices of a path from `s₁` to `t₁`, the inner vertices of a path
from `s₂` to `t₂`, and one label for each arc. -/
private abbrev Certificate := List ℕ × List ℕ × List ℕ

/-- The arc `a` at a position of `A` labelled `j`: its endpoints are distinct and below `n`, and
every position of `A` that holds `a` is labelled `j` in `I`. -/
private def arcOk (n : ℕ) (A : List (ℕ × ℕ)) (I : List ℕ) (a : ℕ × ℕ) (j : ℕ) : Bool :=
  (decide (a.1 < n) && decide (a.2 < n) && !decide (a.1 = a.2)) &&
    (decide (A.length = I.length) &&
      (A.zip I).all fun f => !decide (f.1 = a) || decide (f.2 = j))

/-- The vertices `s :: m` are joined, position by position, to the vertices `m ++ [t]` by arcs
of `A`. -/
private def stepsOk (A : List (ℕ × ℕ)) (s : ℕ) (m : List ℕ) (t : ℕ) : Bool :=
  decide ((s :: m).length = (m ++ [t]).length) &&
    ((s :: m).zip (m ++ [t])).all fun e => A.any fun a => decide (a = (e.1, e.2))

/-- The check of a certificate `(m₁, m₂, I)` against a decoded instance `(n, A, s₁, t₁, s₂, t₂)`.
-/
private def check : DirectedTwoDisjointConnectingPathsInstance → Certificate → Bool
  | (n, A, s₁, t₁, s₂, t₂), (m₁, m₂, I) =>
    (decide (A.length = I.length) && (A.zip I).all fun e => arcOk n A I e.1 e.2) &&
      decide I.Nodup && stepsOk A s₁ m₁ t₁ && stepsOk A s₂ m₂ t₂ &&
      decide ((s₁ :: (m₁ ++ [t₁])) ++ (s₂ :: (m₂ ++ [t₂]))).Nodup

/-- `stepsOk A s m t` says that `s :: (m ++ [t])` is a chain along the arcs of `A`. -/
private theorem stepsOk_iff (A : List (ℕ × ℕ)) (s : ℕ) (m : List ℕ) (t : ℕ) :
    stepsOk A s m t = true ↔ (s :: (m ++ [t])).IsChain fun u v => (u, v) ∈ A := by
  rw [List.isChain_iff_forall₂, List.forall₂_iff_zip, ← List.cons_append, List.dropLast_concat]
  simp [stepsOk, List.any_eq_true]

/-- Every vertex of a chain along the arcs of `A` with at least two vertices is an endpoint of an
arc of `A`. -/
private theorem mem_endpoints {A : List (ℕ × ℕ)} :
    ∀ {l : List ℕ}, (l.IsChain fun u v => (u, v) ∈ A) → 2 ≤ l.length → ∀ v ∈ l,
      v ∈ A.map Prod.fst ++ A.map Prod.snd
  | [], _, h, _, _ => by simp at h
  | [_], _, h, _, _ => by simp at h
  | u :: w :: l, hc, _, v, hv => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨(v, w), hc.1, rfl⟩)
    · rcases l with _ | ⟨x, l⟩
      · obtain rfl : v = w := by simpa using hv
        exact List.mem_append_right _ (List.mem_map.mpr ⟨(u, v), hc.1, rfl⟩)
      · exact mem_endpoints hc.2 (by simp) v hv

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : DirectedTwoDisjointConnectingPathsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ DirectedTwoDisjointConnectingPathsFeasible i := by
  obtain ⟨n, A, s₁, t₁, s₂, t₂⟩ := i
  obtain ⟨m₁, m₂, I⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, stepsOk_iff] at h
  obtain ⟨⟨⟨⟨⟨hlen, harc⟩, hI⟩, hp⟩, hq⟩, hnd⟩ := h
  have hZ₁ : (A.zip I).map Prod.fst = A := List.map_fst_zip (by omega)
  have hZ₂ : (A.zip I).map Prod.snd = I := List.map_snd_zip (by omega)
  have hok : ∀ e ∈ A.zip I, (e.1.1 < n ∧ e.1.2 < n ∧ e.1.1 ≠ e.1.2) ∧
      ∀ f ∈ A.zip I, f.1 = e.1 → f.2 = e.2 := by
    intro e he
    have := harc e he
    simp only [arcOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at this
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, -, h₄⟩ := this
    exact ⟨⟨h₁, h₂, h₃⟩, fun f hf hfe => (h₄ f hf).resolve_left (not_not.mpr hfe)⟩
  have hrange : ∀ e ∈ A, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    rw [← hZ₁] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact (hok p hp).1
  have hAnd : A.Nodup := by
    rw [← hZ₁]
    have hZ : (A.zip I).Nodup := List.Nodup.of_map Prod.snd (by rw [hZ₂]; exact hI)
    exact hZ.map_on fun e he f hf hef => Prod.ext hef ((hok e he).2 f hf hef.symm).symm
  have hlt : ∀ v ∈ (s₁ :: (m₁ ++ [t₁])) ++ (s₂ :: (m₂ ++ [t₂])), v < n := by
    intro v hv
    have hend : v ∈ A.map Prod.fst ++ A.map Prod.snd := by
      rcases List.mem_append.mp hv with hv | hv
      · exact mem_endpoints hp (by simp) v hv
      · exact mem_endpoints hq (by simp) v hv
    rcases List.mem_append.mp hend with he | he
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
      exact (hrange e he').1
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
      exact (hrange e he').2.1
  obtain ⟨hpn, hqn, -⟩ := List.nodup_append.mp hnd
  have hsub : [s₁, t₁, s₂, t₂].Sublist ((s₁ :: (m₁ ++ [t₁])) ++ (s₂ :: (m₂ ++ [t₂]))) := by
    rw [List.cons_append, List.append_assoc, List.singleton_append]
    exact (List.sublist_append_of_sublist_right
      (((List.sublist_append_right m₂ [t₂]).cons_cons s₂).cons_cons t₁)).cons_cons s₁
  refine ⟨⟨⟨hAnd, hrange⟩, fun v hv => hlt v (hsub.subset hv), hnd.sublist hsub⟩,
    s₁ :: (m₁ ++ [t₁]), s₂ :: (m₂ ++ [t₂]), ⟨rfl, ?_, hpn, hp⟩, ⟨rfl, ?_, hqn, hq⟩,
    List.disjoint_of_nodup_append hnd⟩
  · rw [← List.cons_append, List.getLast?_concat]
  · rw [← List.cons_append, List.getLast?_concat]

/-- A list that starts at `s ≠ t` and ends at `t` is `s`, inner vertices, then `t`. -/
private theorem exists_inner {p : List ℕ} {s t : ℕ} (hs : p.head? = some s)
    (ht : p.getLast? = some t) (hst : s ≠ t) : ∃ m, p = s :: (m ++ [t]) := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp ht
  cases ys with
  | nil => exact absurd (by simpa using hs.symm) hst
  | cons a ys =>
    obtain rfl : a = s := by simpa using hs
    exact ⟨ys, rfl⟩

/-- **Completeness.** A well-formed feasible instance passes the certificate of its two paths
with the labels `0, …, |A| - 1`, whose inner vertices, at most `2 |A|` in all, are below `n`. -/
private theorem check_complete {i : DirectedTwoDisjointConnectingPathsInstance}
    (hw : WellFormed i) (hf : DirectedTwoDisjointConnectingPathsFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.2.2 = List.range i.2.1.length ∧
      c.1.length + c.2.1.length ≤ 2 * i.2.1.length ∧ ∀ v ∈ c.1 ++ c.2.1, v < i.1 := by
  obtain ⟨n, A, s₁, t₁, s₂, t₂⟩ := i
  obtain ⟨⟨hAnd, hA⟩, -, hdist⟩ := hw
  obtain ⟨p, q, ⟨hp₁, hp₂, hp₃, hp₄⟩, ⟨hq₁, hq₂, hq₃, hq₄⟩, hpq⟩ := hf
  dsimp only at hAnd hA hdist hp₁ hp₂ hp₄ hq₁ hq₂ hq₄ ⊢
  have h₁ : s₁ ≠ t₁ := fun h => by simp [h] at hdist
  have h₂ : s₂ ≠ t₂ := fun h => by simp [h] at hdist
  obtain ⟨m₁, rfl⟩ := exists_inner hp₁ hp₂ h₁
  obtain ⟨m₂, rfl⟩ := exists_inner hq₁ hq₂ h₂
  have hnd : ((s₁ :: (m₁ ++ [t₁])) ++ (s₂ :: (m₂ ++ [t₂]))).Nodup :=
    List.nodup_append.mpr ⟨hp₃, hq₃, fun a ha b hb hab => hpq ha (hab ▸ hb)⟩
  have hend : ∀ v ∈ (s₁ :: (m₁ ++ [t₁])) ++ (s₂ :: (m₂ ++ [t₂])),
      v ∈ A.map Prod.fst ++ A.map Prod.snd := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact mem_endpoints hp₄ (by simp) v hv
    · exact mem_endpoints hq₄ (by simp) v hv
  refine ⟨(m₁, m₂, List.range A.length), ?_, rfl, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, stepsOk_iff]
    refine ⟨⟨⟨⟨⟨by simp, fun e he => ?_⟩, List.nodup_range⟩, hp₄⟩, hq₄⟩, hnd⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have hkA : k < A.length := by simpa using hk
    obtain ⟨h₁, h₂, h₃⟩ := hA _ (List.getElem_mem hkA)
    simp only [arcOk, List.getElem_zip, List.getElem_range, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.length_range]
    refine ⟨⟨⟨h₁, h₂⟩, h₃⟩, trivial, fun f hf => ?_⟩
    obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hf
    have hk'A : k' < A.length := by simpa using hk'
    simp only [List.getElem_zip, List.getElem_range]
    by_cases hkk : k' = k
    · exact Or.inr hkk
    · exact Or.inl fun h => hkk ((hAnd.getElem_inj_iff).mp h)
  · have hlen := (hnd.subperm hend).length_le
    simp only [List.length_append, List.length_cons, List.length_map] at hlen ⊢
    omega
  · intro v hv
    have hv' : v ∈ (s₁ :: (m₁ ++ [t₁])) ++ (s₂ :: (m₂ ++ [t₂])) := by
      rcases List.mem_append.mp hv with hv | hv <;> simp [hv]
    rcases List.mem_append.mp (hend v hv') with he | he
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
      exact (hA e he').1
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
      exact (hA e he').2.1

/-! ## The check on raw bit strings -/

/-- The check on the raw fields `N`, `A`, `S₁`, `T₁`, `S₂`, `T₂` of an instance and `M₁`, `M₂`,
`I` of a certificate. A step from `u` to `v` along the arc list `c`, read on
`delimit c ++ delimit u ++ v`, asks that some arc of `c` goes from `u` to `v`. -/
private def checkFields (N A S₁ T₁ S₂ T₂ M₁ M₂ I : List Bool) : Bool :=
  all2 arcRaw (delimit N ++ (delimit A ++ I)) A I &&
    countCheck false (normalizeFrames I) [true, true] &&
    all2 (fun c u v => anyF pairEqRaw (delimit u ++ v) c) A (delimit S₁ ++ M₁) (M₁ ++ delimit T₁) &&
    all2 (fun c u v => anyF pairEqRaw (delimit u ++ v) c) A (delimit S₂ ++ M₂) (M₂ ++ delimit T₂) &&
    countCheck false
      (normalizeFrames ((delimit S₁ ++ (M₁ ++ delimit T₁)) ++ (delimit S₂ ++ (M₂ ++ delimit T₂))))
      [true, true]

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
    (firstFrame (afterFrame (afterFrame (afterFrame x))))
    (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame x)))))
    (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x)))))
    (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

/-! ## The raw check reads the decoded instance -/

/-- Concatenated raw lists of numbers decode to the concatenated lists. -/
private theorem decode_append {r₁ r₂ : List Bool} {l₁ l₂ : List ℕ}
    (h₁ : bitDecode r₁ = some l₁) (h₂ : bitDecode r₂ = some l₂) :
    bitDecode (r₁ ++ r₂) = some (l₁ ++ l₂) := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h₁ h₂ ⊢
  obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb₁,
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb₂, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit]
  simp

/-- A raw path `delimit S ++ M ++ delimit T` decodes to its start, its inner vertices and its
end. -/
private theorem decode_path {S M T : List Bool} {m : List ℕ} (hM : bitDecode M = some m) :
    bitDecode (delimit S ++ M) = some (decodeNat S :: m) ∧
      bitDecode (M ++ delimit T) = some (m ++ [decodeNat T]) ∧
      bitDecode (delimit S ++ (M ++ delimit T)) = some (decodeNat S :: (m ++ [decodeNat T])) := by
  have hT : bitDecode (α := List ℕ) (delimit T) = some [decodeNat T] := by
    have h := Cslib.Complexity.PolynomialEncoding.decode_list_delimit (α := ℕ) T []
    rw [List.append_nil] at h
    rw [h]
    rfl
  have hMT := decode_append hM hT
  refine ⟨?_, hMT, ?_⟩
  · rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hM]
    rfl
  · rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hMT]
    rfl

private theorem arcRaw_eq {N Ar Ir e k : List Bool} {A : List (ℕ × ℕ)} {I : List ℕ}
    {a : ℕ × ℕ} (hA : bitDecode Ar = some A) (hI : bitDecode Ir = some I)
    (he : bitDecode e = some a) :
    arcRaw (delimit N ++ (delimit Ar ++ Ir)) e k = arcOk (decodeNat N) A I a (decodeNat k) := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  have hl : all2 sameLabelRaw (delimit e ++ k) Ar Ir =
      (decide (A.length = I.length) &&
        (A.zip I).all fun f => !decide (f.1 = a) || decide (f.2 = decodeNat k)) := by
    refine all2_decode (Q := fun b j => !decide (b = a) || decide (j = decodeNat k)) hA hI
      fun f j b j' hf hj => ?_
    rw [sameLabelRaw, firstFrame_delimit, afterFrame_delimit, pairEqRaw_eq he hf,
      Option.some.inj hj]
  rw [arcRaw, arcOk, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit,
    afterFrame_delimit, Option.some.inj he₁, Option.some.inj he₂, hl]

private theorem checkFields_eq {N Ar S₁ T₁ S₂ T₂ M₁ M₂ Ir : List Bool} {A : List (ℕ × ℕ)}
    {m₁ m₂ I : List ℕ} (hA : bitDecode Ar = some A) (hM₁ : bitDecode M₁ = some m₁)
    (hM₂ : bitDecode M₂ = some m₂) (hI : bitDecode Ir = some I) :
    checkFields N Ar S₁ T₁ S₂ T₂ M₁ M₂ Ir =
      check (decodeNat N, A, decodeNat S₁, decodeNat T₁, decodeNat S₂, decodeNat T₂)
        (m₁, m₂, I) := by
  obtain ⟨hP₁, hP₂, hP⟩ := decode_path (S := S₁) (T := T₁) hM₁
  obtain ⟨hQ₁, hQ₂, hQ⟩ := decode_path (S := S₂) (T := T₂) hM₂
  have hstep : ∀ u v x y, bitDecode u = some x → bitDecode v = some y →
      anyF pairEqRaw (delimit u ++ v) Ar = A.any fun a => decide (a = (x, y)) := by
    intro u v x y hu hv
    obtain rfl : decodeNat u = x := Option.some.inj hu
    obtain rfl : decodeNat v = y := Option.some.inj hv
    have hk : bitDecode (α := ℕ × ℕ) (delimit u ++ v) = some (decodeNat u, decodeNat v) := by
      rw [Cslib.Complexity.PolynomialEncoding.NatPair.decode_pair_nat, undelimit_delimit]
      rfl
    exact anyF_decode hA fun f b hf => pairEqRaw_eq hk hf
  have harcs : all2 arcRaw (delimit N ++ (delimit Ar ++ Ir)) Ar Ir =
      (decide (A.length = I.length) && (A.zip I).all fun e => arcOk (decodeNat N) A I e.1 e.2) := by
    refine all2_decode (Q := fun a j => arcOk (decodeNat N) A I a j) hA hI
      fun e k a j he hk => ?_
    rw [arcRaw_eq hA hI he, Option.some.inj hk]
  have hsteps₁ : all2 (fun c u v => anyF pairEqRaw (delimit u ++ v) c) Ar (delimit S₁ ++ M₁)
      (M₁ ++ delimit T₁) =
      stepsOk A (decodeNat S₁) m₁ (decodeNat T₁) :=
    all2_decode (Q := fun x y => A.any fun a => decide (a = (x, y))) hP₁ hP₂ hstep
  have hsteps₂ : all2 (fun c u v => anyF pairEqRaw (delimit u ++ v) c) Ar (delimit S₂ ++ M₂)
      (M₂ ++ delimit T₂) =
      stepsOk A (decodeNat S₂) m₂ (decodeNat T₂) :=
    all2_decode (Q := fun x y => A.any fun a => decide (a = (x, y))) hQ₁ hQ₂ hstep
  rw [checkFields, harcs, countCheck_normalizeFrames hI, hsteps₁, hsteps₂,
    countCheck_normalizeFrames (decode_append hP hQ)]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DirectedTwoDisjointConnectingPathsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, A, s₁, t₁, s₂, t₂⟩ := i
  obtain ⟨m₁, m₂, I⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hS₁, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hT₁, hx₄⟩ := decode_pair_fields hx₃
  obtain ⟨hS₂, hT₂⟩ := decode_pair_fields hx₄
  obtain ⟨hM₁, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hM₂, hI⟩ := decode_pair_fields hw₁
  rw [checkRaw, checkFields_eq hA hM₁ hM₂ hI, Option.some.inj hN, Option.some.inj hS₁,
    Option.some.inj hT₁, Option.some.inj hS₂, Option.some.inj hT₂]

/-! ## The raw check is polynomial-time -/

private theorem polyCheckFields {N Ar S₁ T₁ S₂ T₂ M₁ M₂ Ir : List Bool → List Bool}
    (hN : IsPolyTime N) (hAr : IsPolyTime Ar) (hS₁ : IsPolyTime S₁) (hT₁ : IsPolyTime T₁)
    (hS₂ : IsPolyTime S₂) (hT₂ : IsPolyTime T₂) (hM₁ : IsPolyTime M₁) (hM₂ : IsPolyTime M₂)
    (hIr : IsPolyTime Ir) :
    IsPolyTime fun s =>
      checkFields (N s) (Ar s) (S₁ s) (T₁ s) (S₂ s) (T₂ s) (M₁ s) (M₂ s) (Ir s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hSame : IsPolyTime fun s =>
      sameLabelRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have h := (polyPack (hF.comp hF) (hA.comp hF)).comp isPolyTime_pairEqRaw
    simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at h
    exact combine Bool.or (polyNotB h) (polyNatEq (hA.comp hA) (hF.comp hA))
  -- The endpoint part follows the `hArc` step of the private `polyCheckRaw` of
  -- `MinimumEquivalentDigraphMemNP.lean`.
  have hArc : IsPolyTime fun s =>
      arcRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt ((hA.comp hF).comp hF) (hF.comp hF))
      (polyNatLt ((hA.comp hF).comp hA) (hF.comp hF)))
      (polyNotB (polyNatEq ((hA.comp hF).comp hF) ((hA.comp hF).comp hA))))
      (polyAll2 hSame (polyPack (hA.comp hF) (hA.comp hA)) ((hF.comp hA).comp hF)
        ((hF.comp hA).comp hA))
  have hStep : IsPolyTime fun s =>
      anyF pairEqRaw (delimit (firstFrame (afterFrame s)) ++ afterFrame (afterFrame s))
        (firstFrame s) :=
    polyAnyF isPolyTime_pairEqRaw (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hCount {f : List Bool → List Bool} (hf : IsPolyTime f) :
      IsPolyTime fun s => countCheck false (normalizeFrames (f s)) [true, true] :=
    (polyPair (hf.comp (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap normalizeStep
      normalizeFinish none))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (isPolyTime_countCheck false)
  have hP := polyPack hS₁ (polyAppend hM₁ (hT₁.comp polyDelimit))
  have hQ := polyPack hS₂ (polyAppend hM₂ (hT₂.comp polyDelimit))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 hArc (polyPack hN (polyPack hAr hIr)) hAr hIr) (hCount hIr))
    (polyAll2 (P := fun c u v => anyF pairEqRaw (delimit u ++ v) c) hStep hAr (polyPack hS₁ hM₁)
      (polyAppend hM₁ (hT₁.comp polyDelimit))))
    (polyAll2 (P := fun c u v => anyF pairEqRaw (delimit u ++ v) c) hStep hAr (polyPack hS₂ hM₂)
      (polyAppend hM₂ (hT₂.comp polyDelimit))))
    (hCount (polyAppend hP hQ))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h₁ := hX.comp hA
  have h₂ := h₁.comp hA
  have h₃ := h₂.comp hA
  have h₄ := h₃.comp hA
  exact polyCheckFields (hX.comp hF) (h₁.comp hF) (h₂.comp hF) (h₃.comp hF) (h₄.comp hF)
    (h₄.comp hA) (hW.comp hF) ((hW.comp hA).comp hF) ((hW.comp hA).comp hA)

/-! ## The certificate is short -/

/-- **The certificate is short.** Let `x` be a bit string that decodes to an instance
`(n, A, s₁, t₁, s₂, t₂)`. A certificate whose labels are `0, …, |A| - 1` and whose inner
vertices, at most `2 |A|` in all, are below `n` has an encoding of at most `10 (|x| + 1)²`
bits. -/
private theorem length_certificate_le {x : List Bool}
    {i : DirectedTwoDisjointConnectingPathsInstance} (hx : bitDecode x = some i) {c : Certificate}
    (hI : c.2.2 = List.range i.2.1.length) (hlen : c.1.length + c.2.1.length ≤ 2 * i.2.1.length)
    (hlt : ∀ v ∈ c.1 ++ c.2.1, v < i.1) :
    (bitEncode c).length ≤ 10 * (x.length + 1) ^ 2 := by
  obtain ⟨n, A, r⟩ := i
  obtain ⟨m₁, m₂, I⟩ := c
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ap, Rp, rfl, hAp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  dsimp only at hI hlen hlt
  subst hI
  have hL : A.length ≤ Ap.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAp
  have hS : n.size ≤ Np.length + 1 := by
    rw [← Option.some.inj hNp, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  have h₁ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le m₁ n.size
    fun v hv => Nat.size_le_size (hlt v (List.mem_append_left _ hv)).le
  have h₂ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le m₂ n.size
    fun v hv => Nat.size_le_size (hlt v (List.mem_append_right _ hv)).le
  have h₃ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
    (List.range A.length) A.length
    fun k hk => Nat.size_le.mpr ((List.mem_range.mp hk).trans Nat.lt_two_pow_self)
  have he : bitEncode (m₁, m₂, List.range A.length) =
      delimit (bitEncode m₁) ++ (delimit (bitEncode m₂) ++ bitEncode (List.range A.length)) :=
    rfl
  rw [he]
  simp only [List.length_append, length_delimit, List.length_range] at h₃ ⊢
  set X := 2 * Np.length + 1 + (2 * Ap.length + 1 + Rp.length)
  have hAX : A.length ≤ X := by omega
  have hSX : 2 * n.size + 1 ≤ 2 * X + 1 := by omega
  have h₄ : m₁.length * (2 * n.size + 1) + m₂.length * (2 * n.size + 1) ≤
      (2 * X) * (2 * X + 1) := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul (by omega) hSX
  have h₅ : A.length * (2 * A.length + 1) ≤ X * (2 * X + 1) :=
    Nat.mul_le_mul hAX (by omega)
  nlinarith

/-- **DIRECTED DISJOINT CONNECTING PATHS with `k = 2` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem directedTwoDisjointConnectingPaths_mem_NP :
    directedTwoDisjointConnectingPathsDec ∈ Cslib.Complexity.NP := by
  classical
  have hinst : PolyDecodable DirectedTwoDisjointConnectingPathsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list polyDecodable_nat))
  refine mem_NP_of_check
    (P := fun i => WellFormed i ∧ DirectedTwoDisjointConnectingPathsFeasible i)
    (fun x => ?_) checkRaw_eq hinst hcert polyCheckRaw (Polynomial.C 10 * (Polynomial.X + 1) ^ 2)
    (fun _ _ h => check_sound h) ?_
  · cases hx : bitDecode (α := DirectedTwoDisjointConnectingPathsInstance) x <;>
      simp [directedTwoDisjointConnectingPathsDec, hx]
  · rintro x i hx ⟨hw, hf⟩
    obtain ⟨c, hc, hI, hlen, hlt⟩ := check_complete hw hf
    exact ⟨c, hc, by simpa using length_certificate_le hx hI hlen hlt⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths
