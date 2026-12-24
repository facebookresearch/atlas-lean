/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestPathWithForbiddenPairsDefs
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

/-!
# LONGEST PATH WITH FORBIDDEN PAIRS belongs to NP

A certificate is a list `p` of vertices: the path. The check `check i p` asks that the instance
`(n, E, C, K)` is well formed, that `p` has more than `K` entries, that its entries are distinct
and below `n`, that every two consecutive entries are joined by an edge of `E`, and that no pair
of `C` has two different entries that both occur in `p`.

* `check_iff`: the check passes exactly on a well-formed instance and a list that witnesses its
  feasibility.
* `length_encode_path_le`: a list of at least two distinct entries below `n` in which consecutive
  entries are joined by an edge of `E` has an encoding of at most `4 (|x| + 1)²` bits when `x`
  decodes to the instance `(n, E, C, K)`.
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`); `checkRaw_eq` relates
  it to `check`, and the verifier `verify checkRaw` also tests that the instance and the certificate
  decode (`polyVerify`). Two lists are tested for repeated entries by the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` after their binary numbers are made
  canonical by finite-state scans mapped over the frames
  (`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`): the edges of `E`, and the entries
  of `p`.
* `longestPathWithForbiddenPairs_mem_NP`: LONGEST PATH WITH FORBIDDEN PAIRS belongs to NP.

## Implementation notes

The consecutive entries of `p` are read in lockstep with the list `p.tail ++ [n]`.

The section *Helpers copied from other modules* holds every helper copied or closely adapted from
private code of another module, each with a note naming its source: from
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, `size_decodeNat_le`, and `verify`,
`verify_of_decode`, `verify_of_decode_none_left`, `verify_of_decode_none_right` and `polyVerify`,
generalized over the raw check; from `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, `natStep`,
`natFinish`, `scan_nat_aux` and `scan_nat`, and `countCheck_encode`, adapted from its
`countCheck_frames` and `canon_iff`; from
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`, `blocks_of_decode`. One more
helper, `scan_pair_first`, adapted from the private `scan_pair_first` of
`CSLibExt.Computability.Complexity.Karp.PairedPartition`, stays with the scan it describes in the
section *Normalizing binary numbers inside frames*, with its own note. Outside the first
section, `Certificate`, `checkRaw`, `checkRaw_eq`, `polyCheckRaw` and the proof of
`longestPathWithForbiddenPairs_mem_NP` follow the private declarations of the same names, and the
proof of the public theorem, of `ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestPathWithForbiddenPairs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the vertices of a path, in order. -/
private abbrev Certificate := List ℕ

/-- `edgeIn E u v`: `(u, v)` or `(v, u)` is an entry of the edge list `E`. -/
private def edgeIn (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- `edgeOk n E e`: the edge `e` has endpoints below `n`, distinct endpoints, and a reversal that
is not an entry of `E`. -/
private def edgeOk (n : ℕ) (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !E.any fun f => decide (f.1 = e.2) && decide (f.2 = e.1)

/-- `pairOk n c`: both entries of the pair `c` are below `n`. -/
private def pairOk (n : ℕ) (c : ℕ × ℕ) : Bool :=
  decide (c.1 < n) && decide (c.2 < n)

/-- `avoids p c`: the pair `c` has equal entries, or one of its entries is not an entry of `p`. -/
private def avoids (p : Certificate) (c : ℕ × ℕ) : Bool :=
  decide (c.1 = c.2) || !(p.contains c.1 && p.contains c.2)

-- The lists `p` and `p.tail ++ [n]` have the same length exactly when `p` is nonempty. The last
-- entry of `p` is paired with the vertex count `n`, which is no vertex, and such a pair passes.
/-- `chainOk n E p`: the lists `p` and `p.tail ++ [n]` have the same length, and for each position
the entry `u` of `p` and the entry `v` of `p.tail ++ [n]` there satisfy `edgeIn E u v` or
`v = n`. -/
private def chainOk (n : ℕ) (E : List (ℕ × ℕ)) (p : Certificate) : Bool :=
  decide (p.length = (p.tail ++ [n]).length) &&
    (p.zip (p.tail ++ [n])).all fun q => edgeIn E q.1 q.2 || decide (q.2 = n)

/-- The check of a certificate `p` against a decoded instance `(n, E, C, K)`. -/
private def check (i : LongestPathWithForbiddenPairsInstance) (p : Certificate) : Bool :=
  decide i.2.1.Nodup && i.2.1.all (edgeOk i.1 i.2.1) && i.2.2.1.all (pairOk i.1) &&
    decide (0 < i.2.2.2) && decide (i.2.2.2 < p.length) && decide p.Nodup &&
    p.all (fun v => decide (v < i.1)) && chainOk i.1 i.2.1 p && i.2.2.1.all (avoids p)

private theorem edgeIn_iff (E : List (ℕ × ℕ)) (u v : ℕ) :
    edgeIn E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [edgeIn, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e₁, e₂⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem edgeOk_iff (n : ℕ) (E : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    edgeOk n E e = true ↔ e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.any_eq_false, not_and, and_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂, h₃, fun h => h₄ _ h rfl rfl⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, h₂, h₃, fun f hf hf₁ hf₂ => h₄ (by rw [← hf₁, ← hf₂]; exact hf)⟩

private theorem avoids_iff (p : Certificate) (c : ℕ × ℕ) :
    avoids p c = true ↔ (c.1 ∈ p → c.2 ∈ p → c.1 = c.2) := by
  rw [avoids, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    ← Bool.not_eq_true, ← Bool.not_eq_true, List.contains_iff_mem, List.contains_iff_mem]
  tauto

/-- Pairing each entry of a list `l` with the entry after it, and the last entry with a value `s`
that is not an entry of `l`: the pairs whose second component is not `s` all satisfy `R` exactly
when consecutive entries of `l` satisfy `R`. -/
private theorem forall_zip_tail_iff {X : Type} (R : X → X → Prop) {s : X} :
    ∀ {l : List X}, s ∉ l →
      ((∀ q ∈ l.zip (l.tail ++ [s]), R q.1 q.2 ∨ q.2 = s) ↔ l.IsChain R)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, hs => by
    have hb : b ≠ s := fun h => hs (h ▸ by simp)
    have ih := forall_zip_tail_iff R (l := b :: t) (fun h => hs (List.mem_cons_of_mem a h))
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons,
      forall_eq_or_imp, List.isChain_cons_cons] at ih ⊢
    rw [← ih, or_iff_left hb]

/-- For a nonempty list `p` of numbers below `n`, `chainOk n E p` holds exactly when consecutive
entries of `p` are joined by an edge of `E`. -/
private theorem chainOk_iff {n : ℕ} {E : List (ℕ × ℕ)} {p : Certificate}
    (hp : ∀ v ∈ p, v < n) (hne : p ≠ []) :
    chainOk n E p = true ↔ p.IsChain fun u v => (u, v) ∈ E ∨ (v, u) ∈ E := by
  have hs : n ∉ p := fun h => Nat.lt_irrefl n (hp n h)
  have hlen : p.length = (p.tail ++ [n]).length := by
    cases p with
    | nil => exact absurd rfl hne
    | cons a t => simp
  simp only [chainOk, hlen, decide_true, Bool.true_and, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, edgeIn_iff]
  exact forall_zip_tail_iff (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E) hs

/-- **The check.** The check passes exactly on a well-formed instance `(n, E, C, K)` and a list
`p` that witnesses its feasibility: `p` has at least `K + 1` entries, distinct and below `n`,
consecutive entries are joined by an edge of `E`, and a pair of `C` whose entries both occur in
`p` has equal entries. -/
private theorem check_iff {i : LongestPathWithForbiddenPairsInstance} {p : Certificate} :
    check i p = true ↔ WellFormed i ∧ i.2.2.2 + 1 ≤ p.length ∧ p.Nodup ∧ (∀ v ∈ p, v < i.1) ∧
      p.IsChain (fun u v => (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1) ∧
        ∀ c ∈ i.2.2.1, c.1 ∈ p → c.2 ∈ p → c.1 = c.2 := by
  obtain ⟨n, E, C, K⟩ := i
  simp only [check, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    edgeOk_iff, pairOk, avoids_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hE⟩, hC⟩, hK⟩, hKp⟩, hpnd⟩, hlt⟩, hch⟩, hav⟩
    have hne : p ≠ [] := by rintro rfl; simp at hKp
    exact ⟨⟨hnd, hE, hC, hK⟩, by omega, hpnd, hlt, (chainOk_iff hlt hne).mp hch, hav⟩
  · rintro ⟨⟨hnd, hE, hC, hK⟩, hKp, hpnd, hlt, hch, hav⟩
    have hne : p ≠ [] := by rintro rfl; simp at hKp
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hE⟩, hC⟩, hK⟩, by omega⟩, hpnd⟩, hlt⟩, (chainOk_iff hlt hne).mpr hch⟩,
      hav⟩

/-! ### Helpers copied from other modules

Every helper of this section is copied or closely adapted from private code of another module, as
its note says. Sibling membership proofs carry the same glue; it is kept private so that the
maintainers can fold the copies into one shared lemma later. One more helper,
`scan_pair_first`, adapted from the private `scan_pair_first` of
`CSLibExt.Computability.Complexity.Karp.PairedPartition`, sits with the scan lemmas below and
carries its own note. -/

-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Copy of the private `natStep` of `KAnonymityMemNP`: with `natFinish`, a scan that copies a binary
-- payload and appends `true` after a final `false`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `KAnonymityMemNP`.
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private `scan_nat_aux` of `KAnonymityMemNP`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Copy of the private `scan_nat` of `KAnonymityMemNP`.
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- Copy of the private `blocks_of_decode` of `FrameLoop`.
private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Adapted from the private `countCheck_frames` and `canon_iff` of `KAnonymityMemNP`: on the
-- canonical encoding of a list, the multiplicity check with a two-bit counter says that the entries
-- are distinct.
private theorem countCheck_encode {α : Type} [BitstringEncoding α] [DecidableEq α] (l : List α) :
    countCheck false (bitEncode l) [true, true] = decide l.Nodup := by
  have hinj : Function.Injective (bitEncode (α := α)) :=
    (BitstringEncoding.toEncoding (α := α)).encode_injective
  change countCheck false ((l.map bitEncode).map delimit).flatten [true, true] = _
  simp only [countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ l.map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP`, over a raw check `c`.
/-- **The verifier** for a raw check `c`: the instance and the certificate decode, and `c` passes
on them. -/
private def verify (c : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := LongestPathWithForbiddenPairsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && c q.1 q.2

-- Adapted from the private `verify_of_decode` of `ConjunctiveBooleanQueryMemNP`.
private theorem verify_of_decode {c : List Bool → List Bool → Bool} {x w : List Bool}
    {i : LongestPathWithForbiddenPairsInstance} {p : Certificate} (hx : bitDecode x = some i)
    (hw : bitDecode w = some p) : verify c (x, w) = c x w := by
  simp [verify, hx, hw]

-- Adapted from the private `verify_of_decode_none_left` of `ConjunctiveBooleanQueryMemNP`.
private theorem verify_of_decode_none_left {c : List Bool → List Bool → Bool} {x : List Bool}
    (hx : bitDecode (α := LongestPathWithForbiddenPairsInstance) x = none) (w : List Bool) :
    verify c (x, w) = false := by
  simp [verify, hx]

-- Adapted from the private `verify_of_decode_none_right` of `ConjunctiveBooleanQueryMemNP`.
private theorem verify_of_decode_none_right {c : List Bool → List Bool → Bool} {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify c (x, w) = false := by
  simp [verify, hw]

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP`, over a raw check `c`.
/-- **The verifier is polynomial-time** when the raw check `c`, read on any two polynomial-time
maps of the input, is polynomial-time. -/
private theorem polyVerify {c : List Bool → List Bool → Bool}
    (hc : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => c (X s) (W s)) :
    IsPolyTime (verify c) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable LongestPathWithForbiddenPairsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hpair)
      (polyDecodable_prod (polyDecodable_list hpair) polyDecodable_nat))
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hc hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

/-- A list with at least two entries in which consecutive entries are joined by an edge of `E`
has all its entries among the endpoints of the edges of `E`. -/
private theorem mem_ends_of_isChain {E : List (ℕ × ℕ)} :
    ∀ {p : List ℕ}, p.IsChain (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E) → 2 ≤ p.length →
      ∀ v ∈ p, v ∈ E.flatMap fun e => [e.1, e.2]
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: t, hc, _ => by
    rw [List.isChain_cons_cons] at hc
    have hab : a ∈ E.flatMap (fun e => [e.1, e.2]) ∧ b ∈ E.flatMap (fun e => [e.1, e.2]) := by
      rcases hc.1 with h | h
      · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
      · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hab.1
    · cases t with
      | nil =>
        rw [List.mem_singleton] at hv
        exact hv ▸ hab.2
      | cons c t => exact mem_ends_of_isChain hc.2 (by simp) v hv

/-- **The certificate is short.** Let the bit string `x` decode to an instance `(n, E, C, K)`. A
list `p` of distinct entries below `n`, with at least two entries, in which consecutive entries
are joined by an edge of `E`, has an encoding of at most `4 (|x| + 1)²` bits. -/
private theorem length_encode_path_le {x : List Bool} {i : LongestPathWithForbiddenPairsInstance}
    (hx : bitDecode x = some i) {p : Certificate} (hnd : p.Nodup) (hlt : ∀ v ∈ p, v < i.1)
    (hc : p.IsChain fun u v => (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1) (h2 : 2 ≤ p.length) :
    (bitEncode p).length ≤ 4 * (x.length + 1) ^ 2 := by
  -- The hypothesis `h2` holds for a list that witnesses the feasibility of a well-formed instance:
  -- it has at least `K + 1 ≥ 2` entries, since `0 < K`.
  obtain ⟨n, E, C, K⟩ := i
  have hE : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨Np, r, rfl, hNp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hlt hc
  -- Every entry is among the endpoints of the edges of `E`, so there are at most `2 |E|` entries.
  have hcount : p.length ≤ 2 * E.length := by
    have hsub : p ⊆ E.flatMap fun e => [e.1, e.2] := fun v hv => mem_ends_of_isChain hc h2 v hv
    simpa [List.length_flatMap, mul_comm] using (hnd.subperm hsub).length_le
  have hsize : ∀ v ∈ p, v.size ≤ Np.length + 1 := by
    intro v hv
    have := size_decodeNat_le Np
    rw [en] at this
    exact (Nat.size_le_size (hlt v hv).le).trans this
  have hl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le p _ hsize
  simp only [List.length_append, length_delimit] at hE ⊢
  have h₁ : p.length * (2 * (Np.length + 1) + 1) ≤
      (2 * (2 * Np.length + 1 + r.length)) * (2 * (2 * Np.length + 1 + r.length) + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ### Normalizing binary numbers inside frames -/

-- What closes the first frame of a raw pair, given the last payload bit read: one more payload bit
-- `true` after a final `false`, then the end marker.
private def frameClose (q : Option Bool) : List Bool :=
  if q = some false then [true, true, false] else [false]

-- A scan that makes both binary numbers of a raw pair `delimit a ++ b` canonical. Its state is
-- the phase, `some false` before a marker bit of the first frame, `some true` before a payload
-- bit of it and `none` after it, together with the last payload bit read.
private def pairStep : Option Bool × Option Bool → Bool → (Option Bool × Option Bool) × List Bool
  | (some false, q), true => ((some true, q), [true])
  | (some false, q), false => ((none, none), frameClose q)
  | (some true, _), b => ((some false, some b), [b])
  | (none, _), b => ((none, some b), [b])

private def pairFinish : Option Bool × Option Bool → List Bool
  | (none, q) => natFinish q
  | _ => []

private theorem scan_pair_after (r : List Bool) (q : Option Bool) :
    scan pairStep pairFinish (none, q) r = scan natStep natFinish q r := by
  induction r generalizing q with
  | nil => rfl
  | cons b r ih => simp [scan, pairStep, natStep, ih]

-- Adapted from the private `scan_pair_first` of
-- `CSLibExt.Computability.Complexity.Karp.PairedPartition`, for the scan `pairStep`.
private theorem scan_pair_first (a r : List Bool) (q : Option Bool) :
    scan pairStep pairFinish (some false, q) (delimit a ++ r) =
      a.flatMap (fun b => [true, b]) ++
        (frameClose (a.getLast?.or q) ++ scan pairStep pairFinish (none, none) r) := by
  induction a generalizing q with
  | nil => simp [delimit, scan, pairStep]
  | cons b a ih =>
    simp only [delimit, List.cons_append, scan, pairStep, ih, List.flatMap_cons, List.nil_append]
    cases a <;> simp [List.getLast?_cons]

-- On a raw pair `delimit a ++ r`, the scan writes the canonical forms of both payloads.
private theorem scan_pair (a r : List Bool) :
    scan pairStep pairFinish (some false, none) (delimit a ++ r) =
      delimit (normalizeNat a) ++ normalizeNat r := by
  rw [scan_pair_first, scan_pair_after, scan_nat, Option.or_none]
  have hd (c : List Bool) : delimit c = c.flatMap (fun b => [true, b]) ++ [false] := by
    simpa [delimit] using Cslib.Complexity.PolynomialEncoding.FrameMap.delimit_append c []
  unfold normalizeNat frameClose
  split_ifs <;> simp [hd]

-- On a raw list that decodes to a list of pairs of numbers, mapping the pair scan over the frames
-- gives the canonical encoding of the list.
private theorem frameMap_pairs {x : List Bool} {E : List (ℕ × ℕ)} (h : bitDecode x = some E) :
    frameMap pairStep pairFinish (some false, none) x = bitEncode E := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, frameMap_frames]
  change _ = ((E.map bitEncode).map delimit).flatten
  clear h hb
  induction hf with
  | nil => rfl
  | @cons b e bs E hbe _ ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨a, r, rfl, ha, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hbe
    have hau : decodeNat a = u := Option.some.inj ha
    have hrv : decodeNat r = v := Option.some.inj hr
    simp only [List.map_cons, List.flatten_cons, ih, scan_pair, normalizeNat_eq_encode_decode,
      hau, hrv]
    rfl

-- On a raw list that decodes to a list of numbers, mapping the number scan over the frames gives
-- the canonical encoding of the list.
private theorem frameMap_nats {x : List Bool} {p : List ℕ} (h : bitDecode x = some p) :
    frameMap natStep natFinish none x = bitEncode p := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, frameMap_frames,
    Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]
  simp only [scan_nat]

/-! ### The check on raw bit strings -/

/-- Read on `delimit e ++ f` for raw edges `e` and `f`: the value of the first entry of `f` is the
value of the second entry of `e`, and the value of the second entry of `f` is the value of the
first entry of `e`. The entries of a raw pair `delimit a ++ b` are `a` and `b`, and the value of a
raw number is the natural number it decodes to. -/
private def revEqRaw (e f : List Bool) : Bool :=
  decide (decodeNat (firstFrame f) = decodeNat (afterFrame e)) &&
    decide (decodeNat (afterFrame f) = decodeNat (firstFrame e))

/-- The test `edgeOk` on raw payloads, read on `delimit (delimit N ++ E) ++ e`: the values of both
entries of the raw edge `e` are below the value of `N` and differ, and no frame of `E` reverses `e`
in the sense of `revEqRaw`. -/
private def edgeOkRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)) &&
    !anyF revEqRaw e (afterFrame c)

/-- The test `pairOk` on raw payloads, read on `delimit N ++ c`: the values of both entries of the
raw pair `c` are below the value of `N`. -/
private def pairOkRaw (N c : List Bool) : Bool :=
  decide (decodeNat (firstFrame c) < decodeNat N) && decide (decodeNat (afterFrame c) < decodeNat N)

/-- Read on `delimit N ++ v`: the value of the raw number `v` is below the value of `N`. -/
private def vertexOkRaw (N v : List Bool) : Bool :=
  decide (decodeNat v < decodeNat N)

/-- Read on `delimit (delimit u ++ v) ++ e`: the values of the entries of the raw edge `e` are the
values of `u` and `v`, in either order. -/
private def edgeJoinsRaw (uv e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame uv))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame uv)))

/-- Read on `delimit (delimit N ++ E) ++ delimit u ++ v`: some frame of `E` joins the values of
`u` and `v` in the sense of `edgeJoinsRaw`, or the value of `v` is the value of `N`. -/
private def stepRaw (c u v : List Bool) : Bool :=
  anyF edgeJoinsRaw (delimit u ++ v) (afterFrame c) ||
    decide (decodeNat v = decodeNat (firstFrame c))

/-- Read on `delimit a ++ v`: the raw numbers `a` and `v` have the same value. -/
private def natEqRaw (a v : List Bool) : Bool :=
  decide (decodeNat a = decodeNat v)

/-- The test `avoids` on raw payloads, read on `delimit W ++ c`: the entries of the raw pair `c`
have equal values, or the value of one of them is the value of no frame of `W`. -/
private def avoidsRaw (W c : List Bool) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat (afterFrame c)) ||
    !(anyF natEqRaw (firstFrame c) W && anyF natEqRaw (afterFrame c) W)

/-- The check on a raw instance `x` and a raw certificate `w`, read on the fields of `x`: the
vertex count `N`, the edges `E`, the pairs `C` and the bound `K`. It tests that no edge of `E`
repeats once its numbers are made canonical, each edge with `edgeOkRaw`, each pair of `C` with
`pairOkRaw`, that `K` has a positive value, that `w` has more frames than the value of `K`, that
no entry of `w` repeats once made canonical, each entry of `w` with `vertexOkRaw`, the entries of
`w` in lockstep with those of `afterFrame w ++ delimit N` with `stepRaw`, and each pair of `C`
with `avoidsRaw`. -/
private def checkRaw (x w : List Bool) : Bool :=
  countCheck false (frameMap pairStep pairFinish (some false, none)
      (firstFrame (afterFrame x))) [true, true] &&
    allF edgeOkRaw (delimit (firstFrame x) ++ firstFrame (afterFrame x))
      (firstFrame (afterFrame x)) &&
    allF pairOkRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame (afterFrame x)))) &&
    frameLt (afterFrame (afterFrame (afterFrame x))) w &&
    countCheck false (frameMap natStep natFinish none w) [true, true] &&
    allF vertexOkRaw (firstFrame x) w &&
    all2 stepRaw (delimit (firstFrame x) ++ firstFrame (afterFrame x)) w
      (afterFrame w ++ delimit (firstFrame x)) &&
    allF avoidsRaw w (firstFrame (afterFrame (afterFrame x)))

/-! ### The raw check reads the decoded instance -/

private theorem edgeOkRaw_eq (N Ew e : List Bool) {E : List (ℕ × ℕ)} {d : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (he : bitDecode e = some d) :
    edgeOkRaw (delimit N ++ Ew) e = edgeOk (decodeNat N) E d := by
  obtain ⟨d₁, d₂⟩ := d
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [edgeOkRaw, edgeOk, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj he₁, Option.some.inj he₂]
  rw [anyF_decode hE]
  intro f g hf
  obtain ⟨g₁, g₂⟩ := g
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
  simp only [revEqRaw, Option.some.inj hf₁, Option.some.inj hf₂,
    Option.some.inj he₁, Option.some.inj he₂]

private theorem pairOkRaw_eq (N c : List Bool) {d : ℕ × ℕ} (hc : bitDecode c = some d) :
    pairOkRaw N c = pairOk (decodeNat N) d := by
  obtain ⟨d₁, d₂⟩ := d
  obtain ⟨hc₁, hc₂⟩ := decode_pair_fields hc
  simp only [pairOkRaw, pairOk, Option.some.inj hc₁, Option.some.inj hc₂]

private theorem stepRaw_eq (N Ew u v : List Bool) {E : List (ℕ × ℕ)} {a b : ℕ}
    (hE : bitDecode Ew = some E) (hu : bitDecode (α := ℕ) u = some a)
    (hv : bitDecode (α := ℕ) v = some b) :
    stepRaw (delimit N ++ Ew) u v = (edgeIn E a b || decide (b = decodeNat N)) := by
  simp only [stepRaw, firstFrame_delimit, afterFrame_delimit, edgeIn, Option.some.inj hv]
  rw [anyF_decode hE]
  intro f g hf
  obtain ⟨g₁, g₂⟩ := g
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
  simp only [edgeJoinsRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hf₁,
    Option.some.inj hf₂, Option.some.inj hu, Option.some.inj hv]

private theorem avoidsRaw_eq (W c : List Bool) {p : Certificate} {d : ℕ × ℕ}
    (hW : bitDecode W = some p) (hc : bitDecode c = some d) : avoidsRaw W c = avoids p d := by
  obtain ⟨d₁, d₂⟩ := d
  obtain ⟨hc₁, hc₂⟩ := decode_pair_fields hc
  have hcont (a : ℕ) : p.contains a = p.any fun v => decide (a = v) := by
    rw [List.contains_eq_any_beq]
    rfl
  simp only [avoidsRaw, avoids, Option.some.inj hc₁, Option.some.inj hc₂, hcont]
  rw [anyF_decode hW (Q := fun v => decide (d₁ = v)) (fun v a hv => by
      simp only [natEqRaw, Option.some.inj hc₁, Option.some.inj hv]),
    anyF_decode hW (Q := fun v => decide (d₂ = v)) (fun v a hv => by
      simp only [natEqRaw, Option.some.inj hc₂, Option.some.inj hv])]

-- Dropping the first frame of a raw list of numbers and appending the frame of `N` gives a raw
-- list that decodes to the tail of the list followed by the value of `N`.
private theorem decode_tail_append {w : List Bool} {p : List ℕ} (hw : bitDecode w = some p)
    (N : List Bool) :
    bitDecode (α := List ℕ) (afterFrame w ++ delimit N) = some (p.tail ++ [decodeNat N]) := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hw ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
  have ew := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  cases bs with
  | nil =>
    have he : afterFrame w ++ delimit N = ([N].map delimit).flatten := by
      rw [ew]
      simp
    rw [he, undelimitBlocks_flatten_delimit]
    rfl
  | cons b bs =>
    have he : afterFrame w ++ delimit N = ((bs ++ [N]).map delimit).flatten := by
      rw [ew]
      simp
    rw [he, undelimitBlocks_flatten_delimit]
    simp

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : LongestPathWithForbiddenPairsInstance}
    {p : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some p) :
    checkRaw x w = check i p := by
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₂
  have en := Option.some.inj hN
  have ek := Option.some.inj hK
  have h0 : decodeNat [] = 0 := rfl
  simp only [checkRaw, check]
  rw [frameMap_pairs hE, countCheck_encode,
    allF_decode hE (fun e d he => by rw [edgeOkRaw_eq _ _ e hE he, en]),
    allF_decode hC (fun c d hc => by rw [pairOkRaw_eq _ c hc, en]),
    h0, frameLt_decode hw, ek, frameMap_nats hw, countCheck_encode,
    allF_decode hw (Q := fun v => decide (v < n))
      (fun v a hv => by simp only [vertexOkRaw, Option.some.inj hv, en]),
    all2_decode hw (decode_tail_append hw _) (fun u v a b hu hv => stepRaw_eq _ _ u v hE hu hv),
    allF_decode hC (fun c d hc => avoidsRaw_eq w c hw hc), en]
  rfl

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hRev : IsPolyTime fun s => revEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF))
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (hA.comp hF) (hF.comp hF)) (polyNatLt (hA.comp hA) (hF.comp hF)))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
      (polyNotB (polyAnyF hRev hA (hF.comp hA)))
  have hPair : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hF) hF) (polyNatLt (hA.comp hA) hF)
  have hVertex : IsPolyTime fun s => vertexOkRaw (firstFrame s) (afterFrame s) :=
    polyNatLt hA hF
  have hJoins : IsPolyTime fun s => edgeJoinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hStep : IsPolyTime fun s => stepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyAnyF hJoins (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hA))
      (polyNatEq (hA.comp hA) (hF.comp hF))
  have hNatEq : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) := polyNatEq hF hA
  have hAvoids : IsPolyTime fun s => avoidsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hA.comp hF) (hA.comp hA))
      (polyNotB (combine Bool.and (polyAnyF hNatEq (hA.comp hF) hF)
        (polyAnyF hNatEq (hA.comp hA) hF)))
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hC := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have hEdgeCount := (polyPair (hE.comp (polyFrameMap pairStep pairFinish (some false, none)))
    (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have hEdges := polyAllF hEdge (polyPack hN hE) hE
  have hPairs := polyAllF hPair hN hC
  have hPos := polyNatLt (polyConst []) hK
  have hLong := polyFrameLt hK hW
  have hPathCount := (polyPair (hW.comp (polyFrameMap natStep natFinish none))
    (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have hVertices := polyAllF hVertex hN hW
  have hChain := polyAll2 hStep (polyPack hN hE) hW (polyAppend (hW.comp hA) (hN.comp polyDelimit))
  have hAvoid := polyAllF hAvoids hW hC
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and hEdgeCount hEdges) hPairs) hPos) hLong)
    hPathCount) hVertices) hChain) hAvoid

/-! ### Membership in NP -/

/-- **LONGEST PATH WITH FORBIDDEN PAIRS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem longestPathWithForbiddenPairs_mem_NP :
    longestPathWithForbiddenPairsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 4 * (Polynomial.X + 1) ^ 2, verify checkRaw, polyVerify polyCheckRaw,
    fun x => ?_⟩
  cases hx : bitDecode (α := LongestPathWithForbiddenPairsInstance) x with
  | none =>
    simp [longestPathWithForbiddenPairsDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [longestPathWithForbiddenPairsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, p, hlen, hnd, hlt, hc, hf⟩
      refine ⟨bitEncode p, ?_, ?_⟩
      · have h2 : 2 ≤ p.length := by
          have := hw.2.2.2
          omega
        simpa using length_encode_path_le hx hnd hlt hc h2
      · rw [verify_of_decode hx (bitDecode_bitEncode _), checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_iff.mpr ⟨hw, hlen, hnd, hlt, hc, hf⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some p =>
        rw [verify_of_decode hx hw, checkRaw_eq hx hw] at hv
        obtain ⟨hwf, hlen, hnd, hlt, hc, hf⟩ := check_iff.mp hv
        exact ⟨hwf, p, hlen, hnd, hlt, hc, hf⟩

end MetaMathlibExt.Complexity.NPComplete.LongestPathWithForbiddenPairs
