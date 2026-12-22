/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BridgeConnectivityAugmentationDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# BRIDGE-CONNECTIVITY AUGMENTATION belongs to NP

For each pair of vertices, the certificate supplies ranks witnessing connectivity after
that edge is deleted. Every nonroot must have a neighbour of smaller rank. Distances from
vertex zero suffice. The other fields supply the added edges, their suffix costs, indices
for the bounded quantifiers and a GRAPH COLORING certificate to check the original edge list.
All loops scan supplied lists rather than counting up to a binary number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BridgeConnectivityAugmentation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open BiconnectivityAugmentation (weight BiconnectivityAugmentationInstance)
open Cslib.Complexity.Karp (edgeGraph)
open GraphColoring.Verification (ok)

private abbrev Inst := BiconnectivityAugmentationInstance
private abbrev Ranks := List (List (List ℕ))

-- Added edges, index list, suffix costs, colouring of the original edges, deletion ranks.
private abbrev Cert := List (ℕ × ℕ) × List ℕ × List ℕ × List (ℕ × ℕ) × Ranks

/-! ### Local certificate conditions -/

private def Adjacent (E A : List (ℕ × ℕ)) (a b u v : ℕ) : Prop :=
  u ≠ v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
    ((∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)) ∨
      ∃ e ∈ A, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))

private def Descent (n : ℕ) (E A : List (ℕ × ℕ)) (I : List ℕ) (D : Ranks) : Prop :=
  ∀ a ∈ I, a < n → ∀ b ∈ I, b < n → ∀ u ∈ I, u < n → u ≠ 0 →
    ∃ v ∈ I, v < n ∧ Adjacent E A a b u v ∧
      weight (D.getD a []) b v < weight (D.getD a []) b u

-- Successor checks force the index list to cover both the vertices (below) and the
-- positions of A. Nonnegative final balance suffices, so no last-entry check is needed.
private def Costs (W : List (List ℕ)) (B : ℕ) (A : List (ℕ × ℕ)) (I S : List ℕ) : Prop :=
  ¬ B < S.getD 0 0 ∧ ∀ j ∈ I, j < A.length → ∃ k ∈ I, j + 1 = k ∧
    weight W (A.getD j (0, 0)).1 (A.getD j (0, 0)).2 + S.getD k 0 = S.getD j 0

private def Certifies (i : Inst) (c : Cert) : Prop :=
  0 < i.1 ∧ ok i.1 i.1 i.2.1 c.2.2.2.1 = true ∧
  (∃ j ∈ c.2.1, j = 0) ∧ (∀ j ∈ c.2.1, j < i.1 → ∃ k ∈ c.2.1, j + 1 = k) ∧
  i.2.2.1.length = i.1 ∧ (∀ row ∈ i.2.2.1, row.length = i.1) ∧
  (∀ u ∈ c.2.1, u < i.1 → ∀ v ∈ c.2.1, v < i.1 →
    weight i.2.2.1 u v = weight i.2.2.1 v u ∧ (u ≠ v → 0 < weight i.2.2.1 u v)) ∧
  0 < i.2.2.2 ∧ (∀ e ∈ c.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
  Costs i.2.2.1 i.2.2.2 c.1 c.2.1 c.2.2.1 ∧ Descent i.1 i.2.1 c.1 c.2.1 c.2.2.2.2

/-! ### The certificate conditions on raw bitstrings

The verifier reads the instance `(n, E, W, B)` and the certificate `(A, I, S, C, D)` off the
encoding of the pair. Each bounded quantifier is a loop `allF` or `anyF` over a raw list field.
Its first argument holds the outer variables that the loop body reads, the encoded pair framed in
front of the vertices fixed so far. The raw conditions only have to agree with `Certifies` on
bitstrings that decode.
-/

-- The raw fields `n`, `E`, `W`, `B` of the instance and `A`, `I`, `S`, `C`, `D` of the
-- certificate. Each of `I`, `S` and `C` is the field after the previous one.
private def rawN (z : Bits) : Bits := firstFrame (firstFrame z)
private def rawE (z : Bits) : Bits := firstFrame (afterFrame (firstFrame z))
private def rawW (z : Bits) : Bits := firstFrame (afterFrame (afterFrame (firstFrame z)))
private def rawB (z : Bits) : Bits := afterFrame (afterFrame (afterFrame (firstFrame z)))
private def rawA (z : Bits) : Bits := firstFrame (afterFrame z)
private def rawI (z : Bits) : Bits := rawA (afterFrame z)
private def rawS (z : Bits) : Bits := rawI (afterFrame z)
private def rawC (z : Bits) : Bits := rawS (afterFrame z)
private def rawD (z : Bits) : Bits :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame z))))

-- The vertex `x` is below the field `n` of `z`.
private def ltN (z x : Bits) : Bool := decide (decodeNat x < decodeNat (rawN z))

-- The entry of a raw matrix in row `u` and column `v`, as `weight` reads it.
private def rawWeight (W u v : Bits) : Bits := frameAt v (frameAt u W)

-- The frame `x` holds the number `c`; with `c = 0` this reads `∃ j ∈ I, j = 0`.
private def eqRaw (c x : Bits) : Bool := decide (decodeNat x = decodeNat c)

-- `j + 1 = k` on the payloads `j` and `k`.
private def succRaw (j k : Bits) : Bool := decide (decodeNat j + decodeNat [true] = decodeNat k)

-- For the frame `j` of `I`: `j < n → ∃ k ∈ I, j + 1 = k`.
private def succLoop (z j : Bits) : Bool := !ltN z j || anyF succRaw j (rawI z)

-- For `delimit z ++ u` and the frame `v` of `I`: if `v < n`, the weights of `(u, v)` and
-- `(v, u)` agree, and the first is positive unless `u = v`.
private def symEntry (e v : Bits) : Bool :=
  !ltN (firstFrame e) v ||
    (decide (decodeNat (rawWeight (rawW (firstFrame e)) (afterFrame e) v) =
        decodeNat (rawWeight (rawW (firstFrame e)) v (afterFrame e))) &&
      (decide (decodeNat (afterFrame e) = decodeNat v) ||
        decide (decodeNat [] < decodeNat (rawWeight (rawW (firstFrame e)) (afterFrame e) v))))

-- For the frame `u` of `I`: `u < n → ∀ v ∈ I, …`.
private def symLoop (z u : Bits) : Bool := !ltN z u || allF symEntry (delimit z ++ u) (rawI z)

-- The frame `e` of `A` is a pair of distinct vertices below `n`.
private def edgeRaw (z e : Bits) : Bool :=
  ltN z (firstFrame e) && (ltN z (afterFrame e) && !eqRaw (firstFrame e) (afterFrame e))

-- For `delimit z ++ j` and the frame `k` of `I`: `j + 1 = k`, and the weight of the `j`-th
-- added edge plus the `k`-th suffix cost is the `j`-th suffix cost.
private def costEntry (e k : Bits) : Bool :=
  succRaw (afterFrame e) k &&
    decide (decodeNat (rawWeight (rawW (firstFrame e))
        (firstFrame (frameAt (afterFrame e) (rawA (firstFrame e))))
        (afterFrame (frameAt (afterFrame e) (rawA (firstFrame e))))) +
      decodeNat (frameAt k (rawS (firstFrame e))) =
      decodeNat (frameAt (afterFrame e) (rawS (firstFrame e))))

-- For the frame `j` of `I`: `j < A.length → ∃ k ∈ I, …`.
private def costLoop (z j : Bits) : Bool :=
  !frameLt j (rawA z) || anyF costEntry (delimit z ++ j) (rawI z)

-- `Adjacent E A a b u v` for the fields `E` and `A` of `z`: edge lists are searched with
-- `MaximumLeafSpanningTree.inListRaw`, which compares decoded pairs.
private def adjacentRaw (z a b u v : Bits) : Bool :=
  !decide (decodeNat u = decodeNat v) &&
    (!((decide (decodeNat u = decodeNat a) && decide (decodeNat v = decodeNat b)) ||
        (decide (decodeNat u = decodeNat b) && decide (decodeNat v = decodeNat a))) &&
      ((MaximumLeafSpanningTree.inListRaw (rawE z) (delimit u ++ v) ||
          MaximumLeafSpanningTree.inListRaw (rawE z) (delimit v ++ u)) ||
        (MaximumLeafSpanningTree.inListRaw (rawA z) (delimit u ++ v) ||
          MaximumLeafSpanningTree.inListRaw (rawA z) (delimit v ++ u))))

-- The ranks after deleting `{a, b}`, for `c = delimit (delimit z ++ a) ++ b`.
private def rankRow (c : Bits) : Bits :=
  frameAt (afterFrame c) (frameAt (afterFrame (firstFrame c)) (rawD (firstFrame (firstFrame c))))

-- The four loops of `Descent`, innermost first. The first argument of `descent4` is
-- `delimit c ++ u` with `c = delimit (delimit z ++ a) ++ b`, that of `descent3` is `c`, and so
-- on. The frame `v` passes `descent4` when `v < n`, `v` is adjacent to `u` once `{a, b}` is
-- deleted, and the rank of `v` is below that of `u`.
private def descent4 (e v : Bits) : Bool :=
  ltN (firstFrame (firstFrame (firstFrame e))) v &&
    (adjacentRaw (firstFrame (firstFrame (firstFrame e))) (afterFrame (firstFrame (firstFrame e)))
        (afterFrame (firstFrame e)) (afterFrame e) v &&
      decide (decodeNat (frameAt v (rankRow (firstFrame e))) <
        decodeNat (frameAt (afterFrame e) (rankRow (firstFrame e)))))

private def descent3 (c u : Bits) : Bool :=
  !ltN (firstFrame (firstFrame c)) u || (decide (decodeNat u = decodeNat []) ||
    anyF descent4 (delimit c ++ u) (rawI (firstFrame (firstFrame c))))

private def descent2 (e b : Bits) : Bool :=
  !ltN (firstFrame e) b || allF descent3 (delimit e ++ b) (rawI (firstFrame e))

private def descent1 (z a : Bits) : Bool := !ltN z a || allF descent2 (delimit z ++ a) (rawI z)

-- `Certifies` on the encoding of the pair, one conjunct after another.
private def checkRaw (z : Bits) : Bool :=
  decide (decodeNat [] < decodeNat (rawN z)) &&
  (GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst (rawN z) (rawE z))
      (rawC z) &&
  (anyF eqRaw [] (rawI z) &&
  (allF succLoop z (rawI z) &&
  (frameCountEq (rawN z) (rawW z) &&
  (allF frameCountEq (rawN z) (rawW z) &&
  (allF symLoop z (rawI z) &&
  (decide (decodeNat [] < decodeNat (rawB z)) &&
  (allF edgeRaw z (rawA z) &&
  ((!decide (decodeNat (rawB z) < decodeNat (frameAt [] (rawS z))) &&
      allF costLoop z (rawI z)) &&
  allF descent1 z (rawI z))))))))))

private theorem polyCheckRaw : IsPolyTime checkRaw := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hN : IsPolyTime rawN := f.comp f
  have hE : IsPolyTime rawE := (f.comp a).comp f
  have hW : IsPolyTime rawW := ((f.comp a).comp a).comp f
  have hB : IsPolyTime rawB := ((f.comp a).comp a).comp a
  have hA : IsPolyTime rawA := a.comp f
  have hI : IsPolyTime rawI := a.comp hA
  have hS : IsPolyTime rawS := a.comp hI
  have hC : IsPolyTime rawC := a.comp hS
  have hD : IsPolyTime rawD := (((a.comp a).comp a).comp a).comp a
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have pack : IsPolyTime fun s => delimit (firstFrame s) ++ afterFrame s := polyPack f a
  have zero : IsPolyTime fun _ : Bits => ([] : Bits) := polyConst []
  have one : IsPolyTime fun _ : Bits => [true] := polyConst [true]
  have ltP {z x : Bits → Bits} (hz : IsPolyTime z) (hx : IsPolyTime x) :
      IsPolyTime fun s => ltN (z s) (x s) :=
    polyNatLt hx (hz.comp hN)
  have weightP {M u v : Bits → Bits} (hM : IsPolyTime M) (hu : IsPolyTime u)
      (hv : IsPolyTime v) : IsPolyTime fun s => rawWeight (M s) (u s) (v s) :=
    polyFrameAt hv (polyFrameAt hu hM)
  -- `succLoop`, `symLoop` and `edgeRaw`
  have hsucc : IsPolyTime fun s => succLoop (firstFrame s) (afterFrame s) :=
    combine or (polyNotB (ltP f a))
      (polyAnyF (P := succRaw) (MaximumWeightConnectedSubgraph.polyNatAdd f one a) a (f.comp hI))
  have hsym : IsPolyTime fun s => symLoop (firstFrame s) (afterFrame s) := by
    have hz := f.comp f
    have hu := f.comp a
    have w₁ := weightP (hz.comp hW) hu a
    have w₂ := weightP (hz.comp hW) a hu
    have hentry : IsPolyTime fun s => symEntry (firstFrame s) (afterFrame s) :=
      combine or (polyNotB (ltP hz a)) (combine and (polyNatEq w₁ w₂)
        (combine or (polyNatEq hu a) (polyNatLt zero w₁)))
    exact combine or (polyNotB (ltP f a)) (polyAllF hentry pack (f.comp hI))
  have hedge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine and (ltP f (a.comp f)) (combine and (ltP f (a.comp a))
      (polyNotB (polyNatEq (a.comp a) (a.comp f))))
  -- `costLoop`
  have hcost : IsPolyTime fun s => costLoop (firstFrame s) (afterFrame s) := by
    have hz := f.comp f
    have hj := f.comp a
    have he := polyFrameAt hj (hz.comp hA)
    have hentry : IsPolyTime fun s => costEntry (firstFrame s) (afterFrame s) :=
      combine and (MaximumWeightConnectedSubgraph.polyNatAdd hj one a)
        (MaximumWeightConnectedSubgraph.polyNatAdd (weightP (hz.comp hW) (he.comp f) (he.comp a))
          (polyFrameAt a (hz.comp hS)) (polyFrameAt hj (hz.comp hS)))
    exact combine or (polyNotB (polyFrameLt a (f.comp hA))) (polyAnyF hentry pack (f.comp hI))
  -- `descent1`
  have hpair : IsPolyTime fun s =>
      MaximumLeafSpanningTree.pairEqRaw (firstFrame s) (afterFrame s) :=
    combine and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  have inP {L p : Bits → Bits} (hL : IsPolyTime L) (hp : IsPolyTime p) :
      IsPolyTime fun s => MaximumLeafSpanningTree.inListRaw (L s) (p s) :=
    polyAnyF hpair hp hL
  have adjP {z u₁ u₂ u v : Bits → Bits} (hz : IsPolyTime z) (h₁ : IsPolyTime u₁)
      (h₂ : IsPolyTime u₂) (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => adjacentRaw (z s) (u₁ s) (u₂ s) (u s) (v s) :=
    combine and (polyNotB (polyNatEq hu hv)) (combine and (polyNotB (combine or
      (combine and (polyNatEq hu h₁) (polyNatEq hv h₂))
      (combine and (polyNatEq hu h₂) (polyNatEq hv h₁))))
      (combine or
        (combine or (inP (hz.comp hE) (polyPack hu hv)) (inP (hz.comp hE) (polyPack hv hu)))
        (combine or (inP (hz.comp hA) (polyPack hu hv)) (inP (hz.comp hA) (polyPack hv hu)))))
  have rowP {c : Bits → Bits} (hc : IsPolyTime c) : IsPolyTime fun s => rankRow (c s) :=
    polyFrameAt (hc.comp a) (polyFrameAt ((hc.comp f).comp a) (((hc.comp f).comp f).comp hD))
  have h4 : IsPolyTime fun s => descent4 (firstFrame s) (afterFrame s) := by
    have hz := ((f.comp f).comp f).comp f
    exact combine and (ltP hz a) (combine and
      (adjP hz (((f.comp f).comp f).comp a) ((f.comp f).comp a) (f.comp a) a)
      (polyNatLt (polyFrameAt a (rowP (f.comp f))) (polyFrameAt (f.comp a) (rowP (f.comp f)))))
  have h3 : IsPolyTime fun s => descent3 (firstFrame s) (afterFrame s) :=
    combine or (polyNotB (ltP ((f.comp f).comp f) a))
      (combine or (polyNatEq a zero) (polyAnyF h4 pack (((f.comp f).comp f).comp hI)))
  have h2 : IsPolyTime fun s => descent2 (firstFrame s) (afterFrame s) :=
    combine or (polyNotB (ltP (f.comp f) a)) (polyAllF h3 pack ((f.comp f).comp hI))
  have h1 : IsPolyTime fun s => descent1 (firstFrame s) (afterFrame s) :=
    combine or (polyNotB (ltP f a)) (polyAllF h2 pack (f.comp hI))
  -- the conjunction
  have hgc : IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst (rawN s) (rawE s))
        (rawC s) := by
    have hg : IsPolyTime fun s => MaximumLeafSpanningTree.gcInst (rawN s) (rawE s) := by
      simpa only [MaximumLeafSpanningTree.gcInst, List.append_assoc] using
        polyPack hN (polyPack hE hN)
    exact (polyPair hg hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  exact combine and (polyNatLt zero hN) (combine and hgc
    (combine and (polyAnyF (P := eqRaw) (polyNatEq a f) zero hI)
    (combine and (polyAllF hsucc hid hI)
    (combine and (polyFrameCountEq hN hW)
    (combine and (polyAllF (P := frameCountEq) (polyFrameCountEq f a) hN hW)
    (combine and (polyAllF hsym hid hI)
    (combine and (polyNatLt zero hB)
    (combine and (polyAllF hedge hid hA)
    (combine and (combine and (polyNotB (polyNatLt hB (polyFrameAt zero hS)))
      (polyAllF hcost hid hI))
    (polyAllF h1 hid hI))))))))))

-- The raw fields of a decodable pair decode to the fields of the pair.
private theorem decode_raw {z : Bits} {i : Inst} {c : Cert} (h : bitDecode z = some (i, c)) :
    bitDecode (α := ℕ) (rawN z) = some i.1 ∧ bitDecode (rawE z) = some i.2.1 ∧
      bitDecode (rawW z) = some i.2.2.1 ∧ bitDecode (α := ℕ) (rawB z) = some i.2.2.2 ∧
      bitDecode (rawA z) = some c.1 ∧ bitDecode (rawI z) = some c.2.1 ∧
      bitDecode (rawS z) = some c.2.2.1 ∧ bitDecode (rawC z) = some c.2.2.2.1 ∧
      bitDecode (rawD z) = some c.2.2.2.2 := by
  obtain ⟨n, E, W, B⟩ := i
  obtain ⟨A, I, S, C, D⟩ := c
  obtain ⟨hi, hc⟩ := decode_pair_fields h
  obtain ⟨hn, hi⟩ := decode_pair_fields hi
  obtain ⟨hE, hi⟩ := decode_pair_fields hi
  obtain ⟨hW, hB⟩ := decode_pair_fields hi
  obtain ⟨hA, hc⟩ := decode_pair_fields hc
  obtain ⟨hI, hc⟩ := decode_pair_fields hc
  obtain ⟨hS, hc⟩ := decode_pair_fields hc
  obtain ⟨hC, hD⟩ := decode_pair_fields hc
  exact ⟨hn, hE, hW, hB, hA, hI, hS, hC, hD⟩

-- A raw lookup `frameAt j x` reads `as.getD j d` when `x` decodes to the list `as` and the empty
-- bitstring decodes to `d`: the frames of `x` decode entry by entry, and a missing frame reads
-- as the empty bitstring.
private theorem decode_frameAt {α : Type} [BitstringEncoding α] {x : Bits} {as : List α} {d : α}
    (hx : bitDecode x = some as) (hd : bitDecode (α := α) [] = some d) (j : Bits) :
    bitDecode (α := α) (frameAt j x) = some (as.getD (decodeNat j) d) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [frameAt, hb]
  generalize decodeNat j = k
  clear hx hb hm
  induction hf generalizing k with
  | nil => simpa using hd
  | cons hba _ ih =>
    cases k with
    | zero => simpa using hba
    | succ k => simpa using ih k

private theorem checkRaw_iff {z : Bits} {i : Inst} {c : Cert} (h : bitDecode z = some (i, c)) :
    checkRaw z = true ↔ Certifies i c := by
  classical
  obtain ⟨n, E, W, B⟩ := i
  obtain ⟨A, I, S, C, D⟩ := c
  obtain ⟨hN, hE, hW, hB, hA, hI, hS, hC, hD⟩ := decode_raw h
  have hn : decodeNat (rawN z) = n := Option.some.inj hN
  have hb : decodeNat (rawB z) = B := Option.some.inj hB
  have z0 : decodeNat [] = 0 := rfl
  have z1 : decodeNat [true] = 1 := by decide
  have lt (x : Bits) : ltN z x = decide (decodeNat x < n) := by simp only [ltN, hn]
  have wt (u v : Bits) : decodeNat (rawWeight (rawW z) u v) =
      weight W (decodeNat u) (decodeNat v) :=
    Option.some.inj (decode_frameAt (decode_frameAt hW rfl u) rfl v)
  have sk (k : Bits) : decodeNat (frameAt k (rawS z)) = S.getD (decodeNat k) 0 :=
    Option.some.inj (decode_frameAt hS rfl k)
  -- `∃ j ∈ I, j = 0` and `∀ j ∈ I, j < n → ∃ k ∈ I, j + 1 = k`
  have c3 : anyF eqRaw [] (rawI z) = I.any fun j => decide (j = 0) := by
    apply anyF_decode hI
    intro x j hx
    obtain rfl := Option.some.inj hx
    simp only [eqRaw, z0]
  have c4 : allF succLoop z (rawI z) =
      I.all fun j => !decide (j < n) || I.any fun k => decide (j + 1 = k) := by
    apply allF_decode hI
    intro x j hx
    obtain rfl := Option.some.inj hx
    simp only [succLoop, lt]
    congr 1
    apply anyF_decode hI
    intro y k hy
    obtain rfl := Option.some.inj hy
    simp only [succRaw, z1]
  -- the rows of `W` and its symmetry and positivity
  have c6 : allF frameCountEq (rawN z) (rawW z) = W.all fun row => decide (row.length = n) := by
    apply allF_decode hW
    intro x row hx
    rw [frameCountEq_decode hx, hn]
  have c7 : allF symLoop z (rawI z) = I.all fun u => !decide (u < n) || I.all fun v =>
      !decide (v < n) || (decide (weight W u v = weight W v u) &&
        (decide (u = v) || decide (0 < weight W u v))) := by
    apply allF_decode hI
    intro x u hx
    obtain rfl := Option.some.inj hx
    simp only [symLoop, lt]
    congr 1
    apply allF_decode hI
    intro y v hy
    obtain rfl := Option.some.inj hy
    simp only [symEntry, firstFrame_delimit, afterFrame_delimit, lt, wt, z0]
  -- the added edges
  have c9 : allF edgeRaw z (rawA z) = A.all fun e =>
      decide (e.1 < n) && (decide (e.2 < n) && !decide (e.1 = e.2)) := by
    apply allF_decode hA
    intro x e hx
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
    simp only [edgeRaw, lt, eqRaw, Option.some.inj h₁, Option.some.inj h₂, eq_comm]
  -- the suffix costs
  have c10 : allF costLoop z (rawI z) = I.all fun j => !decide (j < A.length) || I.any fun k =>
      decide (j + 1 = k) && decide (weight W (A.getD j (0, 0)).1 (A.getD j (0, 0)).2 +
        S.getD k 0 = S.getD j 0) := by
    apply allF_decode hI
    intro x j hx
    obtain rfl := Option.some.inj hx
    rw [costLoop, frameLt_decode hA]
    by_cases hj : decodeNat x < A.length
    · obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := A[decodeNat x].1) (b := A[decodeNat x].2)
        (frameAt_decode hA hj)
      simp only [hj, decide_true, Bool.not_true, Bool.false_or, List.getD_eq_getElem _ _ hj]
      apply anyF_decode hI
      intro y k hy
      obtain rfl := Option.some.inj hy
      simp only [costEntry, succRaw, firstFrame_delimit, afterFrame_delimit, wt, sk, z1,
        Option.some.inj h₁, Option.some.inj h₂]
    · simp [hj]
  -- `Descent`
  have mem (L : Bits) (es : List (ℕ × ℕ)) (hL : bitDecode L = some es) (u v : Bits) :
      MaximumLeafSpanningTree.inListRaw L (delimit u ++ v) =
        es.any fun e => decide (e.1 = decodeNat u ∧ e.2 = decodeNat v) := by
    apply anyF_decode hL
    intro x e hx
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
    simp only [MaximumLeafSpanningTree.pairEqRaw, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj h₁, Option.some.inj h₂, Bool.decide_and, eq_comm]
  have adj (u₁ u₂ u v : Bits) : adjacentRaw z u₁ u₂ u v =
      decide (Adjacent E A (decodeNat u₁) (decodeNat u₂) (decodeNat u) (decodeNat v)) := by
    rw [adjacentRaw, mem _ _ hE, mem _ _ hE, mem _ _ hA, mem _ _ hA, Bool.eq_iff_iff]
    simp only [Adjacent, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, ne_eq,
      decide_eq_true_eq, ← Bool.not_eq_true, List.any_eq_true, ← exists_or, ← and_or_left]
  have rank (u₁ u₂ v : Bits) :
      decodeNat (frameAt v (rankRow (delimit (delimit z ++ u₁) ++ u₂))) =
        weight (D.getD (decodeNat u₁) []) (decodeNat u₂) (decodeNat v) := by
    simp only [rankRow, firstFrame_delimit, afterFrame_delimit]
    exact Option.some.inj (decode_frameAt (decode_frameAt (decode_frameAt hD rfl u₁) rfl u₂) rfl v)
  have c11 : allF descent1 z (rawI z) = I.all fun a => !decide (a < n) || I.all fun b =>
      !decide (b < n) || I.all fun u => !decide (u < n) || (decide (u = 0) || I.any fun v =>
        decide (v < n) && (decide (Adjacent E A a b u v) &&
          decide (weight (D.getD a []) b v < weight (D.getD a []) b u))) := by
    apply allF_decode hI
    intro x a hx
    obtain rfl := Option.some.inj hx
    simp only [descent1, lt]
    congr 1
    apply allF_decode hI
    intro y b hy
    obtain rfl := Option.some.inj hy
    simp only [descent2, firstFrame_delimit, lt]
    congr 1
    apply allF_decode hI
    intro w u hw
    obtain rfl := Option.some.inj hw
    simp only [descent3, firstFrame_delimit, lt, z0]
    congr 2
    apply anyF_decode hI
    intro v t hv
    obtain rfl := Option.some.inj hv
    simp only [descent4, firstFrame_delimit, afterFrame_delimit, lt, adj, rank]
  have hgc := MaximumLeafSpanningTree.gcCheck_eq hN hE hC
  rw [checkRaw, hgc, c3, c4, frameCountEq_decode hW, hn, c6, c7, hb, c9, sk, z0, c10, c11]
  simp only [Certifies, Costs, Descent, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true,
    imp_iff_not_or, ne_eq, not_not]

/-! ### Soundness -/

private theorem adjacent_iff {n : ℕ} {E A : List (ℕ × ℕ)} {a b u v : Fin n} :
    Adjacent E A a b u v ↔ ((edgeGraph n (E ++ A)).deleteEdges {s(a, b)}).Adj u v := by
  have aux (L : List (ℕ × ℕ)) : (∃ e ∈ L, (e.1 = u.val ∧ e.2 = v.val) ∨
      (e.1 = v.val ∧ e.2 = u.val)) ↔ (u.val, v.val) ∈ L ∨ (v.val, u.val) ∈ L := by
    simp only [← Prod.ext_iff (y := (u.val, v.val)), ← Prod.ext_iff (y := (v.val, u.val))]
    simp [and_or_left, exists_or]
  rw [Adjacent, aux, aux, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  change _ ↔ (u ≠ v ∧ ((u.val, v.val) ∈ E ++ A ∨ (v.val, u.val) ∈ E ++ A)) ∧ _
  simp only [List.mem_append, ne_eq, Fin.ext_iff]
  tauto

private theorem Descent.connected {n : ℕ} {E A : List (ℕ × ℕ)} {I : List ℕ} {D : Ranks}
    (h : Descent n E A I D) (hn : 0 < n) (hi : ∀ j < n, j ∈ I) :
    (edgeGraph n (E ++ A)).IsEdgeConnected 2 := by
  rw [SimpleGraph.isEdgeConnected_two_iff_forall_preconnected]
  refine Sym2.ind fun a b => ?_
  let G := (edgeGraph n (E ++ A)).deleteEdges {s(a, b)}
  let r : Fin n := ⟨0, hn⟩
  let rank := fun u : Fin n => weight (D.getD a []) b u
  have reach (u : Fin n) : G.Reachable u r := by
    induction u using (measure rank).wf.induction with
    | h u ih =>
      by_cases hu : u.val = 0
      · exact (show u = r from Fin.ext hu) ▸ SimpleGraph.Reachable.rfl
      obtain ⟨v, -, hv, hadj, hlt⟩ := h a (hi _ a.isLt) a.isLt b (hi _ b.isLt) b.isLt
        u (hi _ u.isLt) u.isLt hu
      have hadj' : G.Adj u ⟨v, hv⟩ := adjacent_iff.mp hadj
      exact hadj'.reachable.trans (ih ⟨v, hv⟩ hlt)
  exact fun u v => (reach u).trans (reach v).symm

private def total (W : List (List ℕ)) (A : List (ℕ × ℕ)) : ℕ :=
  (A.map fun e => weight W e.1 e.2).sum

private theorem total_step (W : List (List ℕ)) {A : List (ℕ × ℕ)} {j : ℕ} (hj : j < A.length) :
    total W (A.drop j) = weight W (A.getD j (0, 0)).1 (A.getD j (0, 0)).2 +
      total W (A.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem _ _ hj]
  simp only [total, List.map_cons, List.sum_cons]

private theorem Costs.bound {W : List (List ℕ)} {B : ℕ} {A : List (ℕ × ℕ)} {I S : List ℕ}
    (h : Costs W B A I S) (h0 : 0 ∈ I) : total W A ≤ B := by
  have aux (j : ℕ) (hj : j ≤ A.length) : j ∈ I → total W (A.drop j) ≤ S.getD j 0 := by
    induction hj using Nat.decreasingInduction with
    | self => simp [total]
    | of_succ j hlt ih =>
      intro hmem
      obtain ⟨k, hk, rfl, he⟩ := h.2 j hmem hlt
      rw [total_step W hlt, ← he]
      exact Nat.add_le_add_left (ih hk) _
  simpa using (aux 0 (Nat.zero_le _) h0).trans (le_of_not_gt h.1)

private theorem Certifies.sound {i : Inst} {c : Cert} (h : Certifies i c) :
    WellFormed i ∧ BridgeConnectivityAugmentationFeasible i := by
  obtain ⟨hn, hg, ⟨_, h0, rfl⟩, hnext, hw, hr, hmat, hb, ha, hs, hd⟩ := h
  have hi (j : ℕ) (hj : j < i.1) : j ∈ c.2.1 := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      obtain ⟨_, hk, rfl⟩ := hnext j (ih (by omega)) (by omega)
      exact hk
  obtain ⟨hnd, he⟩ := (GraphColoring.Verification.sound hg).1
  refine ⟨⟨hn, hnd, he, hw, hr, ?_, ?_, hb⟩, c.1, ha, hs.bound h0, hd.connected hn hi⟩
  · exact fun u hu v hv => (hmat u (hi u hu) hu v (hi v hv) hv).1
  · exact fun u hu v hv => (hmat u (hi u hu) hu v (hi v hv) hv).2

/-! ### Short certificates -/

private theorem short_edges {i : Inst} (h : BridgeConnectivityAugmentationFeasible i) :
    ∃ A : List (ℕ × ℕ), A.length ≤ i.1 * i.1 ∧
      (∀ e ∈ A, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧ total i.2.2.1 A ≤ i.2.2.2 ∧
      (edgeGraph i.1 (i.2.1 ++ A)).IsEdgeConnected 2 := by
  obtain ⟨A, ha, hb, hc⟩ := h
  have hsub : A.dedup ⊆ List.range i.1 ×ˢ List.range i.1 := by
    rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, -⟩ := ha _ (List.mem_dedup.mp he)
    exact List.mem_product.mpr ⟨List.mem_range.mpr hu, List.mem_range.mpr hv⟩
  refine ⟨A.dedup, ?_, fun e he => ha e (List.mem_dedup.mp he), ?_, ?_⟩
  · simpa only [List.length_product, List.length_range] using
      (List.nodup_dedup A).length_le_of_subset hsub
  · exact ((A.dedup_sublist.map (fun e => weight i.2.2.1 e.1 e.2)).sum_le_sum
      (fun _ _ => Nat.zero_le _)).trans hb
  · have heq : edgeGraph i.1 (i.2.1 ++ A.dedup) = edgeGraph i.1 (i.2.1 ++ A) := by
      ext u v
      simp [edgeGraph, SimpleGraph.fromRel_adj]
    rwa [heq]

private noncomputable def distances {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Ranks :=
  List.ofFn fun a : Fin n => List.ofFn fun b : Fin n =>
    List.ofFn fun u : Fin n => (G.deleteEdges {s(a, b)}).dist r u

private theorem distance_lookup {n : ℕ} (G : SimpleGraph (Fin n)) (r a b u : Fin n) :
    weight ((distances G r).getD a []) b u = (G.deleteEdges {s(a, b)}).dist r u := by
  simp [distances, weight, List.getD_eq_getElem?_getD]

private theorem distances_descent {n : ℕ} {E A : List (ℕ × ℕ)} (hn : 0 < n)
    (hg : (edgeGraph n (E ++ A)).IsEdgeConnected 2) {m : ℕ} (hm : n ≤ m) :
    Descent n E A (List.range m) (distances (edgeGraph n (E ++ A)) ⟨0, hn⟩) := by
  intro a _ ha b _ hb u _ hu hu0
  let G := edgeGraph n (E ++ A)
  let r : Fin n := ⟨0, hn⟩
  let x : Fin n := ⟨a, ha⟩
  let y : Fin n := ⟨b, hb⟩
  let z : Fin n := ⟨u, hu⟩
  have hc : (G.deleteEdges {s(x, y)}).Connected :=
    { preconnected := SimpleGraph.isEdgeConnected_two_iff_forall_preconnected.mp hg _
      nonempty := ⟨r⟩ }
  obtain ⟨v, hv, hdist⟩ := SimpleGraph.exists_parent hc (s := r) (v := z)
    (fun h => hu0 (congrArg Fin.val h))
  refine ⟨v, List.mem_range.mpr (v.isLt.trans_le hm), v.isLt, adjacent_iff.mpr hv, ?_⟩
  change weight ((distances G r).getD x []) y v < weight ((distances G r).getD x []) y z
  rw [distance_lookup, distance_lookup, ← hdist]
  exact Nat.lt_succ_self _

private theorem distances_length {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.IsEdgeConnected 2)
    (r : Fin n) : (bitEncode (distances G r)).length ≤
      n * (2 * (n * (2 * (n * (2 * n + 1)) + 1)) + 1) := by
  have layer {α : Type} [BitstringEncoding α] (f : Fin n → α) (M : ℕ)
      (h : ∀ i, (bitEncode (f i)).length ≤ M) :
      (bitEncode (List.ofFn f)).length ≤ n * (2 * M + 1) := by
    suffices hb : ∀ v ∈ List.ofFn f, (bitEncode v).length ≤ M by
      simpa using MaximumWeightConnectedSubgraph.length_encode_list_le M (List.ofFn f) hb
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact h i
  unfold distances
  apply layer
  intro a
  apply layer
  intro b
  apply layer
  intro u
  have hc : (G.deleteEdges {s(a, b)}).Connected :=
    { preconnected := SimpleGraph.isEdgeConnected_two_iff_forall_preconnected.mp hg _
      nonempty := ⟨r⟩ }
  -- A shortest path is a path, so it has fewer edges than there are vertices.
  obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist r u
  have hd : (G.deleteEdges {s(a, b)}).dist r u < n := by
    simpa [hlen] using hp.length_lt
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr (hd.trans Nat.lt_two_pow_self)

private def suffixes (W : List (List ℕ)) (A : List (ℕ × ℕ)) : List ℕ :=
  List.ofFn fun j : Fin (A.length + 1) => total W (A.drop j)

private theorem suffixes_costs {W : List (List ℕ)} {A : List (ℕ × ℕ)} {B m : ℕ} (hb : total W A ≤ B)
    (hm : A.length < m) : Costs W B A (List.range m) (suffixes W A) := by
  have look (j : ℕ) (hj : j ≤ A.length) : (suffixes W A).getD j 0 = total W (A.drop j) :=
    by rw [suffixes, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  constructor
  · rw [look 0 (Nat.zero_le _), List.drop_zero]
    exact not_lt.mpr hb
  · intro j _ hj
    refine ⟨j + 1, List.mem_range.mpr (lt_of_le_of_lt hj hm), rfl, ?_⟩
    rw [look _ hj, look j hj.le, total_step W hj]

private theorem suffixes_length {W : List (List ℕ)} {A : List (ℕ × ℕ)} {B N : ℕ}
    (hb : total W A ≤ B) (hB : B.size ≤ N + 1) : (bitEncode (suffixes W A)).length ≤
      (A.length + 1) * (2 * (N + 1) + 1) := by
  have h : ∀ v ∈ suffixes W A, v.size ≤ N + 1 := by
    intro v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    have hsub : total W (A.drop j) ≤ total W A :=
      ((List.drop_sublist j.val A).map (fun e : ℕ × ℕ => weight W e.1 e.2)).sum_le_sum
        (fun _ _ => Nat.zero_le _)
    exact (Nat.size_le_size (hsub.trans hb)).trans hB
  simpa [suffixes] using list_nat_encode_length_le _ (N + 1) h

-- The four framed fields each have length at most M * (12M + 3). The remaining
-- field is a cube of ranks, with one framing overhead per level.
private noncomputable def sizeBound : Polynomial ℕ :=
  let M := Polynomial.X * Polynomial.X + Polynomial.X + 1
  Polynomial.C 8 * (M * (Polynomial.C 12 * M + Polynomial.C 3)) + Polynomial.C 4 +
    M * (Polynomial.C 2 * (M * (Polynomial.C 2 * (M * (Polynomial.C 2 * M + 1)) + 1)) + 1)

private theorem input_bounds {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) : i.1 ≤ x.length ∧ i.2.1.length ≤ x.length ∧
      i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨n, E, W, B⟩ := i
  have he := decoded_middle_list_length_le hx
  obtain ⟨_, ht⟩ := decode_pair_fields hx
  obtain ⟨_, hu⟩ := decode_pair_fields ht
  obtain ⟨hm, hb⟩ := decode_pair_fields hu
  have hm' := decoded_list_length_le hm
  have hB := MaximumWeightConnectedSubgraph.size_decodeNat_le
    (afterFrame (afterFrame (afterFrame x)))
  rw [Option.some.inj hb] at hB
  have hl : W.length = n := hw.2.2.2.1
  have := length_frames x
  have := length_frames (afterFrame x)
  have := length_frames (afterFrame (afterFrame x))
  dsimp only
  omega

private theorem complete {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : BridgeConnectivityAugmentationFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ sizeBound.eval x.length ∧ Certifies i c := by
  obtain ⟨hnx, hex, hbx⟩ := input_bounds hx hw
  obtain ⟨hn, hnd, he, hrows, hcols, hsymm, hpos, hb⟩ := hw
  obtain ⟨A, hlen, ha, hle, hg⟩ := short_edges hf
  have hc : GraphColoring.GraphColoringFeasible (i.1, i.2.1, i.1) := by
    unfold GraphColoring.GraphColoringFeasible
    simpa using (GraphColoring.Graph (i.1, i.2.1, i.1)).colorable_of_fintype
  obtain ⟨cs, hok, hcs, hcol⟩ := GraphColoring.Verification.complete ⟨hnd, he⟩ hc
  let M := x.length * x.length + x.length + 1
  have hM : x.length < M := by unfold M; omega
  have hnM := hnx.trans_lt hM
  have haM : A.length < M := by
    have := hlen.trans (Nat.mul_le_mul hnx hnx)
    unfold M
    omega
  let S := suffixes i.2.2.1 A
  let D := distances (edgeGraph i.1 (i.2.1 ++ A)) ⟨0, hn⟩
  refine ⟨(A, List.range M, S, cs, D), ?_, hn, hok, ⟨0, List.mem_range.mpr (by omega), rfl⟩,
    ?_, hrows, hcols, ?_, hb, ha, suffixes_costs hle haM, distances_descent hn hg hnM.le⟩
  · let L := M * (12 * M + 3)
    have aL : (bitEncode A).length ≤ L := by
      refine (GraphColoring.Verification.witness_length_le A i.1 fun e h =>
        ⟨(ha e h).1, (ha e h).2.1⟩).trans (Nat.mul_le_mul haM.le ?_)
      omega
    have iL : (bitEncode (List.range M)).length ≤ L := by
      refine (bounded_nat_list_encode_length_le _ M (by simp) fun _ h =>
        List.mem_range.mp h).trans (Nat.mul_le_mul_left M ?_)
      omega
    have sL : (bitEncode S).length ≤ L :=
      (suffixes_length hle hbx).trans (Nat.mul_le_mul haM (by omega))
    have cL : (bitEncode cs).length ≤ L := by
      refine (GraphColoring.Verification.witness_length_le cs _ hcol).trans
        (Nat.mul_le_mul (hcs.le.trans (hex.trans hM.le)) ?_)
      rw [← Nat.mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 12 (hex.trans hM.le)) 3
    have dL : (bitEncode D).length ≤
        M * (2 * (M * (2 * (M * (2 * M + 1)) + 1)) + 1) := by
      apply (distances_length hg ⟨0, hn⟩).trans
      gcongr
    change (delimit (bitEncode A) ++ (delimit (bitEncode (List.range M)) ++
      (delimit (bitEncode S) ++ (delimit (bitEncode cs) ++ bitEncode D)))).length ≤ _
    simp only [List.length_append, length_delimit, sizeBound, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    unfold L M at *
    omega
  · exact fun j _ hj => ⟨j + 1, List.mem_range.mpr (lt_of_le_of_lt hj hnM), rfl⟩
  · exact fun u _ hu v _ hv => ⟨hsymm u hu v hv, hpos u hu v hv⟩

/-! ### The verifier on arbitrary bitstrings -/

-- The bitstring decodes to a pair of an instance and a certificate, and passes `checkRaw`.
private def accepts (z : Bits) : Bool := (bitDecode (α := Inst × Cert) z).isSome && checkRaw z

private def verifier (q : Bits × Bits) : Bool := accepts (delimit q.1 ++ q.2)

private theorem polyVerifier : IsPolyTime verifier := by
  have hn := polyDecodable_nat
  have he : PolyDecodable (List (ℕ × ℕ)) := polyDecodable_list (polyDecodable_prod hn hn)
  have hl := polyDecodable_list hn
  have hm := polyDecodable_list hl
  have hp : PolyDecodable (Inst × Cert) := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod he (polyDecodable_prod hm hn)))
    (polyDecodable_prod he (polyDecodable_prod hl (polyDecodable_prod hl
      (polyDecodable_prod he (polyDecodable_list hm)))))
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyFromRaw ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
    (combine and (hp _ hid) polyCheckRaw)) ?_
  rintro ⟨x, w⟩
  change accepts (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]
  rfl

/-- **BRIDGE-CONNECTIVITY AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bridgeConnectivityAugmentation_mem_NP :
    bridgeConnectivityAugmentationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨sizeBound, verifier, polyVerifier, fun x => ?_⟩
  have pack (w : Bits) : bitDecode (α := Inst × Cert) (delimit x ++ w) =
      (bitDecode (α := Inst) x).bind fun i => (bitDecode (α := Cert) w).map fun c => (i, c) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  cases hx : bitDecode (α := Inst) x with
  | none => simp [bridgeConnectivityAugmentationDec, hx, verifier, accepts, pack]
  | some i =>
    simp only [bridgeConnectivityAugmentationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hlen, hc⟩ := complete hx hw hf
      have hz : bitDecode (α := Inst × Cert) (delimit x ++ bitEncode c) = some (i, c) := by
        simp [pack, hx]
      exact ⟨bitEncode c, hlen, by simp [verifier, accepts, hz, (checkRaw_iff hz).mpr hc]⟩
    · rintro ⟨w, -, hv⟩
      simp only [verifier, accepts, Bool.and_eq_true, pack, hx, Option.bind_some,
        Option.isSome_map] at hv
      obtain ⟨hw, hp⟩ := hv
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hw
      have hz : bitDecode (α := Inst × Cert) (delimit x ++ w) = some (i, c) := by
        simp [pack, hx, hc]
      exact Certifies.sound ((checkRaw_iff hz).mp hp)

end MetaMathlibExt.Complexity.NPComplete.BridgeConnectivityAugmentation
