/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingDefs

import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MAXIMUM INDUCED MATCHING

The reduction adds a leaf to every vertex of an INDEPENDENT SET instance. An independent set
gives an induced matching of pendant edges. Conversely, the first endpoints of any induced
matching form an independent set of the same size.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits cliqueToDensest)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open Computability (encodeNat decodeNat)

private def pendant (n i : ℕ) : ℕ × ℕ := (i, n + i)

private def pendants (n count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).reverse.map (pendant n)

private def attach (n k : ℕ) (es : List (ℕ × ℕ)) : MaximumInducedMatchingInstance :=
  (n + n, pendants n n ++ es, k)

private theorem mem_pendants {n count : ℕ} {e : ℕ × ℕ} :
    e ∈ pendants n count ↔ ∃ i < count, pendant n i = e := by
  simp [pendants]

private theorem attach_wellFormed {n k : ℕ} {es : List (ℕ × ℕ)}
    (hd : es.Nodup) (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    WellFormed (attach n k es) := by
  have oriented : ∀ e ∈ (attach n k es).2.1, e.1 < n ∧ e.1 < e.2 ∧ e.2 < n + n := by
    intro e hm
    rcases List.mem_append.mp hm with hp | ho
    · obtain ⟨i, hi, rfl⟩ := mem_pendants.mp hp
      simp only [pendant]
      omega
    · have := he e ho
      omega
  refine ⟨List.nodup_append.mpr ⟨?_, hd, ?_⟩, ?_⟩
  · exact List.Nodup.map (fun _ _ h => congrArg Prod.fst h)
      (List.nodup_reverse.mpr List.nodup_range)
  · rintro e hp _ ho rfl
    obtain ⟨i, hi, rfl⟩ := mem_pendants.mp hp
    have := (he _ ho).2
    simp [pendant] at this
  · intro e hm
    obtain ⟨h₁, h₂, h₃⟩ := oriented e hm
    exact ⟨h₂.trans h₃, h₃, h₂.ne, fun h => h₂.not_gt (oriented _ h).2.1⟩

private theorem edges_eq_filter {n : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) :
    edgesOfBits n bits = (pairs n).filter (fun e => adjBits n bits e.1 e.2) := by
  have agree := (KGVerify.all_zip_pairs hlen
    (fun e b => b == adjBits n bits e.1 e.2)).mpr (fun _ _ _ _ => by simp)
  simp only [List.all_eq_true, beq_iff_eq] at agree
  unfold edgesOfBits markedEdges
  conv_rhs => rw [← List.map_fst_zip (l₂ := bits) hlen.ge]
  generalize (pairs n).zip bits = zs at agree ⊢
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨e, flag⟩ := z
    have head := agree (e, flag) List.mem_cons_self
    have tail := ih (fun z hz => agree z (List.mem_cons_of_mem _ hz))
    change flag = adjBits n bits e.1 e.2 at head
    cases flag <;> simp [← head, tail]

private theorem edges_iff_adj {n : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) {i j : Fin n} (hij : i.val < j.val) :
    (i.val, j.val) ∈ edgesOfBits n bits ↔ (toGraph n bits).Adj i j := by
  rw [edges_eq_filter hlen, List.mem_filter]
  change (_ ∧ _) ↔ (i ≠ j ∧ adjBits n bits i j = true)
  have hne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
  exact ⟨fun h => ⟨hne, h.2⟩, fun h => ⟨mem_pairs.mpr ⟨hij, j.isLt⟩, h.2⟩⟩

private theorem attach_feasible {n k : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) :
    MaximumInducedMatchingFeasible (attach n k (edgesOfBits n bits)) ↔
      ∃ s, (toGraph n bits).IsNIndepSet k s := by
  have sub : (edgesOfBits n bits).Sublist (pairs n) := edges_eq_filter hlen ▸ List.filter_sublist
  let es := edgesOfBits n bits
  have old (e : ℕ × ℕ) (he : e ∈ es) : e.1 < e.2 ∧ e.2 < n := by
    obtain ⟨i, j⟩ := e
    exact mem_pairs.mp (sub.subset he)
  have bound (e : ℕ × ℕ) (h : e ∈ pendants n n ++ es) : e.1 < n := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_pendants.mp h
      exact hi
    · exact (old e h).1.trans (old e h).2
  constructor
  · rintro ⟨M, hM, hk, disjoint, noCross⟩
    have hnd := (attach_wellFormed ((pairs_nodup n).sublist sub)
      old (k := k)).1.sublist hM
    let S := M.toFinset.attach.image fun e =>
      (⟨e.val.1, bound _ (hM.subset (List.mem_toFinset.mp e.property))⟩ : Fin n)
    have hc : S.card = M.length := by
      dsimp only [S]
      rw [Finset.card_image_of_injOn, Finset.card_attach, List.toFinset_card_of_nodup hnd]
      intro e _ g _ he
      apply Subtype.ext
      by_contra hn
      exact (disjoint _ (List.mem_toFinset.mp e.property)
        _ (List.mem_toFinset.mp g.property) hn).1 (congrArg Fin.val he)
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (hk.trans_eq hc.symm)
    refine ⟨s, ⟨?_, hcard⟩⟩
    have forward {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S)
        (hlt : u.val < v.val) (ha : (toGraph n bits).Adj u v) : False := by
      obtain ⟨e, _, eu⟩ := Finset.mem_image.mp hu
      obtain ⟨g, _, gv⟩ := Finset.mem_image.mp hv
      have hu' : e.val.1 = u.val := congrArg Fin.val eu
      have hv' : g.val.1 = v.val := congrArg Fin.val gv
      have hne : e.val ≠ g.val := by
        intro h
        have := congrArg Prod.fst h
        omega
      have he := (edges_iff_adj hlen hlt).mpr ha
      exact noCross _ (List.mem_append_right _ he) _ (List.mem_toFinset.mp e.property)
        _ (List.mem_toFinset.mp g.property) hne (Or.inl ⟨Or.inl hu'.symm, Or.inl hv'.symm⟩)
    intro u hu v hv hne ha
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact forward (hs hu) (hs hv) h ha
    · exact forward (hs hv) (hs hu) h ha.symm
  · rintro ⟨s, hs⟩
    let V := s.map (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ)
    let M := ((List.range n).reverse.filter (· ∈ V)).map (pendant n)
    have hList : ((List.range n).reverse.filter (· ∈ V)).toFinset = V := by
      ext a
      constructor
      · intro h
        exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
      · intro h
        obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp h
        exact List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨by simp, decide_eq_true h⟩)
    have hlenM : M.length = k := by
      have hnd := (List.nodup_reverse.mpr (List.nodup_range (n := n))).filter (· ∈ V)
      dsimp only [M]
      rw [List.length_map, ← List.toFinset_card_of_nodup hnd, hList]
      simpa [V] using hs.card_eq
    have hverts {e : ℕ × ℕ} (h : e ∈ M) :
        ∃ a : Fin n, a ∈ s ∧ pendant n a.val = e := by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      have ha' : a ∈ V := of_decide_eq_true (List.mem_filter.mp ha).2
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha'
      exact ⟨v, hv, rfl⟩
    have hsub : M.Sublist (pendants n n) := List.filter_sublist.map _
    refine ⟨M, hsub.trans (List.sublist_append_left _ _), hlenM.ge, ?_, ?_⟩
    · intro e he g hg hne
      obtain ⟨a, -, rfl⟩ := hverts he
      obtain ⟨b, -, rfl⟩ := hverts hg
      have hab : a.val ≠ b.val := fun h => hne (congrArg (pendant n) h)
      have := a.isLt
      have := b.isLt
      simp only [pendant]
      omega
    · intro e he f hf g hg hne
      obtain ⟨a, ha, rfl⟩ := hverts hf
      obtain ⟨b, hb, rfl⟩ := hverts hg
      have hab : a.val ≠ b.val := fun h => hne (congrArg (pendant n) h)
      have ha' := a.isLt
      have hb' := b.isLt
      simp only [pendant]
      rcases List.mem_append.mp he with he | he
      · obtain ⟨v, hv, rfl⟩ := mem_pendants.mp he
        simp only [pendant]
        omega
      · have hor := old e he
        have notAdj : ¬ (toGraph n bits).Adj a b :=
          hs.isIndepSet ha hb (fun h => hab (congrArg Fin.val h))
        rintro (⟨he₁, he₂⟩ | ⟨he₂, he₁⟩)
        · have h₁ : e.1 = a.val := by omega
          have h₂ : e.2 = b.val := by omega
          have hm : (a.val, b.val) ∈ es := by simpa [← h₁, ← h₂] using he
          exact notAdj ((edges_iff_adj hlen (by omega)).mp hm)
        · have h₁ : e.1 = b.val := by omega
          have h₂ : e.2 = a.val := by omega
          have hm : (b.val, a.val) ∈ es := by simpa [← h₁, ← h₂] using he
          exact notAdj ((edges_iff_adj hlen (by omega)).mp hm).symm

private abbrev Bits := List Bool

private theorem polyIdentity : IsPolyTime (fun s : Bits => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- This block contains the next index and the encoding of the new leaf edge.
private def leafBlock (s : Bits) : Bits :=
  let i := afterFrame s
  delimit (encodeNat (decodeNat i + 1)) ++
    delimit (delimit i ++ encodeNat (decodeNat (firstFrame s) + decodeNat i))

private theorem polyLeafBlock : IsPolyTime leafBlock :=
  polyPack (polyEncodeAdd polyAfterFrame (polyConst (encodeNat 1)))
    ((polyPack polyAfterFrame (polyEncodeAdd polyFirstFrame polyAfterFrame)).comp polyDelimit)

private theorem leafBlock_encode (n i : ℕ) :
    leafBlock (delimit (encodeNat n) ++ encodeNat i) =
      delimit (encodeNat (i + 1)) ++ delimit (bitEncode (pendant n i)) := by
  simp [leafBlock, pendant, Computability.decode_encodeNat]
  rfl

-- The padding decreases as fuel is consumed, leaving room for each emitted block.
private noncomputable def leafState (p : Polynomial ℕ) (n fuel buf : Bits) : Bits :=
  delimit n ++ (delimit fuel ++
    (delimit (List.replicate ((Polynomial.X * p).eval (delimit n ++ (n ++ fuel)).length) false)
      ++ buf))

private theorem polyLeafState (p : Polynomial ℕ) {n fuel buf : Bits → Bits}
    (hn : IsPolyTime n) (hf : IsPolyTime fuel) (hb : IsPolyTime buf) :
    IsPolyTime fun s => leafState p (n s) (fuel s) (buf s) :=
  polyPack hn (polyPack hf (polyPack
    ((polyPack hn (polyAppend hn hf)).comp (polySize (Polynomial.X * p))) hb))

private def buffer (s : Bits) : Bits := afterFrame (afterFrame (afterFrame s))

private theorem polyBuffer : IsPolyTime buffer :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private noncomputable def writeStep (p : Polynomial ℕ) (s : Bits) : Bits :=
  let n := firstFrame s
  let fuel := firstFrame (afterFrame s)
  let i := firstFrame (buffer s)
  let next := leafState p n fuel.tail
    (leafBlock (delimit n ++ i) ++ afterFrame (buffer s))
  if !fuel.isEmpty && decide (decodeNat i < decodeNat n) &&
      decide (next.length ≤ s.length) then next else s

private theorem polyWriteStep (p : Polynomial ℕ) : IsPolyTime (writeStep p) := by
  have hf := polyAfterFrame.comp polyFirstFrame
  have hi := polyBuffer.comp polyFirstFrame
  have hn := polyLeafState p polyFirstFrame (hf.comp polyTail)
    (polyAppend ((polyPack polyFirstFrame hi).comp polyLeafBlock)
      (polyBuffer.comp polyAfterFrame))
  have test := MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and
    (polyNotB (hf.comp polyIsEmpty)) (polyNatLt hi polyFirstFrame)
  exact polyIte (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and test
    ((polyPair polyIdentity hn).comp polyLengthLe)) hn polyIdentity

private theorem leafState_length (p : Polynomial ℕ) (n fuel buf : Bits) :
    (leafState p n fuel buf).length =
      2 * n.length + 2 * fuel.length + 3 +
        2 * ((Polynomial.X * p).eval (delimit n ++ (n ++ fuel)).length) + buf.length := by
  simp only [leafState, length_delimit, List.length_append, List.length_replicate]
  omega

private theorem writeStep_cons (p : Polynomial ℕ)
    (hp : ∀ a, (leafBlock a).length ≤ p.eval a.length) {n i : ℕ} (hi : i < n)
    (b : Bool) (fuel buf : Bits) :
    writeStep p (leafState p (encodeNat n) (b :: fuel) (delimit (encodeNat i) ++ buf)) =
      leafState p (encodeNat n) fuel
        (delimit (encodeNat (i + 1)) ++ (delimit (bitEncode (pendant n i)) ++ buf)) := by
  let z := (delimit (encodeNat n) ++ (encodeNat n ++ fuel)).length
  have hlen : (delimit (encodeNat n) ++ (encodeNat n ++ b :: fuel)).length = z + 1 := by
    simp [z, Nat.add_assoc]
  have hArg : (delimit (encodeNat n) ++ encodeNat i).length ≤ z := by
    have hsize := Nat.size_le_size hi.le
    simp only [z, length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
    omega
  have hmon : p.eval z ≤ p.eval (z + 1) := TM2Composition.eval_mono p (by omega)
  have hblock := (hp _).trans
    ((TM2Composition.eval_mono p hArg).trans hmon)
  have hpad : (Polynomial.X * p).eval z + (leafBlock (delimit (encodeNat n) ++ encodeNat i)).length
      ≤ (Polynomial.X * p).eval (z + 1) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left z hmon) hblock
  have hfit : (leafState p (encodeNat n) fuel
        (leafBlock (delimit (encodeNat n) ++ encodeNat i) ++ buf)).length ≤
      (leafState p (encodeNat n) (b :: fuel) (delimit (encodeNat i) ++ buf)).length := by
    rw [leafState_length, leafState_length, hlen]
    change _ + 2 * (Polynomial.X * p).eval z + _ ≤ _
    simp only [List.length_append, List.length_cons]
    omega
  simp only [writeStep, leafState, buffer, firstFrame_delimit, afterFrame_delimit, List.tail_cons,
    List.isEmpty_cons, Bool.not_false, Computability.decode_encodeNat, decide_eq_true hi,
    Bool.true_and]
  simp only [leafState] at hfit
  rw [ite_eq_left (decide_eq_true hfit), leafBlock_encode, List.append_assoc
    (delimit (encodeNat (i + 1))) (delimit (bitEncode (pendant n i))) buf]

private noncomputable def writeLeaves (p : Polynomial ℕ) (n fuel edges : Bits) : Bits :=
  afterFrame (buffer ((writeStep p)^[(bitEncode
    (leafState p n fuel ([false] ++ edges))).length + 1]
      (leafState p n fuel ([false] ++ edges))))

private theorem polyWriteLeaves (p : Polynomial ℕ) {n fuel edges : Bits → Bits}
    (hn : IsPolyTime n) (hf : IsPolyTime fuel) (he : IsPolyTime edges) :
    IsPolyTime fun s => writeLeaves p (n s) (fuel s) (edges s) := by
  have hstep := (polyWriteStep p).iterate 0 (fun s => by
    simp only [length_bitEncode_bits, writeStep, Nat.add_zero]
    split
    next h =>
      have hle := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
      omega
    next => rfl)
  exact ((polyLeafState p hn hf (polyAppend (polyConst [false]) he)).comp hstep).comp
    (polyBuffer.comp polyAfterFrame)

private theorem encode_cons_edge (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (e :: es) = delimit (bitEncode e) ++ bitEncode es := rfl

private theorem writeSteps_result (p : Polynomial ℕ)
    (hp : ∀ a, (leafBlock a).length ≤ p.eval a.length) (n : ℕ)
    (t i : ℕ) (fuel : Bits) (es : List (ℕ × ℕ)) (hi : i ≤ n)
    (ht : n - i ≤ t) (hf : n - i ≤ fuel.length) :
    afterFrame (buffer ((writeStep p)^[t] (leafState p (encodeNat n) fuel
        (delimit (encodeNat i) ++ bitEncode (pendants n i ++ es))))) =
      bitEncode (pendants n n ++ es) := by
  induction t generalizing i fuel with
  | zero =>
    have hn : i = n := by omega
    subst i
    simp [leafState, buffer]
  | succ t ih =>
    by_cases he : i = n
    · subst i
      have hfix : writeStep p (leafState p (encodeNat n) fuel
          (delimit (encodeNat n) ++ bitEncode (pendants n n ++ es))) =
          leafState p (encodeNat n) fuel
            (delimit (encodeNat n) ++ bitEncode (pendants n n ++ es)) := by
        simp [writeStep, leafState, buffer, Computability.decode_encodeNat]
      rw [Function.iterate_fixed hfix]
      simp [leafState, buffer]
    · cases fuel with
      | nil => simp at hf; omega
      | cons b fuel =>
        rw [Function.iterate_succ_apply, writeStep_cons p hp (by omega)]
        have hinc : pendants n (i + 1) = pendant n i :: pendants n i := by
          simp [pendants, List.range_succ]
        simpa only [hinc, List.cons_append, encode_cons_edge] using
          ih (i + 1) fuel (by omega) (by omega) (by simp at hf; omega)

private theorem writeLeaves_encode (p : Polynomial ℕ)
    (hp : ∀ a, (leafBlock a).length ≤ p.eval a.length) {n : ℕ} {fuel : Bits}
    (hf : n ≤ fuel.length) (es : List (ℕ × ℕ)) :
    writeLeaves p (encodeNat n) fuel (bitEncode es) = bitEncode (pendants n n ++ es) := by
  unfold writeLeaves
  change afterFrame (buffer ((writeStep p)^[(_ : ℕ)] (leafState p (encodeNat n) fuel
    (delimit (encodeNat 0) ++ bitEncode (pendants n 0 ++ es))))) = _
  refine writeSteps_result p hp n _ 0 fuel es (Nat.zero_le _) ?_ (by simpa using hf)
  rw [length_bitEncode_bits, leafState_length]
  omega

private noncomputable def convertGraph (p : Polynomial ℕ) (x : Bits) : Bits :=
  let y := cliqueToDensest x
  let n := firstFrame y
  if y.isEmpty then [] else
    delimit (encodeNat (decodeNat n + decodeNat n)) ++
      (delimit (writeLeaves p n x (firstFrame (afterFrame y))) ++
        firstFrame (afterFrame (afterFrame y)))

private theorem polyConvertGraph (p : Polynomial ℕ) : IsPolyTime (convertGraph p) := by
  have hy := isPolyTime_cliqueToDensest
  have hn := hy.comp polyFirstFrame
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hk := ((hy.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyPack (polyEncodeAdd hn hn) (polyPack (polyWriteLeaves p hn polyIdentity he) hk))

private theorem convertGraph_correct (p : Polynomial ℕ)
    (hp : ∀ a, (leafBlock a).length ≤ p.eval a.length) (x : Bits) :
    indSetDec x = maximumInducedMatchingDec (convertGraph p x) := by
  cases hd : decodeKG x with
  | none =>
    rw [indSetDec, kgDec_of_decodeKG_eq_none hd]
    simp [convertGraph, cliqueToDensest, hd, show maximumInducedMatchingDec [] = false from rfl]
  | some z =>
    obtain ⟨k, n, bits⟩ := z
    obtain rfl := decodeKG_eq_some_iff.mp hd
    rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
    by_cases hlen : bits.length = (pairs n).length
    · have hf : n ≤ (encodeKG k n bits).length := by
        simp [encodeKG]
        omega
      have hconvert : convertGraph p (encodeKG k n bits) =
          bitEncode (attach n k (edgesOfBits n bits)) := by
        have hy : cliqueToDensest (encodeKG k n bits) =
            delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
              (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
          simp only [cliqueToDensest, decodeKG_encodeKG, hlen, ite_true]
          rfl
        simp only [convertGraph, hy, firstFrame_delimit, afterFrame_delimit,
          Computability.decode_encodeNat, writeLeaves_encode p hp hf]
        have hne : (delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
            (delimit (encodeNat k) ++ encodeNat (k.choose 2)))).isEmpty = false := by
          cases encodeNat n <;> rfl
        rw [hne]
        rfl
      rw [hconvert]
      have sub : (edgesOfBits n bits).Sublist (pairs n) :=
        edges_eq_filter hlen ▸ List.filter_sublist
      have hw : WellFormed (attach n k (edgesOfBits n bits)) :=
        attach_wellFormed ((pairs_nodup n).sublist sub) (by
          rintro ⟨i, j⟩ h
          exact mem_pairs.mp (sub.subset h))
      simpa [hlen, maximumInducedMatchingDec, hw] using (attach_feasible (k := k) hlen).symm
    · simp [convertGraph, cliqueToDensest, hlen,
        show maximumInducedMatchingDec [] = false from rfl]

/-- **SAT reduces to MAXIMUM INDUCED MATCHING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: L. J. Stockmeyer and V. V. Vazirani, "NP-completeness of
some generalizations of the maximum matching problem", Information Processing Letters 15 (1982),
14-19; K. Cameron, "Induced matchings", Discrete Applied Mathematics 24 (1989), 97-102
(NP-completeness for bipartite graphs, polynomial for chordal graphs). -/
public theorem satDec_polyManyOneRed_maximumInducedMatching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumInducedMatchingDec := by
  obtain ⟨p, hp⟩ := polyLeafBlock.length_bound
  exact (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    ⟨convertGraph p, polyConvertGraph p, convertGraph_correct p hp⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching
