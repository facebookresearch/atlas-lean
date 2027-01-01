/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HaplotypeInferencePureParsimonyDefs
public import CSLibExt.Complexity.NPComplete.HaplotypeInferencePureParsimonyMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to haplotype inference by pure parsimony

`satDec_polyManyOneRed_haplotypeInferencePureParsimony` composes the chain
SAT → CLIQUE → INDEPENDENT SET → VERTEX COVER → HAPLOTYPE INFERENCE BY PURE PARSIMONY.
The last step maps a graph on `n` vertices with cover bound `k` to an instance with `n + 1`
sites and haplotype budget `n + k`. Site zero is a marker. Each vertex `i` gives a genotype
without entries `2`, which forces the haplotype with marker `1` and a single `1` at site `i`;
these account for `n` of the budget. Each edge `{u, v}` gives a genotype with `2` at the
marker and at both endpoints, so it needs a haplotype with marker `0`. A haplotype with
marker `0` and a single `1` at either endpoint suffices, so the budget `n + k` can be met
exactly when the graph has a vertex cover of size at most `k`.

## References

* G. Lancia, M. C. Pinotti, and R. Rizzi, *Haplotyping populations by pure parsimony:
  complexity of exact and approximation algorithms*, INFORMS Journal on Computing 16 (2004),
  348-359, doi:10.1287/ijoc.1040.0085.
* R. Sharan, B. V. Halldórsson, and S. Istrail, *Islands of tractability for parsimony
  haplotyping*, IEEE/ACM Transactions on Computational Biology and Bioinformatics 3 (2006),
  303-311, doi:10.1109/TCBB.2006.40. They credit the first NP-hardness proof to E. Hubbell
  (unpublished).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony

open Cslib.Complexity.Karp

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private def row (n d u v : ℕ) :=
  d :: (List.range n).map fun i => if i = u ∨ i = v then d else 0

private def target (n k : ℕ) (es : List (ℕ × ℕ)) :
    HaplotypeInferencePureParsimonyInstance :=
  (n + 1, (List.range n).map (fun i => row n 1 i i) ++
    es.map (fun e => row n 2 e.1 e.2), n + k)

variable {n k : ℕ}

private theorem formed (n k : ℕ) (es : List (ℕ × ℕ)) : WellFormed (target n k es) := by
  have good (d u v : ℕ) (hd : d ≤ 2) :
      (row n d u v).length = n + 1 ∧ ∀ x ∈ row n d u v, x ≤ 2 := by
    simp only [row, List.length_cons, List.length_map, List.length_range, List.forall_mem_cons,
      List.forall_mem_map, true_and]
    exact ⟨hd, fun _ _ => by split <;> omega⟩
  simp only [WellFormed, target, List.forall_mem_append, List.forall_mem_map]
  exact ⟨fun _ _ => good _ _ _ (by decide), fun _ _ => good _ _ _ (by decide)⟩

private abbrev Hap (n : ℕ) := Fin (n + 1) → Bool

private def unitHap (b : Bool) (i : Fin n) : Hap n :=
  Fin.cases b (fun j => decide (j = i))

private def base (n : ℕ) := Finset.univ.image (unitHap (n := n) true)

private theorem base_card (n : ℕ) : (base n).card = n := by
  have inj : Function.Injective (unitHap (n := n) true) := by
    intro i j h
    simpa [unitHap] using congrFun h i.succ
  simp [base, Finset.card_image_of_injective _ inj]

private theorem explains_row {d u v : ℕ} {a b : Hap n} :
    Explains (row n d u v) a b ↔
      let atSite := fun (x : ℕ) (j : Fin (n + 1)) =>
        (x = 0 → a j = false ∧ b j = false) ∧
        (x = 1 → a j = true ∧ b j = true) ∧ (x = 2 → a j ≠ b j)
      atSite d 0 ∧ ∀ i : Fin n, atSite (if i.val = u ∨ i.val = v then d else 0) i.succ := by
  simp [Explains, Fin.forall_fin_succ, row, List.getD_eq_getElem?_getD]

private theorem forced {i : Fin n} {a b : Hap n} :
    Explains (row n 1 i i) a b ↔ a = unitHap true i ∧ b = unitHap true i := by
  rw [explains_row]
  simp only [funext_iff, Fin.forall_fin_succ, unitHap, Fin.cases_zero, Fin.cases_succ,
    or_self, ← Fin.ext_iff]
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨⟨(h.2.1 trivial).1, fun j => ?_⟩, ⟨(h.2.1 trivial).2, fun j => ?_⟩⟩ <;>
      specialize hs j <;> by_cases hj : j = i <;> simp [hj] at hs ⊢ <;> tauto
  · rintro ⟨⟨ha, ha'⟩, hb, hb'⟩
    exact ⟨by simp [ha, hb], fun j => by by_cases hj : j = i <;> simp [ha', hb', hj]⟩

private theorem edge_pair {i j : Fin n} (hne : i ≠ j) (b : Bool) :
    Explains (row n 2 i j) (unitHap b i) (unitHap (!b) j) := by
  rw [explains_row]
  refine ⟨by simp [unitHap], fun l => ?_⟩
  simp only [unitHap, Fin.cases_succ, ← Fin.ext_iff]
  by_cases hi : l = i <;> by_cases hj : l = j <;> simp_all

private theorem forward {bits : Bits} (hl : bits.length = (pairs n).length)
    (s : Finset (Fin n)) (hs : s.card = k) (hc : (toGraph n bits).IsVertexCover ↑s) :
    HaplotypeInferencePureParsimonyFeasible (target n k (edgesOfBits n bits)) := by
  let H := base n ∪ s.image (unitHap false)
  have hm (i : Fin n) : unitHap true i ∈ H :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hu (i : Fin n) (hi : i ∈ s) : unitHap false i ∈ H :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  refine ⟨H, (Finset.card_union_le _ _).trans (Nat.add_le_add (base_card n).le
    (Finset.card_image_le.trans hs.le)), ?_⟩
  simp only [target, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  constructor
  · intro u h
    let i : Fin n := ⟨u, h⟩
    exact ⟨_, hm i, _, hm i, (forced (i := i)).mpr ⟨rfl, rfl⟩⟩
  · rintro ⟨u, v⟩ he
    obtain ⟨huv, hv⟩ := edge_increasing he
    let i : Fin n := ⟨u, huv.trans hv⟩
    let j : Fin n := ⟨v, hv⟩
    have hne : i ≠ j := (show i < j from huv).ne
    have hadj : (toGraph n bits).Adj i j := ⟨hne, (mem_edges hl huv hv).mp he⟩
    rcases hc hadj with h | h
    · exact ⟨_, hu i h, _, hm j, edge_pair hne false⟩
    · exact ⟨_, hm i, _, hu j h, edge_pair hne true⟩

-- Even a pair consisting of the empty haplotype and a marked doubleton costs a
-- non-forced haplotype with a nonempty vertex support.
private theorem extra {i j : Fin n} (hne : i ≠ j) {a b : Hap n}
    (h : Explains (row n 2 i j) a b) :
    ∃ c : Hap n, (c = a ∨ c = b) ∧ c ∉ base n ∧
      (∃ l : Fin n, c l.succ = true) ∧
      ∀ l : Fin n, c l.succ = true → l = i ∨ l = j := by
  rw [explains_row] at h
  obtain ⟨hz, hv⟩ := h
  have hi : a i.succ ≠ b i.succ := (hv i).2.2 (by simp)
  have hj : a j.succ ≠ b j.succ := (hv j).2.2 (by simp)
  have off (l : Fin n) (hli : l ≠ i) (hlj : l ≠ j) :
      a l.succ = false ∧ b l.succ = false :=
    (hv l).1 (by simp [← Fin.ext_iff, hli, hlj])
  have cost (c : Hap n) (hc : c ∈ base n) :
      c 0 = true ∧ ¬ (c i.succ = true ∧ c j.succ = true) := by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hc
    simp [unitHap]
    grind
  have pick : (a ∉ base n ∧ (a i.succ = true ∨ a j.succ = true)) ∨
      (b ∉ base n ∧ (b i.succ = true ∨ b j.succ = true)) := by
    have := hz.2.2 rfl
    have ca := cost a
    have cb := cost b
    grind
  rcases pick with ⟨ha, ha'⟩ | ⟨hb, hb'⟩
  · refine ⟨a, .inl rfl, ha, ?_, fun l ht => ?_⟩
    · exact ha'.elim (fun h => ⟨i, h⟩) (fun h => ⟨j, h⟩)
    · by_contra! hn
      exact Bool.false_ne_true ((off l hn.1 hn.2).1.symm.trans ht)
  · refine ⟨b, .inr rfl, hb, ?_, fun l ht => ?_⟩
    · exact hb'.elim (fun h => ⟨i, h⟩) (fun h => ⟨j, h⟩)
    · by_contra! hn
      exact Bool.false_ne_true ((off l hn.1 hn.2).2.symm.trans ht)

private theorem backward {bits : Bits} (hl : bits.length = (pairs n).length) (hk : k ≤ n)
    (h : HaplotypeInferencePureParsimonyFeasible (target n k (edgesOfBits n bits))) :
    ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover ↑s := by
  classical
  obtain ⟨H, hcard, hex⟩ := h
  change Finset (Hap n) at H
  change H.card ≤ n + k at hcard
  simp only [target, List.forall_mem_append, List.forall_mem_map, List.mem_range] at hex
  have sub : base n ⊆ H := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨a, ha, b, _, hab⟩ := hex.1 i i.isLt
    rwa [← ((forced (i := i)).mp hab).1]
  let R := (H \ base n).filter fun c => ∃ i : Fin n, c i.succ = true
  have bound : R.card ≤ k := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_sdiff_of_subset sub, base_card]
    omega
  have pick (c : R) : ∃ i : Fin n, c.val i.succ = true := (Finset.mem_filter.mp c.property).2
  choose f hf using pick
  obtain ⟨s, hs, _, heq⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (R.attach.image f))
    (Finset.card_image_le.trans (show R.attach.card ≤ k by simpa using bound)) (by simpa using hk)
  have cover (i j : Fin n) (hij : i < j) (hadj : (toGraph n bits).Adj i j) :
      i ∈ s ∨ j ∈ s := by
    obtain ⟨a, ha, b, hb, hab⟩ := hex.2 (i.val, j.val) ((mem_edges hl hij j.isLt).mpr hadj.2)
    obtain ⟨c, hc, hn, hp, hc'⟩ := extra hij.ne hab
    have hm : c ∈ H := by rcases hc with rfl | rfl <;> assumption
    let r : R := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hm, hn⟩, hp⟩⟩
    have hr := hs (Finset.mem_image_of_mem f (Finset.mem_attach R r))
    rcases hc' _ (hf r) with e | e
    · exact .inl (e ▸ hr)
    · exact .inr (e ▸ hr)
  refine ⟨s, heq, ?_⟩
  intro i j hadj
  rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
  · exact cover i j hlt hadj
  · exact (cover j i hgt hadj.symm).symm

/-! ### Encoding the rows -/

private def emitRow (n d : ℕ) (u v : Bits) :=
  delimit (bitEncode (row n d (decodeNat u) (decodeNat v)))

private def emitEdges (n : ℕ) (es : Bits) :=
  (List.range (frameMarks es).length).flatMap fun i =>
    let p := frameAt (encodeNat i) es
    emitRow n 2 (firstFrame p) (afterFrame p)

private def emit (n k : ℕ) (es : Bits) :=
  delimit (encodeNat (n + 1)) ++ (delimit
    (((List.range n).flatMap fun i => emitRow n 1 (encodeNat i) (encodeNat i)) ++
      emitEdges n es) ++ encodeNat (n + k))

private theorem encoded {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap (fun x => delimit (bitEncode x)) := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

private theorem emit_eq (n k : ℕ) (es : List (ℕ × ℕ)) :
    emit n k (bitEncode es) = bitEncode (target n k es) := by
  have hp (e : ℕ × ℕ) : bitEncode e = delimit (encodeNat e.1) ++ encodeNat e.2 := rfl
  have he : emitEdges n (bitEncode es) =
      es.flatMap (fun e => delimit (bitEncode (row n 2 e.1 e.2))) := by
    unfold emitEdges
    rw [show bitEncode es = ((es.map bitEncode).map delimit).flatten from rfl,
      frameMarks_frames]
    simp only [List.length_replicate, List.length_map, frameAt, undelimitBlocks_flatten_delimit,
      decode_encodeNat]
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have h : i < es.length := by simpa using hi'
    simp [List.getD_eq_getElem?_getD, h, hp, emitRow]
  change _ = delimit (encodeNat (n + 1)) ++
    (delimit (bitEncode (target n k es).2.1) ++ encodeNat (n + k))
  rw [emit, he, encoded]
  simp only [target, List.flatMap_append, List.flatMap_map, emitRow,
    decode_encodeNat]

private theorem polyLen {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => encodeNat (f x).length) := by
  have h (w : Bits) : firstFrame (delimit w) = w := by simpa using firstFrame_delimit w []
  simpa only [Function.comp_def, h] using
    (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private theorem polyZeros {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.replicate (f x).length false) := by
  simpa [Function.comp_def] using
    hf.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize Polynomial.X)

private theorem polyRow (d : ℕ) {a u v : Bits → Bits}
    (ha : IsPolyTime a) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => emitRow (a x).length d (u x) (v x)) := by
  have enc (m : ℕ) (p q : Bits) : emitRow m d p q =
      delimit (delimit (encodeNat d) ++ ((List.range m).flatMap fun i =>
        if decide (i = decodeNat p) || decide (i = decodeNat q) then delimit (encodeNat d)
        else delimit (encodeNat 0))) := by
    rw [emitRow, row, encoded, List.flatMap_cons, List.flatMap_map]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    apply congrArg delimit
    apply congrArg (delimit (encodeNat d) ++ ·)
    apply congrArg (fun f : ℕ → Bits => (List.range m).flatMap f)
    funext i
    split <;> rfl
  simp only [enc]
  have wrap {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime (fun x => delimit (f x)) := hf.comp polyDelimit
  apply wrap
  apply polyPack (polyConst _)
  apply polyFlatMapRange (polyZeros ha)
  have test {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime (fun s => decide ((firstFrame s).length = decodeNat (f (afterFrame s)))) := by
    simpa only [Function.comp_def, decode_encodeNat] using
      polyNatEq (polyLen polyFirstFrame) (polyAfterFrame.comp hf)
  exact polyIte (IsPolyTime.combine Bool.or (test hu) (test hv)) (polyConst _) (polyConst _)

private theorem polyEmit {a b es : Bits → Bits}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (he : IsPolyTime es) :
    IsPolyTime (fun x => emit (a x).length (b x).length (es x)) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hn : IsPolyTime (fun x => encodeNat ((a x).length + 1)) := by
    simpa using polyLen (polyAppend ha (polyConst [false]))
  have hk : IsPolyTime (fun x => encodeNat ((a x).length + (b x).length)) := by
    simpa using polyLen (polyAppend ha hb)
  apply polyPack hn
  refine polyPack (polyAppend ?_ ?_) hk
  · apply polyFlatMapRange (polyZeros ha)
    exact polyRow 1 (polyAfterFrame.comp ha) (polyLen polyFirstFrame) (polyLen polyFirstFrame)
  · apply polyFlatMapRange (polyZeros (he.comp hm))
    have hp := polyFrameAt (polyLen polyFirstFrame) (polyAfterFrame.comp he)
    exact polyRow 2 (polyAfterFrame.comp ha) (hp.comp polyFirstFrame) (hp.comp polyAfterFrame)

/-! ### Reading the two unary headers and checking validity -/

private def header (front : Bool) := scan (fun active b =>
  (active && b, if active then (if b && front then [false] else [])
    else if front then [] else [b])) (fun _ => []) true

private theorem header_eq (front : Bool) (m : ℕ) (r : Bits) :
    header front (List.replicate m true ++ false :: r) =
      if front then List.replicate m false else r := by
  unfold header
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan]
    cases front <;> induction r <;> simp_all [scan]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, scan, List.replicate_succ]
    cases front <;> simp_all

private def reduce (x : Bits) :=
  let a := header true (header false x)
  let b := header true x
  if (cliqueToDensest x).isEmpty then []
  else if decide (a.length < b.length) then []
  else emit a.length b.length (firstFrame (afterFrame (cliqueToDensest x)))

private theorem polyReduce : IsPolyTime reduce := by
  have hp (b : Bool) : IsPolyTime (header b) := polyScan _ _ _
  have ha := (hp false).comp (hp true)
  have ht := polyNatLt (polyLen ha) (polyLen (hp true))
  simp only [decode_encodeNat] at ht
  have hc := isPolyTime_cliqueToDensest
  exact polyIte (hc.comp polyIsEmpty) (polyConst []) (polyIte ht (polyConst [])
    (polyEmit ha (hp true) ((hc.comp polyAfterFrame).comp polyFirstFrame)))

private theorem reject : haplotypeInferencePureParsimonyDec [] = false := by
  have h : bitDecode (α := HaplotypeInferencePureParsimonyInstance) [] = none := rfl
  simp [haplotypeInferencePureParsimonyDec, h]

private theorem correct (x : Bits) :
    vertexCoverDec x = haplotypeInferencePureParsimonyDec (reduce x) := by
  cases hx : decodeKG x with
  | none =>
    rw [vertexCoverDec, kgDec_of_decodeKG_eq_none hx]
    simpa [reduce, cliqueToDensest, hx] using reject.symm
  | some t =>
    obtain ⟨k, n, bits⟩ := t
    rw [decodeKG_eq_some_iff] at hx
    subst x
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hl : bits.length = (pairs n).length
    · have hc : cliqueToDensest (encodeKG k n bits) =
          delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
            (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
        rw [cliqueToDensest, decodeKG_encodeKG]
        simp only [hl, ↓reduceIte]
        rfl
      have ne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
        rw [hc]
        cases encodeNat n <;> rfl
      have hr : reduce (encodeKG k n bits) = if n < k then [] else
          bitEncode (target n k (edgesOfBits n bits)) := by
        unfold reduce
        rw [ne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hc, afterFrame_delimit, firstFrame_delimit]
        simp only [encodeKG, header_eq, Bool.false_eq_true, ↓reduceIte, List.length_replicate,
          decide_eq_true_eq, emit_eq]
      rw [hr, and_iff_right hl]
      by_cases hk : n < k
      · simp only [hk, ↓reduceIte, reject, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs, _⟩
        have := Finset.card_le_univ s
        simp only [Fintype.card_fin] at this
        omega
      · simp only [hk, ↓reduceIte, haplotypeInferencePureParsimonyDec, bitDecode_bitEncode,
          decide_eq_true_eq, formed, true_and]
        exact ⟨fun ⟨s, hs, hc'⟩ => forward hl s hs hc', backward hl (le_of_not_gt hk)⟩
    · simp [hl, reduce, cliqueToDensest, reject]

end Helpers

/-- **SAT reduces to HAPLOTYPE INFERENCE BY PURE PARSIMONY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Lancia, Pinotti, and Rizzi (2004); Sharan, Halldórsson, and
Istrail (2006). -/
public theorem satDec_polyManyOneRed_haplotypeInferencePureParsimony :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec haplotypeInferencePureParsimonyDec
    := by
  apply satDec_polyManyOneRed_cliqueDec.trans
  apply cliqueDec_polyManyOneRed_indSetDec.trans
  apply indSetDec_polyManyOneRed_vertexCoverDec.trans
  exact ⟨reduce, polyReduce, correct⟩

/-- **HAPLOTYPE INFERENCE BY PURE PARSIMONY is NP-complete.** The decision problem on
bitstrings belongs to NP, and every problem in NP reduces to it by a polynomial-time
many-one reduction.

Source: G. Lancia, M. C. Pinotti, and R. Rizzi, "Haplotyping populations by pure parsimony:
complexity of exact and approximation algorithms", INFORMS Journal on Computing 16 (2004),
348-359, doi:10.1287/ijoc.1040.0085.

Source: R. Sharan, B. V. Halldórsson, and S. Istrail, "Islands of tractability for parsimony
haplotyping", IEEE/ACM Transactions on Computational Biology and Bioinformatics 3 (2006),
303-311, doi:10.1109/TCBB.2006.40 (NP-hardness, crediting the first proof to E. Hubbell,
unpublished). -/
public theorem haplotypeInferencePureParsimony_npComplete :
    Cslib.Complexity.NPComplete haplotypeInferencePureParsimonyDec :=
  Cslib.Complexity.NPComplete.mk haplotypeInferencePureParsimony_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_haplotypeInferencePureParsimony)

end MetaMathlibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony
