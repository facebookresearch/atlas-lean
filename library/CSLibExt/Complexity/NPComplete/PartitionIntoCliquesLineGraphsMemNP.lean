/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage

/-!
# Partition into cliques on line graphs belongs to NP

We reuse the NP test for interval graph completion on line graphs. With a budget of `n * n`
the complete graph is always an affordable interval supergraph, so for positive `n` this checks
exactly the input edge list and the existence of a line graph root. For the completion witness
it suffices to list root edges on the support, with endpoint labels below `2 * n`. We use
closure under polynomial preimages to obtain the verifier for this part.

For the partition, a table assigns `d` distinct vertices to `b` blocks. The remaining vertices
get singleton blocks, so the budget check is `n + b ≤ K + d`. A partition gives such a table
on just the support: each isolated vertex already has a block to itself. Neither certificate
needs to enumerate isolated vertices when `n` is given in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open IntervalGraphCompletionLineGraphs (intervalGraphCompletionLineGraphsDec
  intervalGraphCompletionLineGraphs_mem_NP)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (inListRaw pairEqRaw pairEqRaw_eq)

private abbrev Table := List (ℕ × ℕ)
private abbrev Cert := ℕ × ℕ × Table

variable {n K b d : ℕ} {E L : Table}

/-! ### Recognising the input graph -/

private def completionInput (x : Bits) : Bits :=
  let N := firstFrame x
  delimit N ++ (delimit (firstFrame (afterFrame x)) ++ encodeNat (decodeNat N * decodeNat N))

private theorem polyCompletion : IsPolyTime completionInput :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyEncodeMul polyFirstFrame polyFirstFrame))

private theorem affordable (n : ℕ) (E : Table) :
    IntervalGraphCompletion.IntervalGraphCompletionFeasible (n, E, n * n) := by
  refine ⟨⊤, le_top, ?_, fun _ => 0, fun _ => 0, fun _ => le_rfl, fun u v h => ?_⟩
  · have hc := Fintype.card_le_of_injective (fun a : Sym2 (Fin n) => a.out)
      (Quotient.out_injective (s := Sym2.Rel.setoid (Fin n)))
    refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
    simpa using hc
  · exact iff_of_true ((SimpleGraph.top_adj _ _).mpr h) ⟨0, ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩

private theorem completion_iff {x : Bits} (hx : bitDecode x = some (n, E, K))
    (hk : 0 < K) (hle : K ≤ n) :
    intervalGraphCompletionLineGraphsDec (completionInput x) = true ↔ WellFormed (n, E, K) := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  have he := (decode_pair_fields ht).1
  have hd : bitDecode (completionInput x) = some (n, E, n * n) := by
    have hm : bitDecode (α := ℕ) (encodeNat (n * n)) = some (n * n) := bitDecode_bitEncode _
    simp only [completionInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, hn, he, Option.bind_some, Option.map_some, Option.some.inj hn, hm]
  have hp := Nat.mul_pos (hk.trans_le hle) (hk.trans_le hle)
  simp only [intervalGraphCompletionLineGraphsDec, hd, decide_eq_true_eq, affordable, and_true]
  exact ⟨fun h => ⟨⟨h.1.1, hk, hle⟩, h.2⟩, fun h => ⟨⟨h.1.1, hp⟩, h.2⟩⟩

/-! ### Partial block assignments -/

-- Equal keys must have equal block labels. Equal labels on different keys require an edge.
private abbrev Agree (E : Table) (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 → p.2 = q.2) ∧
    (p.2 = q.2 → p.1 = q.1 ∨ (p.1, q.1) ∈ E ∨ (q.1, p.1) ∈ E)

private def Valid (n K b : ℕ) (E L : Table) : Prop :=
  n + b ≤ K + L.length ∧ L.Nodup ∧ ∀ p ∈ L, p.1 < n ∧ p.2 < b ∧ ∀ q ∈ L, Agree E p q

private theorem feasible (h : Valid n K b E L) : PartitionIntoCliquesFeasible (n, E, K) := by
  obtain ⟨hbudget, hnd, hrow⟩ := h
  let S := (L.map Prod.fst).toFinset
  let T := Finset.range n \ S
  have hs : S ⊆ Finset.range n := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr (hrow p hp).1
  have hn : (L.map Prod.fst).Nodup := hnd.map_on fun p hp q hq he =>
    Prod.ext he (((hrow p hp).2.2 q hq).1 he)
  let A := Fin b ⊕ ↥T
  have hcard : Fintype.card A ≤ K := by
    have hc := Finset.card_sdiff_add_card_eq_card hs
    rw [List.toFinset_card_of_nodup hn, List.length_map, Finset.card_range] at hc
    simp only [A, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, T]
    omega
  have assign (u : Fin n) : ∃ a : A, match a with
      | .inl j => (u.val, j.val) ∈ L
      | .inr v => u.val = v.val := by
    by_cases hu : u.val ∈ S
    · obtain ⟨⟨v, j⟩, hp, hv⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      exact ⟨.inl ⟨j, (hrow _ hp).2.1⟩, (show v = u.val from hv) ▸ hp⟩
    · exact ⟨.inr ⟨u.val, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr u.isLt, hu⟩⟩, rfl⟩
  choose a ha using assign
  let f := Fintype.equivFin A
  refine ⟨_, hcard, fun u => f (a u), fun j u hu v hv hne => ⟨hne, ?_⟩⟩
  have eq := f.injective ((show f (a u) = j from hu).trans hv.symm)
  have h₁ := ha u
  have h₂ := ha v
  rw [eq] at h₁
  generalize a v = t at h₁ h₂
  cases t with
  | inl i =>
    exact (((hrow (u.val, i.val) h₁).2.2 (v.val, i.val) h₂).2 rfl).resolve_left
      (Fin.val_ne_of_ne hne)
  | inr i => exact (hne (Fin.ext (Eq.trans h₁ (Eq.symm h₂)))).elim

private theorem sparse (hf : PartitionIntoCliquesFeasible (n, E, K)) :
    ∃ b L, Valid n K b E L ∧ b ≤ n ∧ L.length ≤ 2 * E.length := by
  classical
  obtain ⟨k, hk, c, hc⟩ := hf
  let G := Graph (n, E, K)
  let S := G.support.toFinset
  let B := S.image c
  have isolated {u v : Fin n} (hu : u ∈ Sᶜ) (he : c u = c v) : u = v := by
    by_contra hne
    exact Finset.mem_compl.mp hu (Set.mem_toFinset.mpr ⟨v, hc _ he rfl hne⟩)
  have hdis : Disjoint (Sᶜ.image c) B := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hj'
    exact Finset.mem_compl.mp hu (isolated hu he.symm ▸ hv)
  have hbudget := Finset.card_le_univ (Sᶜ.image c ∪ B)
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_iff.mpr
    (fun _ hu _ _ he => isolated hu he), Fintype.card_fin] at hbudget
  have hsize := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at hsize
  let f := Fintype.equivFin B
  let label (u : S) : B := ⟨c u.val, Finset.mem_image_of_mem _ u.property⟩
  let row (u : S) := (u.val.val, (f (label u)).val)
  have hlen : (S.attach.toList.map row).length = S.card := by simp
  refine ⟨Fintype.card B, S.attach.toList.map row, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hlen, Fintype.card_coe]
    change k ≤ K at hk
    omega
  · exact S.attach.nodup_toList.map fun _ _ h => Subtype.ext (Fin.ext (congrArg Prod.fst h))
  · intro p hp
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
    refine ⟨u.val.isLt, (f (label u)).isLt, fun q hq => ?_⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hq
    constructor
    · exact fun h => congrArg (fun t => (row t).2) (Subtype.ext (Fin.ext h) : u = v)
    · intro h
      by_cases huv : u.val = v.val
      · exact Or.inl (congrArg Fin.val huv)
      have he : c u.val = c v.val := congrArg Subtype.val (f.injective (Fin.ext h))
      exact Or.inr (hc _ he rfl huv).2
  · rw [Fintype.card_coe]
    exact Finset.card_image_le.trans (by omega)
  · rw [hlen]
    have sub : S.toList.map Fin.val ⊆ E.map Prod.fst ++ E.map Prod.snd := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, -, huv⟩ := Set.mem_toFinset.mp (Finset.mem_toList.mp hu)
      rcases huv with h | h
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)
    simpa [two_mul] using ((S.nodup_toList.map Fin.val_injective).subperm sub).length_le

/-! ### Reading and checking a table -/

private def compatible (c y : Bits) : Bool :=
  let G := firstFrame c
  let x := afterFrame c
  let u := firstFrame x
  let v := firstFrame y
  let sameVertex := decide (decodeNat u = decodeNat v)
  let sameBlock := decide (decodeNat (afterFrame x) = decodeNat (afterFrame y))
  (!sameVertex || sameBlock) && (!sameBlock || sameVertex ||
    inListRaw G (delimit u ++ v) || inListRaw G (delimit v ++ u))

-- The context holds the bounds (n,b), followed by the two lists (edges, assignments).
private def rowTest (c x : Bits) : Bool :=
  decide (decodeNat (firstFrame x) < decodeNat (firstFrame (firstFrame c))) &&
    decide (decodeNat (afterFrame x) < decodeNat (afterFrame (firstFrame c))) &&
    allF compatible (delimit (firstFrame (afterFrame c)) ++ x) (afterFrame (afterFrame c))

private def check (x w : Bits) : Bool :=
  let N := firstFrame x
  let G := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  let B := firstFrame w
  let D := firstFrame (afterFrame w)
  let R := afterFrame (afterFrame w)
  (bitDecode (α := PartitionIntoCliquesInstance) x).isSome &&
    (bitDecode (α := Cert) w).isSome && !k.isEmpty && !decide (decodeNat N < decodeNat k) &&
    !decide (decodeNat k + decodeNat D < decodeNat N + decodeNat B) &&
    frameCountEq D R && BanksWinner.nodupRaw false R &&
    allF rowTest (delimit (delimit N ++ B) ++ (delimit G ++ R)) R

private theorem edge_iff {G : Bits} (he : bitDecode G = some E) (u v : Bits) :
    inListRaw G (delimit u ++ v) = true ↔ (decodeNat u, decodeNat v) ∈ E := by
  have h : bitDecode (delimit u ++ v) = some (decodeNat u, decodeNat v) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  rw [inListRaw, anyF_decode he fun _ _ ht => pairEqRaw_eq h ht]
  simp

private theorem rows_iff {N B G R : Bits} (he : bitDecode G = some E) (hl : bitDecode R = some L) :
    allF rowTest (delimit (delimit N ++ B) ++ (delimit G ++ R)) R = true ↔
      ∀ p ∈ L, p.1 < decodeNat N ∧ p.2 < decodeNat B ∧ ∀ q ∈ L, Agree E p q := by
  have test (x : Bits) (p : ℕ × ℕ) (hx : bitDecode x = some p) :
      rowTest (delimit (delimit N ++ B) ++ (delimit G ++ R)) x =
        (decide (p.1 < decodeNat N) && decide (p.2 < decodeNat B) &&
          L.all fun q => decide (Agree E p q)) := by
    obtain ⟨hu, hi⟩ := decode_pair_fields hx
    simp only [rowTest, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hi]
    congr 1
    refine allF_decode hl fun y q hy => ?_
    obtain ⟨hv, hj⟩ := decode_pair_fields hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [compatible, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      edge_iff he, Option.some.inj hu, Option.some.inj hi, Option.some.inj hv, Option.some.inj hj,
      Agree, imp_iff_not_or, or_assoc]
  simp only [allF_decode hl test, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]

private theorem check_iff {x w : Bits} (hx : bitDecode x = some (n, E, K))
    (hw : bitDecode w = some (b, d, L)) :
    check x w = true ↔ 0 < K ∧ K ≤ n ∧ L.length = d ∧ Valid n K b E L := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  obtain ⟨hb, ht'⟩ := decode_pair_fields hw
  obtain ⟨hd, hl⟩ := decode_pair_fields ht'
  simp only [check, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and,
    Bool.not_eq_true', Bool.eq_false_iff, List.isEmpty_iff, ← decodeNat_eq_zero_iff,
    rows_iff he hl, BanksWinner.nodupRaw_pair hl, frameCountEq_decode hl, decide_eq_true_eq,
    Option.some.inj hn, Option.some.inj hk, Option.some.inj hb, Option.some.inj hd, not_lt,
    Valid, and_assoc, Nat.pos_iff_ne_zero, ne_eq]
  grind

private theorem short {x : Bits} (hx : bitDecode x = some (n, E, K))
    (h : Valid n K b E L) (hb : b ≤ n) (hl : L.length ≤ 2 * E.length) :
    (bitEncode (b, L.length, L)).length ≤ 32 * (x.length + 1) ^ 2 := by
  have hn := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
  rw [Option.some.inj (decode_pair_fields hx).1] at hn
  have hs := length_frames x
  have hd := hl.trans (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
  have he := MinimumEquivalentDigraph.length_encode_list_le L (3 * (x.length + 1) + 1) (by
    intro p hp
    obtain ⟨hu, hj, -⟩ := h.2.2 p hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size hu.le
    have := Nat.size_le_size (hj.le.trans hb)
    omega)
  have hsize : L.length.size ≤ L.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have := Nat.size_le_size hb
  change (delimit (bitEncode b) ++ (delimit (bitEncode L.length) ++ bitEncode L)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.mul_le_mul_right (2 * (3 * (x.length + 1) + 1) + 1) hd]

/-! ### Polynomial time and the two certificates -/

private theorem polyRowTest : IsPolyTime fun s => rowTest (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have eq : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  have G := f.comp f
  have x := f.comp a
  have u := x.comp f
  have v := a.comp f
  have sameV := polyNatEq u v
  have sameB := polyNatEq (x.comp a) (a.comp a)
  have pair : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.or (polyNotB sameV) sameB)
      (combine Bool.or (combine Bool.or (combine Bool.or (polyNotB sameB) sameV)
        (polyAnyF eq (polyPack u v) G)) (polyAnyF eq (polyPack v u) G))
  have bounds := combine Bool.and (polyNatLt v (G.comp f)) (polyNatLt (a.comp a) (G.comp a))
  exact combine Bool.and bounds (polyAllF pair (polyPack u a) (x.comp a))

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => check (X s) (W s) := by
  have nat := polyDecodable_nat
  have table := polyDecodable_list (polyDecodable_prod nat nat)
  have inst := polyDecodable_prod nat (polyDecodable_prod table nat)
  have cert := polyDecodable_prod nat (polyDecodable_prod nat table)
  have N := hx.comp polyFirstFrame
  have G := (hx.comp polyAfterFrame).comp polyFirstFrame
  have k := (hx.comp polyAfterFrame).comp polyAfterFrame
  have B := hw.comp polyFirstFrame
  have D := (hw.comp polyAfterFrame).comp polyFirstFrame
  have R := (hw.comp polyAfterFrame).comp polyAfterFrame
  have decode (i : ℕ) : decodeNat (encodeNat i) = i := Option.some.inj (bitDecode_bitEncode i)
  have budget := polyNotB (polyNatLt (polyEncodeAdd k D) (polyEncodeAdd N B))
  simp only [decode] at budget
  have shape := combine Bool.and (inst _ hx) (cert _ hw)
  have size := combine Bool.and (combine Bool.and shape (polyNotB (k.comp polyIsEmpty)))
    (polyNotB (polyNatLt N k))
  have count := combine Bool.and (combine Bool.and size budget) (polyFrameCountEq D R)
  exact combine Bool.and (combine Bool.and count (BanksWinner.polyNodupRaw false R))
    (polyAllF polyRowTest (polyPack (polyPack N B) (polyPack G R)) R)

-- The bound on the first certificate must still hold after we enlarge the overall budget.
private def verify (p : Polynomial ℕ) (V : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let r := firstFrame q.2
  decide (r.length ≤ p.eval q.1.length) && V (q.1, r) && check q.1 (afterFrame q.2)

private theorem polyVerify (p : Polynomial ℕ) {V : Bits × Bits → Bool} (hv : IsPolyTime V) :
    IsPolyTime (verify p V) := by
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  have r := w.comp polyFirstFrame
  have size := (polyPair (x.comp (polySize p)) r).comp polyLengthLe
  have root := (polyPair x r).comp hv
  refine polyFromRaw (combine Bool.and (combine Bool.and size root)
    (polyCheck x (w.comp polyAfterFrame))) ?_
  rintro ⟨a, z⟩
  simp only [show bitEncode (a, z) = delimit (bitEncode a) ++ bitEncode z from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, verify]

/-- **PARTITION INTO CLIQUES belongs to NP for line graphs.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesLineGraphs_mem_NP :
    partitionIntoCliquesLineGraphsDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, V, hv, hV⟩ := comp_mem_NP intervalGraphCompletionLineGraphs_mem_NP polyCompletion
  refine ⟨Polynomial.C 2 * p + 1 + Polynomial.C 32 * (Polynomial.X + 1) ^ 2,
    verify p V, polyVerify p hv, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [partitionIntoCliquesLineGraphsDec, hx, verify, check]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [partitionIntoCliquesLineGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨r, hr, ha⟩ := (hV x).mp ((completion_iff hx hw.1.2.1 hw.1.2.2).mpr hw)
      obtain ⟨b, L, hl, hb, hlen⟩ := sparse hf
      refine ⟨delimit r ++ bitEncode (b, L.length, L), ?_, ?_⟩
      · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
        exact Nat.add_le_add (by omega) (short hx hl hb hlen)
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨hr, ha⟩, (check_iff hx (bitDecode_bitEncode _)).mpr
          ⟨hw.1.2.1, hw.1.2.2, rfl, hl⟩⟩
    · rintro ⟨w, -, h⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hr, ha⟩, ht⟩ := h
      cases hw : bitDecode (α := Cert) (afterFrame w) with
      | none => simp [check, hw] at ht
      | some c =>
        obtain ⟨b, d, L⟩ := c
        obtain ⟨hk, hle, -, hl⟩ := (check_iff hx hw).mp ht
        exact ⟨(completion_iff hx hk hle).mp ((hV x).mpr ⟨_, hr, ha⟩), feasible hl⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphs
