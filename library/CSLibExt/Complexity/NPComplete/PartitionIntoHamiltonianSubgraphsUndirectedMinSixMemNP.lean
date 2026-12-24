/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSixDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PARTITION INTO HAMILTONIAN SUBGRAPHS (undirected, parts of size at least 6) belongs to NP

This module proves `partitionIntoHamiltonianSubgraphsUndirectedMinSix_mem_NP`. An instance is a
vertex count `n` and an edge list `E`, and it is a yes-instance when it is well formed and some
permutation `σ` of the vertices has an edge `{v, σ v}` at every vertex `v` and no cycle of length
at most five. A certificate is a pair `(U, S)` of lists of natural numbers; the certificate of such
a permutation `σ` is `U = List.range n` and `S = [σ 0, σ 1, …, σ (n - 1)]`.

The check `check` asks that

* the sparse GRAPH COLORING check `GraphColoring.Verification.ok` passes on `(n, E, n)`, with the
  color pair of each edge `(u, v)` taken to be `(u, v)` itself;
* `U` and `S` have `n` entries each, and `U` is empty or ascends towards `n`
  (`MaximumLeafSpanningTree.ascending`);
* every vertex `v` of `U` occurs in `S`, some edge of `E` joins `v` and `S[v]`
  (`InducedPath.joins`), and `v ↦ S[v]` does not return to `v` within five steps.

`check_sound` and `check_complete` relate the check to the problem, and
`exists_short_certificate` gives a yes-instance `x` a passing certificate of at most
`24 (|x| + 1)²` bits. `checkRaw` is the check on raw bit strings, written with the loops over
frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the raw checks
`MaximumLeafSpanningTree.gcInst`, `MaximumLeafSpanningTree.natLtRaw`,
`ClosureCertificatesRaw.natMemRaw` and `InducedPath.stepRaw`; it compares numbers by their values
and reads the image of a vertex as the frame of `S` at that index
(`ThreeColorabilityC6Free.decodeNat_frameAt`). `checkRaw_eq` relates it to `check`, and
`polyCheckRaw` bounds its running time. The verifier assembly follows
`ConjunctiveBooleanQueryMemNP`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSix

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise gcInst gcCheck_eq
  decode_shift natLtRaw natLtRaw_eq)
open InducedPath (joins ok_self stepRaw stepRaw_eq polyJoinsRaw)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open ThreeColorabilityC6Free (decodeNat_frameAt)

/-! ### The check on decoded instances -/

/-- The check of a certificate `(U, S)` against a decoded instance `(n, E)`. -/
private def check (i : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance)
    (c : List ℕ × List ℕ) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2 i.2 && decide (c.1.length = i.1) &&
    decide (c.2.length = i.1) && (c.1.isEmpty || ascending id c.1 i.1) &&
    c.1.all fun v => c.2.contains v && (i.2.any fun e => joins e v (c.2.getD v 0)) &&
      (List.range 5).all fun m => !decide ((fun k => c.2.getD k 0)^[m + 1] v = v)

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance}
    {c : List ℕ × List ℕ} (h : check i c = true) :
    WellFormed i ∧ PartitionIntoHamiltonianSubgraphsUndirectedMinSixFeasible i := by
  obtain ⟨n, E⟩ := i
  obtain ⟨U, S⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hok, hU⟩, hS⟩, hasc⟩, hv⟩ := h
  -- Every vertex is listed in `U`.
  have hmem : ∀ v < n, v ∈ U := by
    rcases hasc with he | ha
    · rw [List.isEmpty_iff] at he
      subst he
      simp only [List.length_nil] at hU
      omega
    · obtain ⟨-, hpw, hlt⟩ := ascending_iff.1 ha
      exact fun v hv' => mem_of_pairwise (by simpa using hpw) hlt hU hv'
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, List.any_eq_true] at hv
  have hperm : List.Perm (List.range n) S :=
    (List.nodup_range.subperm fun v hv' =>
      List.contains_iff_mem.1 (hv v (hmem v (List.mem_range.1 hv'))).1.1).perm_of_length_le
        (by simp [hS])
  have hnd : S.Nodup := hperm.nodup_iff.1 List.nodup_range
  have hlt : ∀ s ∈ S, s < n := fun s hs => List.mem_range.1 (hperm.mem_iff.2 hs)
  let τ : Fin n → Fin n := fun v =>
    ⟨S[v.1]'(by rw [hS]; exact v.2), hlt _ (List.getElem_mem _)⟩
  have hinj : Function.Injective τ := fun a b hab =>
    Fin.ext ((hnd.getElem_inj_iff).1 (congrArg Fin.val hab))
  let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have hσ : ∀ v : Fin n, (σ v : ℕ) = S.getD v 0 := fun v => by
    rw [List.getD_eq_getElem _ _ (by rw [hS]; exact v.2)]
    rfl
  refine ⟨(GraphColoring.Verification.sound hok).1, σ, fun v => ?_⟩
  obtain ⟨⟨-, e, he, hev⟩, hcyc⟩ := hv v (hmem v v.2)
  have hne : ∀ m < 6, 0 < m → (σ ^ m) v ≠ v := by
    intro m hm6 hm0 heq
    have := hcyc (m - 1) (by omega)
    rw [Nat.sub_add_cancel hm0, ← Function.Semiconj.iterate_right (f := Fin.val) (ga := σ)
      (gb := fun k => S.getD k 0) hσ m v, ← Equiv.Perm.coe_pow, heq] at this
    simp at this
  refine ⟨?_, hne⟩
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => hne 1 (by norm_num) one_pos (by rw [pow_one]; exact h.symm), ?_⟩
  simp only [joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ← hσ v] at hev
  rcases hev with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (by rw [← h₁, ← h₂]; exact he)
  · exact Or.inr (by rw [← h₁, ← h₂]; exact he)

/-- **Completeness.** A well-formed instance with a permutation as in the problem passes the
certificate that lists the vertices and their images. -/
private theorem check_complete {i : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance}
    (hw : WellFormed i) {σ : Equiv.Perm (Fin i.1)}
    (hσ : ∀ v, (Graph i).Adj v (σ v) ∧ ∀ m < 6, 0 < m → (σ ^ m) v ≠ v) :
    check i (List.range i.1, List.ofFn fun v => (σ v : ℕ)) = true := by
  obtain ⟨n, E⟩ := i
  have hS : ∀ v : Fin n, (σ v : ℕ) = (List.ofFn fun v => (σ v : ℕ)).getD v 0 := fun v => by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.length_range, List.length_ofFn,
    and_true, ok_self (K := n) hw, true_and]
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine Bool.or_eq_true_iff.2 (Or.inr (ascending_iff.2 ⟨?_, ?_, fun a ha => ?_⟩))
      · simpa using Nat.pos_iff_ne_zero.1 hn
      · simpa using List.pairwise_lt_range
      · exact List.mem_range.1 ha
  · simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, List.any_eq_true]
    intro v hv
    obtain ⟨hadj, hcyc⟩ := hσ ⟨v, hv⟩
    have hv' : List.getD (List.ofFn fun v => (σ v : ℕ)) v 0 = σ ⟨v, hv⟩ := (hS ⟨v, hv⟩).symm
    refine ⟨⟨List.contains_iff_mem.2 (List.mem_ofFn.2 ⟨σ.symm ⟨v, hv⟩, by simp⟩), ?_⟩,
      fun m hm => ?_⟩
    · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      rw [hv']
      rcases hadj.2 with he | he
      · exact ⟨_, he, by simp [joins]⟩
      · exact ⟨_, he, by simp [joins]⟩
    · have h := Function.Semiconj.iterate_right (f := Fin.val) (ga := σ)
        (gb := fun k => (List.ofFn fun v => (σ v : ℕ)).getD k 0) hS (m + 1) ⟨v, hv⟩
      rw [← h, ← Equiv.Perm.coe_pow, Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun heq => hcyc (m + 1) (by omega) (Nat.succ_pos m) (Fin.ext heq)

/-! ### The check on raw bit strings -/

/-- The checks at a vertex `u`, read on `delimit S ++ E` and `u`: `u` occurs in `S`, some edge of
`E` joins `u` and the frame of `S` at index `u`, and following the frames of `S` by index from `u`
does not return to `u` within five steps. -/
private def vertexRaw (c u : List Bool) : Bool :=
  natMemRaw (firstFrame c) u && stepRaw (afterFrame c) u (frameAt u (firstFrame c)) &&
    (List.range 5).all fun m =>
      !decide (decodeNat ((fun j => frameAt j (firstFrame c))^[m + 1] u) = decodeNat u)

/-- The check on a raw instance `x` and a raw certificate `w`: both decode, and the check passes
on their raw fields. -/
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance) x).isSome &&
    (bitDecode (α := List ℕ × List ℕ) w).isSome &&
    GraphColoring.Verification.gcCheck (gcInst (firstFrame x) (afterFrame x)) (afterFrame x) &&
    frameCountEq (firstFrame x) (firstFrame w) && frameCountEq (firstFrame x) (afterFrame w) &&
    ((firstFrame w).isEmpty ||
      all2 natLtRaw [] (firstFrame w) (afterFrame (firstFrame w) ++ delimit (firstFrame x))) &&
    allF vertexRaw (delimit (afterFrame w) ++ afterFrame x) (firstFrame w)

/-! ### The raw check reads the decoded instance -/

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool}
    {i : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance} {c : List ℕ × List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E⟩ := i
  obtain ⟨U, S⟩ := c
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hU, hS⟩ := decode_pair_fields hw
  -- The raw vertex list is empty exactly when the decoded one is.
  have hempty : (firstFrame w).isEmpty = U.isEmpty := by
    have hU' := hU
    rw [decode_list_nat] at hU'
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.1 hU'
    rw [blocks_decode_sound hbs]
    rcases bs with _ | ⟨b, bs⟩
    · rfl
    · cases b <;> rfl
  have hvx : allF vertexRaw (delimit (afterFrame w) ++ afterFrame x) (firstFrame w) =
      U.all fun v => S.contains v && (E.any fun e => joins e v (S.getD v 0)) &&
        (List.range 5).all fun m => !decide ((fun k => S.getD k 0)^[m + 1] v = v) := by
    refine allF_decode hU fun u v hu => ?_
    obtain rfl : decodeNat u = v := Option.some.inj hu
    have hit : ∀ m, decodeNat ((fun j => frameAt j (afterFrame w))^[m] u) =
        (fun k => S.getD k 0)^[m] (decodeNat u) := fun m =>
      Function.Semiconj.iterate_right (f := decodeNat) (ga := fun j => frameAt j (afterFrame w))
        (gb := fun k => S.getD k 0) (decodeNat_frameAt hS) m u
    simp only [vertexRaw, firstFrame_delimit, afterFrame_delimit, natMemRaw_eq hS, stepRaw_eq hE,
      decodeNat_frameAt hS, hit]
  simp only [checkRaw, check, hx, hw, Option.isSome_some, Bool.true_and, gcCheck_eq hN hE hE,
    frameCountEq_decode hU, frameCountEq_decode hS, Option.some.inj hN, hempty, hvx,
    all2_decode hU (decode_shift hU hN) fun _ _ _ _ hu hv => natLtRaw_eq [] hu hv]
  rfl

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hIter : ∀ {R u : List Bool → List Bool}, IsPolyTime R → IsPolyTime u → ∀ m : ℕ,
      IsPolyTime fun s => (fun j => frameAt j (R s))^[m] (u s) := by
    intro R u hR hu m
    induction m with
    | zero => simpa using hu
    | succ m ih => simpa only [Function.iterate_succ_apply'] using polyFrameAt ih hR
  have hAll : ∀ {g : ℕ → List Bool → Bool}, (∀ m, IsPolyTime (g m)) → ∀ L : List ℕ,
      IsPolyTime fun s => L.all fun m => g m s := by
    intro g hg L
    induction L with
    | nil =>
      simpa using
        polyHead (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])
    | cons m L ih => simpa only [List.all_cons] using combine Bool.and (hg m) ih
  have hVertex : IsPolyTime fun s => vertexRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatMemRaw (hF.comp hF) hA)
      (polyAnyF (polyJoinsRaw hF hA) (polyPack hA (polyFrameAt hA (hF.comp hF))) (hF.comp hA)))
      (hAll (fun m => polyNotB (polyNatEq (hIter (hF.comp hF) hA (m + 1)) hA)) _)
  have hN := hX.comp hF
  have hE := hX.comp hA
  have hU := hW.comp hF
  have hS := hW.comp hA
  have hinst : PolyDecodable PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable (List ℕ × List ℕ) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list polyDecodable_nat)
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (polyPack hN (hE.comp hD)) hN)
    hE).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hchain := combine Bool.or (hU.comp polyIsEmpty)
    (polyAll2 (P := natLtRaw) (polyNatLt (hA.comp hF) (hA.comp hA))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hU
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hU.comp hA) (hN.comp hD)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) hgc)
    (polyFrameCountEq hN hU)) (polyFrameCountEq hN hS)) hchain)
    (polyAllF hVertex (polyPack hS hE) hU)

/-! ### Completeness with a short certificate -/

/-- **Completeness with a short certificate.** A well-formed, feasible instance passes the check
with a certificate of at most `24 (|x| + 1)²` bits on an encoding `x`. -/
private theorem exists_short_certificate {x : List Bool}
    {i : PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : PartitionIntoHamiltonianSubgraphsUndirectedMinSixFeasible i) :
    ∃ c : List ℕ × List ℕ, check i c = true ∧ (bitEncode c).length ≤ 24 * (x.length + 1) ^ 2 := by
  obtain ⟨σ, hσ⟩ := hf
  refine ⟨(List.range i.1, List.ofFn fun v => (σ v : ℕ)), check_complete hw hσ, ?_⟩
  obtain ⟨n, E⟩ := i
  -- The endpoints of the edges cover the vertices.
  have hcover : Finset.range n ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := fun v hv => by
    have hadj := (hσ ⟨v, Finset.mem_range.1 hv⟩).1
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    simp only [List.mem_toFinset, List.mem_append, List.mem_map]
    exact hadj.2.imp (fun he => ⟨_, he, rfl⟩) fun he => ⟨_, he, rfl⟩
  have hn : n ≤ 2 * x.length := by
    have h₁ := (Finset.card_le_card hcover).trans (List.toFinset_card_le _)
    have h₂ : E.length ≤ x.length := decoded_snd_list_length_le hx
    simp only [Finset.card_range, List.length_append, List.length_map] at h₁
    omega
  -- Both lists have `n` entries, each below `n`.
  have hU := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    fun a ha => List.mem_range.1 ha
  have hS := bounded_nat_list_encode_length_le (List.ofFn fun v => (σ v : ℕ)) n (by simp)
    fun a ha => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.1 ha
      exact (σ v).2
  have hpair : (bitEncode (List.range n, List.ofFn fun v => (σ v : ℕ))).length =
      2 * (bitEncode (List.range n)).length + 1 +
        (bitEncode (List.ofFn fun v => (σ v : ℕ))).length := by
    change (delimit (bitEncode (List.range n)) ++
      bitEncode (List.ofFn fun v => (σ v : ℕ))).length = _
    rw [List.length_append, length_delimit]
  have hsq : n * (2 * n + 1) ≤ 2 * x.length * (4 * x.length + 1) :=
    Nat.mul_le_mul hn (by omega)
  rw [hpair]
  nlinarith

/-- **PARTITION INTO HAMILTONIAN SUBGRAPHS belongs to NP for undirected graphs and parts of size
at least 6.** A yes-instance has a polynomially bounded certificate checkable in polynomial time.
-/
public theorem partitionIntoHamiltonianSubgraphsUndirectedMinSix_mem_NP :
    partitionIntoHamiltonianSubgraphsUndirectedMinSixDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 24 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, ?_, fun x => ?_⟩
  · have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  · cases hx : bitDecode (α := PartitionIntoHamiltonianSubgraphsUndirectedMinSixInstance) x with
    | none => simp [partitionIntoHamiltonianSubgraphsUndirectedMinSixDec, hx, checkRaw]
    | some i =>
      simp only [partitionIntoHamiltonianSubgraphsUndirectedMinSixDec, hx, decide_eq_true_eq]
      constructor
      · rintro ⟨hwf, hf⟩
        obtain ⟨c, hc, hlen⟩ := exists_short_certificate hx hwf hf
        refine ⟨bitEncode c, by simpa using hlen, ?_⟩
        rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact hc
      · rintro ⟨w, -, hv⟩
        cases hw : bitDecode (α := List ℕ × List ℕ) w with
        | none => simp [checkRaw, hw] at hv
        | some c =>
          rw [checkRaw_eq hx hw] at hv
          exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedMinSix
