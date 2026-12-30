/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourDefs
import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourMemNP
import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.Preimage
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# CONNECTED VERTEX COVER on planar graphs of maximum degree 4 belongs to NP

`connectedVertexCoverPlanarMaxDegreeFour_mem_NP` puts CONNECTED VERTEX COVER in
`Cslib.Complexity.NP` for planar graphs in which every vertex has degree at most `4`, with a bound
`K` such that `0 < K ≤ |V|`. The problem and its sources are recorded in
`CSLibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourDefs`.

A certificate has two parts. The first is a root and a list of at most `K` vertices with ranks. The
listed vertices include the root and an end of every edge, and each of them other than the root is
joined to one of smaller rank (`check`). The number of vertices of the graph is written in binary
and may be exponential in the length of the input, so vertices are compared but never enumerated.
The second part certifies that the edge list is that of a planar simple graph with degrees at most
`4`: it is a certificate for CHROMATIC NUMBER on such graphs, with as many colors as there are
vertices (`query`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFour

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open ChromaticNumberPlanarMaxDegreeFour (chromaticNumberPlanarMaxDegreeFourDec
  chromaticNumberPlanarMaxDegreeFour_mem_NP)
open MinimumCycleBasisSpanningTree (bounded_verifier)

private abbrev Instance := ConnectedVertexCoverPlanarMaxDegreeFourInstance

-- A root and a list of vertices, each with a rank.
private abbrev Certificate := ℕ × List (ℕ × ℕ)

/-! ### The connected vertex cover -/

-- The check of the first part of a certificate: `0 < K ≤ n`, and `R` has at most `K` entries. Its
-- vertices are below `n` and include the root `r` and an end of every edge, and each of them other
-- than `r` is joined to one of smaller rank.
private def check : Instance → Certificate → Prop
  | (n, E, K), (r, R) =>
    (0 < K ∧ K ≤ n ∧ R.length ≤ K) ∧ (∃ t ∈ R, t.1 = r) ∧
      (∀ e ∈ E, ∃ t ∈ R, t.1 = e.1 ∨ t.1 = e.2) ∧
      ∀ t ∈ R, t.1 < n ∧ (t.1 = r ∨ ∃ u ∈ R, u.2 < t.2 ∧
        ∃ e ∈ E, (e.1 = t.1 ∧ e.2 = u.1) ∨ (e.1 = u.1 ∧ e.2 = t.1))

private theorem test_check : Test fun q : Instance × Certificate => check q.1 q.2 := by
  have i : Readable fun q : Instance × Certificate => q.1 := Readable.input.fst
  have c : Readable fun q : Instance × Certificate => q.2 := Readable.input.snd
  have last {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
      Readable fun q : α × β => q.2 := Readable.input.snd
  refine ((Test.lt (.const 0) i.snd.snd).and
    ((Test.le i.snd.snd i.fst).and (Test.le c.snd.len i.snd.snd))).and
    ((Test.ex c.snd (Test.eq last.fst c.fst.lift)).and ((Test.all i.snd.fst ?_).and
      (Test.all c.snd ((Test.lt last.fst i.fst.lift).and ((Test.eq last.fst c.fst.lift).or ?_)))))
  · exact Test.ex c.snd.lift ((Test.eq last.fst last.lift.fst).or (Test.eq last.fst last.lift.snd))
  · exact Test.ex c.snd.lift ((Test.lt last.snd last.lift.snd).and (Test.ex i.snd.fst.lift.lift
      (((Test.eq last.fst last.lift.lift.fst).and (Test.eq last.snd last.lift.fst)).or
        ((Test.eq last.fst last.lift.fst).and (Test.eq last.snd last.lift.lift.fst)))))

private theorem graph_adj_iff {i : Instance} (hi : WellFormed i) {u v : Fin i.1} :
    (Graph i).Adj u v ↔ ∃ e ∈ i.2.1, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
  refine (SimpleGraph.fromRel_adj _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨-, h | h⟩
    exacts [⟨_, h, .inl ⟨rfl, rfl⟩⟩, ⟨_, h, .inr ⟨rfl, rfl⟩⟩]
  · rintro ⟨⟨a, b⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨fun h => (hi.1.2 _ he).2.2.1 (congrArg Fin.val h), .inl he⟩,
      ⟨fun h => (hi.1.2 _ he).2.2.1 (congrArg Fin.val h).symm, .inr he⟩]

private theorem check_sound {i : Instance} {c : Certificate} (hi : WellFormed i) (h : check i c) :
    ConnectedVertexCoverPlanarMaxDegreeFourFeasible i := by
  obtain ⟨r, R⟩ := c
  obtain ⟨⟨-, -, hlen⟩, ⟨t₀, ht₀, rfl⟩, hcov, hrank⟩ := h
  let s : Finset (Fin i.1) := Finset.univ.filter fun v => v.val ∈ R.map Prod.fst
  have mem (v : Fin i.1) : v ∈ s ↔ ∃ t ∈ R, t.1 = v.val := by simp [s]
  refine ⟨s, ?_, fun u v huv => ?_, ?_⟩
  · have hs : s.card ≤ (R.map Prod.fst).toFinset.card :=
      Finset.card_le_card_of_injOn Fin.val (fun v hv => by simpa [s] using hv)
        Fin.val_injective.injOn
    exact (hs.trans (List.toFinset_card_le _)).trans (by simpa using hlen)
  · obtain ⟨e, he, h⟩ := (graph_adj_iff hi).mp huv
    obtain ⟨t, ht, h'⟩ := hcov e he
    simp only [Finset.mem_coe, mem]
    grind
  · let G := (Graph i).induce (s : Set (Fin i.1))
    let vertex (t) (ht : t ∈ R) : s := ⟨⟨t.1, (hrank t ht).1⟩, (mem _).mpr ⟨t, ht, rfl⟩⟩
    have reach (d : ℕ) : ∀ t ht, t.2 = d → G.Reachable (vertex t₀ ht₀) (vertex t ht) := by
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        rintro t ht rfl
        rcases (hrank t ht).2 with h | ⟨u, hu, hlt, h⟩
        · rw [show vertex t ht = vertex t₀ ht₀ from Subtype.ext (Fin.ext h)]
        · have hadj : G.Adj (vertex t ht) (vertex u hu) := (graph_adj_iff hi).mpr h
          exact (ih _ hlt u hu rfl).trans hadj.symm.reachable
    refine G.connected_iff_exists_forall_reachable.mpr ⟨vertex t₀ ht₀, fun v => ?_⟩
    obtain ⟨t, ht, h⟩ := (mem v).mp v.2
    exact (show vertex t ht = v from Subtype.ext (Fin.ext h)) ▸ reach _ t ht rfl

-- A yes-instance of length `n` has a first part of at most this length that passes the check
-- (`check_complete`). The bound is stated in a semiring so that it can be read as a polynomial in
-- `n`.
private def certSize {R : Type} [Semiring R] (n : R) : R :=
  pairSize (n + 1) (listSize (2 * n + 1) (pairSize (n + 1) (n + 1)))

private theorem check_complete {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (hi : WellFormed i) (h : ConnectedVertexCoverPlanarMaxDegreeFourFeasible i) :
    ∃ c : Certificate, check i c ∧ (bitEncode c).length ≤ certSize x.length := by
  obtain ⟨s, hs, hcov, hconn⟩ := h
  obtain ⟨r⟩ := hconn.nonempty
  -- the rank of a vertex is its distance from the root
  let row (v : s) := (v.val.val, ((Graph i).induce (s : Set (Fin i.1))).dist r v)
  let R := s.attach.toList.map row
  have mem (v : s) : row v ∈ R := List.mem_map_of_mem (by simp)
  have rank (v : s) : v = r ∨ ∃ u, (row u).2 < (row v).2 ∧
      ∃ e ∈ i.2.1, (e.1 = v.val.val ∧ e.2 = u.val.val) ∨ (e.1 = u.val.val ∧ e.2 = v.val.val) := by
    refine or_iff_not_imp_left.mpr fun hv => ?_
    obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent hconn hv
    exact ⟨u, Nat.lt_of_succ_le hd.le, (graph_adj_iff hi).mp hu⟩
  refine ⟨(r.val.val, R), ⟨⟨hi.2.2.2.1, hi.2.2.2.2, by simpa [R] using hs⟩, ⟨_, mem r, rfl⟩,
    fun e he => ?_, fun t ht => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := hi.1.2 e he
    rcases hcov ((graph_adj_iff hi).mpr ⟨e, he, .inl ⟨rfl, rfl⟩⟩ : (Graph i).Adj ⟨_, h₁⟩ ⟨_, h₂⟩)
      with h | h
    exacts [⟨_, mem ⟨_, h⟩, .inl rfl⟩, ⟨_, mem ⟨_, h⟩, .inr rfl⟩]
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨v.val.isLt, (rank v).imp (by rintro rfl; rfl) fun ⟨u, h⟩ => ⟨_, mem u, h⟩⟩
  · -- every listed vertex other than the root lies on an edge
    have hR : R.length ≤ 2 * x.length + 1 := calc
      R.length = s.card := by simp [R]
      _ ≤ (r.val.val :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd)).toFinset.card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun v hv => ?_) Fin.val_injective.injOn
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_map]
        exact (rank ⟨v, hv⟩).imp (congrArg fun w : s => w.val.val) fun ⟨_, _, e, he, h⟩ =>
          h.imp (fun h => ⟨e, he, h.1⟩) fun h => ⟨e, he, h.2⟩
      _ ≤ 2 * i.2.1.length + 1 := (List.toFinset_card_le _).trans (by simp [two_mul])
      _ ≤ _ := by gcongr; exact decoded_middle_list_length_le hx
    have bits {a : ℕ} (ha : a ≤ i.1) : (bitEncode a).length ≤ x.length + 1 := by
      have h := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
      rw [Option.some.inj (decode_pair_fields hx).1] at h
      have := length_frames x
      have := Nat.size_le_size ha
      rw [BinaryNatEncoding.length_bitEncode]
      omega
    refine pair_bound (bits r.val.isLt.le) (list_bound hR fun t ht => ?_)
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
    obtain ⟨p, hp, hd⟩ := hconn.exists_path_of_dist r v
    exact pair_bound (bits v.val.isLt.le) (bits (hd.ge.trans (hp.length_lt.le.trans
      (by simpa using hs.trans hi.2.2.2.2))))

/-! ### Planarity and degrees -/

-- An input that decodes to `(n, E, n)`, for an input that decodes to `(n, E, K)`.
private def query (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem poly_query : IsPolyTime query :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

-- An instance `(n, E, K)` is well formed exactly when `0 < K ≤ n` and `(n, E, n)` is a yes-instance
-- of CHROMATIC NUMBER on planar graphs of maximum degree 4.
private theorem wellFormed_iff {x : List Bool} {i : Instance} (hx : bitDecode x = some i) :
    WellFormed i ↔
      chromaticNumberPlanarMaxDegreeFourDec (query x) = true ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  have hq : bitDecode (α := Instance) (query x) = some (n, E, n) := by
    simp [query, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hn,
      (decode_pair_fields hr).1]
  have hc : (Graph (n, E, n)).Colorable n := by
    simpa using (Graph (n, E, n)).colorable_of_fintype
  simp only [chromaticNumberPlanarMaxDegreeFourDec, hq, decide_eq_true_eq]
  constructor
  · rintro ⟨hE, hp, hd, hK, hKn⟩
    exact ⟨⟨⟨hE, hK.trans_le hKn, le_rfl, hp, hd⟩, hc⟩, hK, hKn⟩
  · rintro ⟨⟨⟨hE, -, -, hp, hd⟩, -⟩, hK⟩
    exact ⟨hE, hp, hd, hK⟩

/-- **CONNECTED VERTEX COVER on planar graphs of maximum degree 4 belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem connectedVertexCoverPlanarMaxDegreeFour_mem_NP :
    connectedVertexCoverPlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP := by
  have hl := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  obtain ⟨U, hU, hUi⟩ := test_check.verifier
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl polyDecodable_nat))
    (polyDecodable_prod polyDecodable_nat hl)
  obtain ⟨q, V, hV, hVs, hVc⟩ := bounded_verifier
    (comp_mem_NP chromaticNumberPlanarMaxDegreeFour_mem_NP poly_query)
  have part {f : List Bool → List Bool} (hf : IsPolyTime f) :
      IsPolyTime fun z : List Bool × List Bool => (z.1, f z.2) :=
    (isPolyTime_swap.comp hf.map_fst).comp isPolyTime_swap
  -- a certificate is a frame with the first part, followed by the second part
  refine ⟨2 * certSize Polynomial.X + 1 + q,
    fun z => U (z.1, firstFrame z.2) && V (z.1, afterFrame z.2), StreamScan.polyCombinePair
      ((part polyFirstFrame).comp hU) ((part polyAfterFrame).comp hV), fun x => ?_⟩
  simp only [Bool.and_eq_true, hUi]
  cases hx : bitDecode (α := Instance) x with
  | none => simp [connectedVertexCoverPlanarMaxDegreeFourDec, hx]
  | some i =>
    simp only [connectedVertexCoverPlanarMaxDegreeFourDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hx hi hf
      obtain ⟨w, hw, hVw⟩ := hVc x ((wellFormed_iff hx).mp hi).1
      refine ⟨delimit (bitEncode c) ++ w, ?_, ⟨i, c, rfl, by simp, hc⟩, by simpa using hVw⟩
      simp [certSize, pairSize, listSize] at hlen ⊢
      omega
    · rintro ⟨w, -, ⟨_, c, ⟨rfl⟩, -, hc⟩, hw⟩
      have hi := (wellFormed_iff hx).mpr ⟨hVs _ _ hw, hc.1.1, hc.1.2.1⟩
      exact ⟨hi, check_sound hi hc⟩

end MetaMathlibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFour
