/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OddCycleTransversalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ODD CYCLE TRANSVERSAL belongs to NP

A certificate for an instance `(n, E, K)` is a raw bit string `delimit w₁ ++ w₂`. The part `w₁` is
a certificate of the GRAPH COLORING check `GraphColoring.Verification.gcCheck` for the instance
`(n, E, n)`, which some `w₁` passes exactly when `(n, E, K)` is well formed, since every graph on
`n` vertices is `n`-colorable. The part `w₂` encodes a pair `(S, T)` of lists of naturals: the
removed vertices `S`, and the vertices `T` on one side of a two-coloring of the remaining graph.
The check `octOk` asks that `S` has at most `K` entries and that every edge has an endpoint in `S`
or exactly one endpoint in `T`. Vertices are only compared, never enumerated, so the certificate
stays short when `n` and `K` are large.

* `octOk_sound`, `octOk_complete`: a passing pair gives at most `K` vertices whose removal leaves
  a bipartite graph, and a well-formed feasible instance passes a pair of lists of endpoints of
  its edges.
* `verify`: the verifier on bit strings, which reads the pair with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq`
  relates its raw check to `octOk`.
* `oddCycleTransversal_mem_NP`: ODD CYCLE TRANSVERSAL belongs to NP.

## Implementation notes

The transducer `coloringProbe`, from `(n, E, K)` to `(n, E, n)`, and the facts
`graphColoringDec_coloringProbe` and `wellFormed_of_gcCheck` check well-formedness, which compares
every two edges, with the GRAPH COLORING verifier instead of a new loop over pairs of edges. The
CUT COVER membership proof reaches the same verifier through a transducer of the same kind, and
membership proofs of other graph problems on this instance format can reuse this glue, so it can
be folded into one shared lemma.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The check of a pair `(S, T)` of lists of naturals against a decoded instance `(n, E, K)`: `S`
has at most `K` entries, and every edge of `E` has an endpoint in `S` or exactly one endpoint in
`T`. -/
private def octOk (i : OddCycleTransversalInstance) (S T : List ℕ) : Bool :=
  decide (S.length ≤ i.2.2) && i.2.1.all fun e =>
    decide (e.1 ∈ S) || decide (e.2 ∈ S) || (decide (e.1 ∈ T) != decide (e.2 ∈ T))

/-- **Soundness.** A passing pair `(S, T)` gives the vertices listed in `S`, at most `K` of them,
and the two-coloring of the remaining vertices by membership in `T`. -/
private theorem octOk_sound {i : OddCycleTransversalInstance} {S T : List ℕ}
    (h : octOk i S T = true) : OddCycleTransversalFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  simp only [octOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, decide_eq_decide] at h
  obtain ⟨hS, hE⟩ := h
  let D : Finset (Fin n) := Finset.univ.filter fun v => (v : ℕ) ∈ S
  have hD : D.card ≤ K := by
    calc D.card = (D.map Fin.valEmbedding).card := (Finset.card_map _).symm
      _ ≤ S.toFinset.card := Finset.card_le_card fun a ha => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      _ ≤ S.length := List.toFinset_card_le S
      _ ≤ K := hS
  refine ⟨D, hD, ⟨SimpleGraph.Coloring.mk
    (fun v => if ((v : Fin n) : ℕ) ∈ T then 1 else 0) fun {u v} huv => ?_⟩⟩
  have hu : ((u : Fin n) : ℕ) ∉ S := by simpa [D] using u.2
  have hv : ((v : Fin n) : ℕ) ∉ S := by simpa [D] using v.2
  change (u : Fin n) ≠ v ∧ ((((u : Fin n) : ℕ), ((v : Fin n) : ℕ)) ∈ E ∨
    (((v : Fin n) : ℕ), ((u : Fin n) : ℕ)) ∈ E) at huv
  have hT : ¬ ((((u : Fin n) : ℕ) ∈ T) ↔ (((v : Fin n) : ℕ) ∈ T)) := by
    rcases huv.2 with he | he
    · have := hE _ he
      simp only at this
      tauto
    · have := hE _ he
      simp only at this
      tauto
  by_cases h₁ : ((u : Fin n) : ℕ) ∈ T <;> by_cases h₂ : ((v : Fin n) : ℕ) ∈ T <;> simp_all

/-- **Completeness.** A well-formed feasible instance passes the pair of the endpoints in a set
of at most `K` removed vertices and the endpoints on one side of a two-coloring of the remaining
graph; both lists have at most `2 |E|` entries, each below `n`. -/
private theorem octOk_complete {i : OddCycleTransversalInstance} (hw : WellFormed i)
    (hf : OddCycleTransversalFeasible i) :
    ∃ S T : List ℕ, octOk i S T = true ∧ S.length ≤ 2 * i.2.1.length ∧
      T.length ≤ 2 * i.2.1.length ∧ (∀ v ∈ S, v < i.1) ∧ ∀ v ∈ T, v < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨D, hD, ⟨c⟩⟩ := hf
  obtain ⟨-, hE⟩ := hw
  let ends : List ℕ := E.flatMap fun e => [e.1, e.2]
  have hends : ∀ v ∈ ends, v < n := by
    intro v hv
    simp only [ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨e, he, rfl | rfl⟩ := hv
    · exact (hE e he).1
    · exact (hE e he).2.1
  have hlen : ends.length = 2 * E.length := by
    simp [ends, List.length_flatMap, Nat.mul_comm]
  -- The side of a vertex in the two-coloring `c` of the vertices outside `D`, and `0` elsewhere.
  let col : ℕ → Fin 2 := fun v =>
    if h : v < n then
      if h' : (⟨v, h⟩ : Fin n) ∈ D then 0 else c ⟨⟨v, h⟩, by simpa using h'⟩
    else 0
  let S : List ℕ := (D.toList.map Fin.val).filter (· ∈ ends)
  let T : List ℕ := ends.filter fun v => col v = 1
  have hSn : ∀ v ∈ S, v < n := by
    intro v hv
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
    exact d.isLt
  have hSe : S ⊆ ends := fun v hv => by simpa using (List.mem_filter.mp hv).2
  have hSnd : S.Nodup :=
    (List.Nodup.map Fin.val_injective (Finset.nodup_toList D)).filter _
  refine ⟨S, T, ?_, hlen ▸ (List.subperm_of_subset hSnd hSe).length_le,
    hlen ▸ List.length_filter_le _ _, hSn,
    fun v hv => hends v (List.mem_filter.mp hv).1⟩
  simp only [octOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, decide_eq_decide]
  refine ⟨(List.length_filter_le _ _).trans (by simpa using hD), fun e he => ?_⟩
  obtain ⟨h₁, h₂, hne, -⟩ := hE e he
  have he₁ : e.1 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
  have he₂ : e.2 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
  by_cases hu : (⟨e.1, h₁⟩ : Fin n) ∈ D
  · refine Or.inl (Or.inl (List.mem_filter.mpr ⟨?_, by simpa using he₁⟩))
    exact List.mem_map.mpr ⟨⟨e.1, h₁⟩, Finset.mem_toList.mpr hu, rfl⟩
  by_cases hv : (⟨e.2, h₂⟩ : Fin n) ∈ D
  · refine Or.inl (Or.inr (List.mem_filter.mpr ⟨?_, by simpa using he₂⟩))
    exact List.mem_map.mpr ⟨⟨e.2, h₂⟩, Finset.mem_toList.mpr hv, rfl⟩
  refine Or.inr fun hT => ?_
  have hadj : ((Graph (n, E, K)).induce (↑Dᶜ : Set (Fin n))).Adj
      ⟨⟨e.1, h₁⟩, by simpa using hu⟩ ⟨⟨e.2, h₂⟩, by simpa using hv⟩ := by
    change (⟨e.1, h₁⟩ : Fin n) ≠ ⟨e.2, h₂⟩ ∧ ((e.1, e.2) ∈ E ∨ (e.2, e.1) ∈ E)
    exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
  have hc₁ : col e.1 = c ⟨⟨e.1, h₁⟩, by simpa using hu⟩ := by simp [col, h₁, hu]
  have hc₂ : col e.2 = c ⟨⟨e.2, h₂⟩, by simpa using hv⟩ := by simp [col, h₂, hv]
  have hT' : col e.1 = 1 ↔ col e.2 = 1 := by simpa [T, he₁, he₂] using hT
  apply c.valid hadj
  rw [← hc₁, ← hc₂]
  revert hT'
  generalize col e.1 = a
  generalize col e.2 = b
  intro hab
  fin_cases a <;> fin_cases b <;> simp_all

/-! ### The check on raw bit strings -/

/-- Two binary naturals `a` and `b` are equal, read on `delimit a ++ b`. -/
private def natEqRaw (a b : List Bool) : Bool :=
  decide (decodeNat a = decodeNat b)

/-- An edge `e` has an endpoint in `S` or exactly one endpoint in `T`, read on
`delimit (delimit S ++ T) ++ e`. -/
private def edgeOkRaw (c e : List Bool) : Bool :=
  anyF natEqRaw (firstFrame e) (firstFrame c) || anyF natEqRaw (afterFrame e) (firstFrame c) ||
    (anyF natEqRaw (firstFrame e) (afterFrame c) != anyF natEqRaw (afterFrame e) (afterFrame c))

/-- The check on a raw instance `x` and a raw pair `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !frameLt (afterFrame (afterFrame x)) (firstFrame w) &&
    allF edgeOkRaw w (firstFrame (afterFrame x))

private theorem anyF_natEqRaw_eq {u L : List Bool} {v : ℕ} {Ls : List ℕ}
    (hu : bitDecode (α := ℕ) u = some v) (hL : bitDecode (α := List ℕ) L = some Ls) :
    anyF natEqRaw u L = decide (v ∈ Ls) := by
  rw [anyF_decode (Q := fun a => decide (v = a)) hL fun b a hb => by
    simp only [natEqRaw, Option.some.inj hu, Option.some.inj hb]]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true]

/-- On a decoded instance and pair, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : OddCycleTransversalInstance} {S T : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (S, T)) :
    checkRaw x w = octOk i S T := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hS, hT⟩ := decode_pair_fields hw
  simp only [checkRaw, octOk, frameLt_decode hS, Option.some.inj hK]
  rw [allF_decode (Q := fun e => decide (e.1 ∈ S) || decide (e.2 ∈ S) ||
    (decide (e.1 ∈ T) != decide (e.2 ∈ T))) hE fun b e hb => by
      obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
      simp only [edgeOkRaw, anyF_natEqRaw_eq hb₁ hS, anyF_natEqRaw_eq hb₂ hS,
        anyF_natEqRaw_eq hb₁ hT, anyF_natEqRaw_eq hb₂ hT]]
  congr 1
  rw [Bool.eq_iff_iff]
  simp

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEq : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) := polyNatEq hF hA
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyAnyF hEq (hA.comp hF) (hF.comp hF))
        (polyAnyF hEq (hA.comp hA) (hF.comp hF)))
      (combine (fun a b => a != b) (polyAnyF hEq (hA.comp hF) (hF.comp hA))
        (polyAnyF hEq (hA.comp hA) (hF.comp hA)))
  exact combine Bool.and (polyNotB (polyFrameLt ((hX.comp hA).comp hA) (hW.comp hF)))
    (polyAllF hEdge hW ((hX.comp hA).comp hF))

/-! ### Well-formedness through the GRAPH COLORING check -/

-- The glue to the GRAPH COLORING verifier: the transducer to `(n, E, n)` and the two facts that
-- read its answer as well-formedness. Membership proofs of other graph problems on this instance
-- format can reuse the same glue, so it can be folded into one shared lemma.

/-- The transducer that sends a raw instance `delimit n ++ delimit E ++ K` to
`delimit n ++ delimit E ++ n`, the raw GRAPH COLORING instance `(n, E, n)`. -/
private def coloringProbe (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem polyColoringProbe : IsPolyTime coloringProbe :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

private theorem length_coloringProbe_le (x : List Bool) :
    (coloringProbe x).length ≤ 2 * x.length + 2 := by
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  simp only [coloringProbe, List.length_append, length_delimit]
  omega

private theorem decode_coloringProbe {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := OddCycleTransversalInstance) x = some (n, E, K)) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (coloringProbe x) = some (n, E, n) := by
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx₁
  -- A delimited field and the bits after it that both decode make a decoded pair.
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {p r : List Bool} {a : α}
      {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
      bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
    have hs : (bitDecode (α := α × β) (delimit p ++ r)).isSome := by
      rw [decode_pair_isSome, undelimit_delimit, firstFrame_delimit, afterFrame_delimit, hp, hr]
      rfl
    obtain ⟨⟨a', b'⟩, h⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    rw [firstFrame_delimit, hp] at h₁
    rw [afterFrame_delimit, hr] at h₂
    rw [h, Option.some.inj h₁, Option.some.inj h₂]
  exact pair hn (pair hE hn)

/-- GRAPH COLORING accepts `coloringProbe x` exactly when `x` decodes as a well-formed instance:
every graph on `n` vertices is `n`-colorable. -/
private theorem graphColoringDec_coloringProbe {x : List Bool} {i : OddCycleTransversalInstance}
    (hx : bitDecode x = some i) :
    GraphColoring.graphColoringDec (coloringProbe x) = true ↔ WellFormed i := by
  classical
  obtain ⟨n, E, K⟩ := i
  have hc : (GraphColoring.Graph (n, E, n)).Colorable n := by
    simpa using (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  simp only [GraphColoring.graphColoringDec, decode_coloringProbe hx]
  exact ⟨fun h => (of_decide_eq_true h).1, fun h => decide_eq_true ⟨h, hc⟩⟩

/-- A raw certificate that passes the GRAPH COLORING check of `coloringProbe x` makes the instance
that `x` decodes as well formed. -/
private theorem wellFormed_of_gcCheck {x w : List Bool} {i : OddCycleTransversalInstance}
    (hx : bitDecode x = some i)
    (h : GraphColoring.Verification.gcCheck (coloringProbe x) w = true) : WellFormed i := by
  obtain ⟨n, E, K⟩ := i
  unfold GraphColoring.Verification.gcCheck at h
  rw [decode_coloringProbe hx] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none => simp [hw] at h
  | some cs =>
    simp only [hw] at h
    exact (GraphColoring.Verification.sound h).1

/-! ### The verifier -/

/-- **The verifier.** A raw certificate `delimit w₁ ++ w₂` passes on `x` when `x` decodes as an
instance, `w₂` decodes as a pair of lists of naturals, `w₁` passes the GRAPH COLORING check of
`coloringProbe x`, and the raw check passes on `x` and `w₂`. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := OddCycleTransversalInstance) q.1).isSome &&
    (bitDecode (α := List ℕ × List ℕ) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (coloringProbe q.1) (firstFrame q.2) &&
    checkRaw q.1 (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable OddCycleTransversalInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable (List ℕ × List ℕ) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_nat)
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (hX.comp polyColoringProbe) (hW.comp polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    (hcert _ (hW.comp polyAfterFrame))) hgc) (polyCheckRaw hX (hW.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Membership in NP -/

-- The value of a binary natural, canonical or not, has at most one bit more than its payload.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **ODD CYCLE TRANSVERSAL belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem oddCycleTransversal_mem_NP :
    oddCycleTransversalDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := OddCycleTransversalInstance) x with
  | none => simp [oddCycleTransversalDec, hx, verify]
  | some i =>
    simp only [oddCycleTransversalDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hgc := (graphColoringDec_coloringProbe hx).mpr hw
      obtain ⟨w₁, hw₁, hc₁⟩ := (GraphColoring.Verification.graphColoringDec_iff _).mp hgc
      obtain ⟨S, T, hok, hS, hT, hSn, hTn⟩ := octOk_complete hw hf
      have hd : bitDecode (α := List ℕ × List ℕ) (bitEncode (S, T)) = some (S, T) :=
        bitDecode_bitEncode _
      refine ⟨delimit w₁ ++ bitEncode (S, T), ?_, ?_⟩
      · obtain ⟨n, E, K⟩ := i
        obtain ⟨hn, -⟩ := decode_pair_fields hx
        have hEL : E.length ≤ x.length :=
          Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
        have hB : n.size ≤ x.length + 1 := by
          have h₁ := size_decodeNat_le (firstFrame x)
          have h₂ := length_frames x
          rw [Option.some.inj hn] at h₁
          omega
        have hS' := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le S
          (x.length + 1) fun v hv => (Nat.size_le_size (hSn v hv).le).trans hB
        have hT' := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le T
          (x.length + 1) fun v hv => (Nat.size_le_size (hTn v hv).le).trans hB
        rw [GraphColoring.Verification.eval_witnessBound] at hw₁
        have hp := length_coloringProbe_le x
        have hlen : (delimit w₁ ++ bitEncode (S, T)).length =
            2 * w₁.length + 1 + (2 * (bitEncode S).length + 1 + (bitEncode T).length) := by
          change (delimit w₁ ++ (delimit (bitEncode S) ++ bitEncode T)).length = _
          simp only [List.length_append, length_delimit]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        rw [hlen]
        have h₁ : S.length * (2 * (x.length + 1) + 1) ≤ 2 * x.length * (2 * x.length + 3) :=
          Nat.mul_le_mul (by simp only at hS; omega) (by omega)
        have h₂ : T.length * (2 * (x.length + 1) + 1) ≤ 2 * x.length * (2 * x.length + 3) :=
          Nat.mul_le_mul (by simp only at hT; omega) (by omega)
        have h₃ : ((coloringProbe x).length + 1) ^ 2 ≤ (2 * x.length + 3) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        nlinarith
      · simp [verify, hx, hd, hc₁, checkRaw_eq hx hd, hok]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨-, hd⟩, hgc⟩, hc⟩ := hv
      obtain ⟨⟨S, T⟩, hST⟩ := Option.isSome_iff_exists.mp hd
      exact ⟨wellFormed_of_gcCheck hx hgc, octOk_sound ((checkRaw_eq hx hST).symm.trans hc)⟩

end MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal
