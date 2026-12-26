/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedDefs
import Cslib.Foundations.Data.Polynomial.Monotone
import CSLibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsMemNP
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnectedMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Flatten

/-!
# HAMILTONIAN CIRCUIT on locally connected graphs belongs to NP

The certificate records the index of a closing edge, a Hamiltonian path between its endpoints,
and a certificate for partition into at most `n` cliques on the same locally connected graph.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)
open HamiltonianPathBetweenTwoPoints (HamiltonianPathBetweenTwoPointsInstance
  HamiltonianPathBetweenTwoPointsFeasible hamiltonianPathBetweenTwoPointsDec)
open PartitionIntoCliques (PartitionIntoCliquesInstance)
open PartitionIntoCliquesLocallyConnected (partitionIntoCliquesLocallyConnectedDec)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

private def pathInput (x j : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ frameAt j (afterFrame x))

-- The last field in the locally connected clique problem is the bound on the number of cliques.
private def cliqueInput (x : Bits) : Bits :=
  MaximumLeafSpanningTree.gcInst (firstFrame x) (afterFrame x)

private def boundedCheck (bound : ℕ → ℕ) (V : Bits × Bits → Bool) (x w : Bits) : Bool :=
  decide (w.length ≤ bound x.length) && V (x, w)

private def verify (p q : ℕ → ℕ) (P Q : Bits × Bits → Bool) (s : Bits × Bits) : Bool :=
  let (x, w) := s
  let j := firstFrame w
  (bitDecode (α := HamiltonianCycleUndirectedInstance) x).isSome &&
    decide (decodeNat (encodeNat 2) < decodeNat (firstFrame x)) && frameLt j (afterFrame x) &&
    boundedCheck p P (pathInput x j) (firstFrame (afterFrame w)) &&
    boundedCheck q Q (cliqueInput x) (afterFrame (afterFrame w))

private theorem polyBoundedCheck {F G : Bits → Bits} {V : Bits × Bits → Bool}
    (p : Polynomial ℕ) (hF : IsPolyTime F) (hG : IsPolyTime G) (hV : IsPolyTime V) :
    IsPolyTime fun s => boundedCheck p.eval V (F s) (G s) := by
  have h := (polyPair (hF.comp (polySize p)) hG).comp polyLengthLe
  have h' : IsPolyTime fun s => decide ((G s).length ≤ p.eval (F s).length) := by
    simpa only [Function.comp_def, List.length_replicate] using h
  exact combine Bool.and h' ((polyPair hF hG).comp hV)

private theorem polyVerify {p q : Polynomial ℕ} {P Q : Bits × Bits → Bool}
    (hP : IsPolyTime P) (hQ : IsPolyTime Q) : IsPolyTime (verify p.eval q.eval P Q) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have n := x.comp polyFirstFrame
  have es := x.comp polyAfterFrame
  have j := w.comp polyFirstFrame
  have rest := w.comp polyAfterFrame
  have hd : PolyDecodable HamiltonianCycleUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hp := polyBoundedCheck p (polyPack n (polyPack es (polyFrameAt j es)))
    (rest.comp polyFirstFrame) hP
  have hc := polyAppend (polyAppend (n.comp polyDelimit) (es.comp polyDelimit)) n
  have hq := polyBoundedCheck q hc (rest.comp polyAfterFrame) hQ
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hd _ x)
    (polyNatLt (polyConst (encodeNat 2)) n)) (polyFrameLt j es)) hp
  refine polyFromRaw (combine Bool.and h hq) fun ⟨a, b⟩ => ?_
  have hab : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [hab, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, pathInput, cliqueInput, MaximumLeafSpanningTree.gcInst]

private theorem decodePack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {u v : Bits} {a : α} {b : β} (hu : bitDecode u = some a) (hv : bitDecode v = some b) :
    bitDecode (delimit u ++ v) = some (a, b) := by
  simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hu, hv, Option.map_some]

private theorem pathInput_decode {x j : Bits} {n : ℕ} {es : Edges}
    (hx : bitDecode x = some (n, es)) (hj : decodeNat j < es.length) :
    bitDecode (α := HamiltonianPathBetweenTwoPointsInstance) (pathInput x j) =
      some (n, es, es[decodeNat j]'hj) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  exact decodePack hn (decodePack he (frameAt_decode he hj))

private theorem cliqueInput_decode {x : Bits} {n : ℕ} {es : Edges}
    (hx : bitDecode x = some (n, es)) :
    bitDecode (α := PartitionIntoCliquesInstance) (cliqueInput x) = some (n, es, n) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  rw [cliqueInput, MaximumLeafSpanningTree.gcInst, List.append_assoc]
  exact decodePack hn (decodePack he hn)

private theorem cliqueInput_accepts {x : Bits} {n : ℕ} {es : Edges}
    (hx : bitDecode x = some (n, es)) :
    partitionIntoCliquesLocallyConnectedDec (cliqueInput x) = true ↔ WellFormed (n, es) := by
  simp only [partitionIntoCliquesLocallyConnectedDec, cliqueInput_decode hx, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨he, hn, -⟩, hl⟩, -⟩
    exact ⟨⟨hn, he⟩, hl⟩
  · rintro ⟨⟨hn, he⟩, hl⟩
    refine ⟨⟨⟨he, hn, le_rfl⟩, hl⟩, n, le_rfl, id, ?_⟩
    intro j a ha b hb hab
    exact (hab (ha.trans hb.symm)).elim

private theorem pathInput_accepts {x j : Bits} {n : ℕ} {es : Edges}
    (hx : bitDecode x = some (n, es)) (hj : decodeNat j < es.length) :
    hamiltonianPathBetweenTwoPointsDec (pathInput x j) = true ↔
      HamiltonianPathBetweenTwoPoints.WellFormed (n, es, es[decodeNat j]'hj) ∧
        HamiltonianPathBetweenTwoPointsFeasible (n, es, es[decodeNat j]'hj) := by
  simp only [hamiltonianPathBetweenTwoPointsDec, pathInput_decode hx hj, decide_eq_true_eq]

private theorem hasClosingPath {n : ℕ} {es : Edges}
    (hf : HamiltonianCycleUndirectedFeasible (n, es)) :
    ∃ j, ∃ hj : j < es.length, HamiltonianPathBetweenTwoPointsFeasible (n, es, es[j]'hj) := by
  have hn : 3 ≤ n := hf.1
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨u, v, p, ha, hp, -⟩ := SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.mp hf.2
  change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at ha
  rcases ha.2 with he | he
  · obtain ⟨j, hj, h⟩ := List.getElem_of_mem he
    exact ⟨j, hj, h ▸ ⟨u.isLt, v.isLt, p, hp⟩⟩
  · obtain ⟨j, hj, h⟩ := List.getElem_of_mem he
    exact ⟨j, hj, h ▸ ⟨v.isLt, u.isLt, p.reverse, hp.reverse⟩⟩

private theorem closesCircuit {n : ℕ} {es : Edges} {a b : ℕ} (hn : 3 ≤ n)
    (he : (a, b) ∈ es) (hne : a ≠ b)
    (hp : HamiltonianPathBetweenTwoPointsFeasible (n, es, a, b)) :
    HamiltonianCycleUndirectedFeasible (n, es) := by
  obtain ⟨ha, hb, p, h⟩ := hp
  have adj : (Graph (n, es)).Adj (⟨a, ha⟩ : Fin n) ⟨b, hb⟩ :=
    ⟨fun e => hne (congrArg Fin.val e), Or.inl he⟩
  refine ⟨hn, h.isHamiltonian_of_adj adj ?_⟩
  have hl := h.length_eq
  rw [Fintype.card_fin] at hl
  omega

private theorem pathInput_length {x j : Bits} {n : ℕ} {es : Edges}
    (hx : bitDecode x = some (n, es)) (hj : decodeNat j < es.length) :
    (pathInput x j).length ≤ 3 * x.length + 2 := by
  obtain ⟨_, he⟩ := decode_pair_fields hx
  change (undelimitBlocks (afterFrame x)).bind (List.mapM bitDecode) = some es at he
  obtain ⟨bs, hb, hmap⟩ := Option.bind_eq_some_iff.mp he
  have hj' : decodeNat j < bs.length := by
    rw [← length_eq_of_mapM_eq_some bitDecode hmap]
    exact hj
  have hsub : List.Sublist [delimit (bs[decodeNat j]'hj')] (bs.map delimit) :=
    List.singleton_sublist.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hj', rfl⟩)
  have ht := hsub.flatten.length_le
  rw [← blocks_decode_sound hb] at ht
  simp only [List.flatten_singleton, length_delimit] at ht
  have h := length_frames x
  simp only [pathInput, frameAt, hb, List.getD_eq_getElem _ _ hj', List.length_append,
    length_delimit]
  omega

private theorem cliqueInput_length (x : Bits) : (cliqueInput x).length ≤ 3 * x.length + 2 := by
  have h := length_frames x
  simp only [cliqueInput, MaximumLeafSpanningTree.gcInst, List.length_append, length_delimit]
  omega

/-- **HAMILTONIAN CIRCUIT on locally connected graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitLocallyConnected_mem_NP :
    hamiltonianCircuitLocallyConnectedDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, P, hp, hP⟩ := HamiltonianPathBetweenTwoPoints.hamiltonianPathBetweenTwoPoints_mem_NP
  obtain ⟨q, Q, hq, hQ⟩ :=
    PartitionIntoCliquesLocallyConnected.partitionIntoCliquesLocallyConnected_mem_NP
  let L : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 2
  refine ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + Polynomial.C 2 * p.comp L + q.comp L,
    verify p.eval q.eval P Q, polyVerify hp hq, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [hamiltonianCircuitLocallyConnectedDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    obtain ⟨hn, he⟩ := decode_pair_fields hx
    simp only [hamiltonianCircuitLocallyConnectedDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨j, hj, hjpath⟩ := hasClosingPath hf
      let J := encodeNat j
      have hJ : decodeNat J = j := by simp [J]
      have hidx : decodeNat J < es.length := hJ ▸ hj
      have hex := hw.1.2.2 _ (List.getElem_mem hj)
      have hpath := (pathInput_accepts hx hidx).mpr
        (show HamiltonianPathBetweenTwoPoints.WellFormed (n, es, es[decodeNat J]'hidx) ∧
            HamiltonianPathBetweenTwoPointsFeasible (n, es, es[decodeNat J]'hidx) from by
          simpa only [hJ] using And.intro ⟨hw.1, hex.1, hex.2.1⟩ hjpath)
      obtain ⟨a, ha, hVa⟩ := (hP _).mp hpath
      obtain ⟨b, hb, hVb⟩ := (hQ _).mp ((cliqueInput_accepts hx).mpr hw)
      refine ⟨delimit J ++ (delimit a ++ b), ?_, ?_⟩
      · have hJL : J.length ≤ x.length := by
          change (encodeNat j).length ≤ x.length
          rw [BinaryNatEncoding.length_encodeNat]
          exact Nat.size_le.mpr ((hj.trans_le (decoded_snd_list_length_le hx)).trans
            Nat.lt_two_pow_self)
        have h₁ := ha.trans (Polynomial.eval_mono p (pathInput_length hx hidx))
        have h₂ := hb.trans (Polynomial.eval_mono q (cliqueInput_length x))
        simp only [L, List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      · have hthree : 2 < n := hf.1
        simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, Option.isSome_some,
          show decodeNat (encodeNat 2) = 2 from rfl, Option.some.inj hn,
          hthree, frameLt_decode he, hidx, boundedCheck, ha, hb, hVa, hVb, decide_true,
          Bool.and_self]
    · rintro ⟨w, -, h⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
        show decodeNat (encodeNat 2) = 2 from rfl, Option.some.inj hn, frameLt_decode he,
        boundedCheck, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hn', hj⟩, hpw⟩, hqw⟩ := h
      have hw := (cliqueInput_accepts hx).mp ((hQ _).mpr ⟨_, hqw⟩)
      have hpath := ((pathInput_accepts hx hj).mp ((hP _).mpr ⟨_, hpw⟩)).2
      have hm := List.getElem_mem hj
      exact ⟨hw, closesCircuit hn' hm (hw.1.2.2 _ hm).2.2.1 hpath⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected
