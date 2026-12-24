/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitGirthNineDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsMemNP
import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# HAMILTONIAN CIRCUIT on graphs of girth at least 9 belongs to NP

The certificate consists of the vertex list in increasing order and the vertex list in path
order, with the last and first vertices joined by a listed edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGirthNine

open BitstringEncoding Computability ComplexityTheory
open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)
open ThreeColorabilityGirthNine (girthTest polyGirthTest shortCycle_iff edgeFrames_eq)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open IsPolyTime (combine)

private abbrev Bits := List Bool

private def pathInput (x e : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ e)

private theorem decodePathInput {x e : Bits} {n u v : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (he : bitDecode e = some (u, v)) :
    bitDecode (α := HamiltonianPathBetweenTwoPoints.HamiltonianPathBetweenTwoPointsInstance)
      (pathInput x e) = some (n, es, u, v) := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  rw [pathInput, bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, hN]
  rw [bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, hE, he, Option.map_some]

-- Pack a dummy first field: the shared girth test reads only the framed edge list.
private def passesGirth (x : Bits) : Bool := girthTest (delimit [] ++ delimit (afterFrame x))

private theorem passesGirth_iff {x : Bits} {i : HamiltonianCycleUndirectedInstance}
    (hx : bitDecode x = some i) (hw : HamiltonianCycleUndirected.WellFormed i) :
    passesGirth x = true ↔ 9 ≤ (Graph i).egirth := by
  have hframe (s : Bits) : firstFrame (delimit s) = s := by simpa using firstFrame_delimit s []
  rw [passesGirth, girthTest, afterFrame_delimit, hframe,
    edgeFrames_eq (decode_pair_fields hx).2, Bool.not_eq_true']
  exact shortCycle_iff (i := (i.1, i.2, 0)) hw.2

private def pathAt (c e : Bits) : Bool :=
  HamiltonianPathBetweenTwoPoints.verify (pathInput (firstFrame c) e, afterFrame c)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).isSome &&
  (bitDecode (α := HamiltonianPathBetweenTwoPoints.Certificate) q.2).isSome &&
  decide (decodeNat (bitEncode (2 : ℕ)) < decodeNat (firstFrame q.1)) &&
  passesGirth q.1 && anyF pathAt (delimit q.1 ++ q.2) (afterFrame q.1)

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hunframe : IsPolyTime unframeBits := polyBlocks ..
  have X := F.comp hunframe
  have W := A.comp hunframe
  have E := X.comp A
  have hpath : IsPolyTime fun s => pathAt (firstFrame s) (afterFrame s) :=
    (polyPair (polyPack ((F.comp F).comp F) (polyPack ((F.comp F).comp A) A))
      (F.comp A)).comp HamiltonianPathBetweenTwoPoints.polyVerify
  have hgirth : IsPolyTime fun s => passesGirth (unframeBits (firstFrame s)) :=
    (polyPack (polyConst []) (E.comp polyDelimit)).comp polyGirthTest
  have hI : PolyDecodable HamiltonianCycleUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hC : PolyDecodable HamiltonianPathBetweenTwoPoints.Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (hI _ X) (hC _ W)) (polyNatLt (polyConst (bitEncode (2 : ℕ))) (X.comp F))) hgirth)
    (polyAnyF hpath (polyPack X W) E)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, hpair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

private theorem sound {x w : Bits} {i : HamiltonianCycleUndirectedInstance}
    (hx : bitDecode x = some i) (h : verify (x, w) = true) :
    WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  cases hw : bitDecode (α := HamiltonianPathBetweenTwoPoints.Certificate) w with
  | none => simp [verify, hw] at h
  | some c =>
    simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.inj hN, show decodeNat (bitEncode (2 : ℕ)) = 2 from rfl] at h
    obtain ⟨⟨hn, hg⟩, ha⟩ := h
    rw [anyF_decode (Q := fun e : ℕ × ℕ =>
      HamiltonianPathBetweenTwoPoints.check (n, es, e.1, e.2) c) hE, List.any_eq_true] at ha
    · obtain ⟨⟨u, v⟩, he, hc⟩ := ha
      obtain ⟨hwell, hu, hv, p, hp⟩ := HamiltonianPathBetweenTwoPoints.check_sound hc
      have hadj : (Graph (n, es)).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
        ⟨fun eq => (hwell.1.2.2 (u, v) he).2.2.1 (congrArg Fin.val eq), .inl he⟩
      refine ⟨⟨hwell.1, (passesGirth_iff hx hwell.1).mp hg⟩, hn, hp.isHamiltonian_of_adj hadj ?_⟩
      have hlen := hp.length_eq
      simp only [Fintype.card_fin] at hlen
      omega
    · intro b e he
      simpa only [pathAt, firstFrame_delimit, afterFrame_delimit] using
        HamiltonianPathBetweenTwoPoints.verify_eq (decodePathInput hx he) hw

private theorem complete {x : Bits} {i : HamiltonianCycleUndirectedInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : HamiltonianCycleUndirectedFeasible i) :
    ∃ w, w.length ≤ 288 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, hg⟩ := hf
  have hn' : 2 < n := hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨a, b, p, hab, hp, -⟩ := SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.mp hg
  have edge : ∃ e ∈ es, HamiltonianPathBetweenTwoPoints.WellFormed (n, es, e.1, e.2) ∧
      HamiltonianPathBetweenTwoPoints.HamiltonianPathBetweenTwoPointsFeasible
        (n, es, e.1, e.2) := by
    rcases hab.2 with he | he
    · exact ⟨(a.val, b.val), he, ⟨hw.1, a.isLt, b.isLt⟩, a.isLt, b.isLt, p, hp⟩
    · exact ⟨(b.val, a.val), he, ⟨hw.1, b.isLt, a.isLt⟩, b.isLt, a.isLt, p.reverse,
        hp.reverse⟩
  obtain ⟨⟨u, v⟩, hm, hwell, hpath⟩ := edge
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  let isEdgeFrame : Bits → Bits → Bool := fun _ b => decide (bitDecode b = some (u, v))
  have hmatch : anyF isEdgeFrame [] (afterFrame x) = true := by
    rw [anyF_decode (Q := fun e => decide (e = (u, v))) hE]
    · exact List.any_eq_true.mpr ⟨_, hm, by simp⟩
    · intro b e he
      simp [isEdgeFrame, he]
  obtain ⟨bs, hbs, b, hb, hd⟩ : ∃ bs, undelimitBlocks (afterFrame x) = some bs ∧
      ∃ b ∈ bs, bitDecode b = some (u, v) := by
    unfold anyF at hmatch
    cases hbs : undelimitBlocks (afterFrame x) with
    | none => simp [hbs] at hmatch
    | some bs =>
      obtain ⟨b, hb, hdec⟩ := List.any_eq_true.mp (by simpa only [hbs] using hmatch)
      exact ⟨bs, rfl, b, hb, of_decide_eq_true hdec⟩
  have hinput := decodePathInput hx hd
  obtain ⟨c, hc, hlen⟩ := HamiltonianPathBetweenTwoPoints.check_complete hinput hwell hpath
  refine ⟨bitEncode c, ?_, ?_⟩
  · have hblen : b.length ≤ (afterFrame x).length := by
      rw [blocks_decode_sound hbs]
      obtain ⟨l, r, hr⟩ := List.mem_iff_append.mp hb
      rw [hr]
      simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        List.length_append, length_delimit]
      omega
    have hframes := length_frames x
    have hsize : (pathInput x b).length + 1 ≤ 3 * (x.length + 1) := by
      simp only [pathInput, List.length_append, length_delimit]
      omega
    exact hlen.trans (by calc
      32 * ((pathInput x b).length + 1) ^ 2 ≤ 32 * (3 * (x.length + 1)) ^ 2 := by gcongr
      _ = 288 * (x.length + 1) ^ 2 := by ring)
  · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, Option.some.inj hN,
      show decodeNat (bitEncode (2 : ℕ)) = 2 from rfl, passesGirth_iff hx hw.1, hw.2,
      and_true, hn', true_and, anyF, hbs, List.any_eq_true]
    refine ⟨b, hb, ?_⟩
    simpa only [pathAt, firstFrame_delimit, afterFrame_delimit,
      HamiltonianPathBetweenTwoPoints.verify_eq hinput (bitDecode_bitEncode c)] using hc

/-- **HAMILTONIAN CIRCUIT on graphs of girth at least 9 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitGirthNine_mem_NP :
    hamiltonianCircuitGirthNineDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 288 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [hamiltonianCircuitGirthNineDec, verify, hx]
  | some i =>
    simp only [hamiltonianCircuitGirthNineDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      simpa using complete hx hw hf
    · rintro ⟨w, -, h⟩
      exact sound hx h

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGirthNine
