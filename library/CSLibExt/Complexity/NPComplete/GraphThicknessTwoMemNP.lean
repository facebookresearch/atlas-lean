/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphThicknessTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawChecks
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.Preimage

/-!
# Graph thickness at most two belongs to NP

One bit per edge chooses its layer. The remaining certificate verifies the conjunction
of the two planarity tests on those layers. Both retain the original vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo

open BitstringEncoding ComplexityTheory GraphThickness PlanarKernelDegreeBounded
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open Polynomial

private abbrev Bits := List Bool

-- Even an incomplete split induces a total assignment. Missing bits select layer zero.
private def assignment (i : GraphThicknessTwoInstance) (s : Bits) (j : Fin i.2.length) : Fin 2 :=
  finTwoEquiv.symm (s.getD j.val false)

private def layer (c : Fin 2) (t : GraphThicknessTwoInstance × Bits) : Kernel.KernelInstance :=
  (t.1.1, edgeClass (withBound t.1) (assignment t.1 t.2) c)

-- Compute the filter on natural indices, then recover the original list entries.
private theorem raw_layer (c : Fin 2) : PolyRaw (layer c) := by
  have h : PolyRaw (fun t : GraphThicknessTwoInstance × Bits =>
      (t.1.1, ((List.range t.1.2.length).filter fun j =>
        decide (t.2.getD j false = finTwoEquiv c)).map fun j => t.1.2.getD j (0, 0))) := by
    fun_prop
  refine h.congr fun t => ?_
  unfold layer edgeClass withBound assignment
  dsimp only
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
  simp only [Function.comp_def, Equiv.symm_apply_eq, List.getD_eq_getElem _ _ (Fin.isLt _)]
  rfl

private def project (c : Fin 2) (x : Bits) : Bits :=
  bitEncode ((bitDecode x).elim (0, []) (layer c))

private noncomputable def both (x : Bits) : Bool :=
  planarDec (project 0 x) && planarDec (project 1 x)

private theorem both_mem_NP (hc : PolyCanonical GraphThicknessTwoInstance)
    (hd : PolyDecodable GraphThicknessTwoInstance) : both ∈ NP := by
  have hp (c : Fin 2) : IsPolyTime (project c) :=
    (PolyRaw.decodeElim (polyCanonical_prod hc (polyCanonical_list polyCanonical_bool))
      (polyDecodable_prod hd (polyDecodable_list polyDecodable_bool))
      (raw_layer c) (0, [])).comp Complexity.KeyTheorems.PHCollapse.polyEncode
  exact Cslib.Complexity.and_mem_NP (comp_mem_NP planar_mem_np (hp 0))
    (comp_mem_NP planar_mem_np (hp 1))

private theorem project_iff {i : GraphThicknessTwoInstance}
    (hi : GraphThickness.WellFormed (withBound i)) (s : Bits) (c : Fin 2) :
    planarDec (project c (bitEncode (i, s))) = true ↔
      (edgeGraph i.1 (edgeClass (withBound i) (assignment i s) c)).IsPlanar := by
  have sub : (layer c (i, s)).2.Sublist i.2 := by
    have h := (List.filter_sublist (l := List.finRange i.2.length)
      (p := fun j => decide (assignment i s j = c))).map i.2.get
    rw [List.map_get_finRange] at h
    exact h
  have hw : Kernel.WellFormed (layer c (i, s)) := by
    refine ⟨hi.1.1.sublist sub, fun e he => ?_⟩
    obtain ⟨hu, hv, hn, -⟩ := hi.1.2 e (sub.subset he)
    exact ⟨hu, hv, hn⟩
  simp only [project, bitDecode_bitEncode, Option.elim_some, planarDec, decide_eq_true_eq,
    hw, true_and]
  rfl

private theorem both_iff {i : GraphThicknessTwoInstance}
    (hi : GraphThickness.WellFormed (withBound i)) (s : Bits) :
    both (bitEncode (i, s)) = true ↔ ∀ c : Fin 2,
      (edgeGraph i.1 (edgeClass (withBound i) (assignment i s) c)).IsPlanar := by
  rw [both, Bool.and_eq_true, project_iff hi, project_iff hi, Fin.forall_fin_two]

-- Checking layers separately would miss a duplicate or a reverse pair split across layers.
private theorem check_input : Test fun i : GraphThicknessTwoInstance =>
    GraphThickness.WellFormed (withBound i) := by
  have h : Test RectilinearPlanarity.WellFormed := RectilinearPlanarity.RawTest.wellFormed
  exact h.congr fun i => by
    simp [RectilinearPlanarity.WellFormed, GraphThickness.WellFormed, withBound]

-- A verifier supplied by NP membership can accept oversized witnesses on no-instances.
-- Enforce its own bound on the encoded graph and split before using its answer.
private theorem check_split (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hR : IsPolyTime R) :
    Test fun z : GraphThicknessTwoInstance × Bits × Bits =>
      z.2.2.length ≤ p.eval (bitEncode (z.1, z.2.1)).length ∧
      R (bitEncode (z.1, z.2.1), z.2.2) = true := by
  have hs : PolyRaw (fun z : GraphThicknessTwoInstance × Bits × Bits => (z.1, z.2.1)) :=
    PolyRaw.fst.pair PolyRaw.snd.fst_comp
  have hw : PolyRaw (fun z : GraphThicknessTwoInstance × Bits × Bits => z.2.2) :=
    PolyRaw.snd.snd_comp
  have hlen := Test.le hw.length_comp (hs.comp (PolyRaw.replicateLength p)).length_comp
  simp only [List.length_replicate] at hlen
  have enc : PolyRaw (fun z : GraphThicknessTwoInstance × Bits × Bits =>
      bitEncode (z.1, z.2.1)) := by
    obtain ⟨F, hF, he⟩ := hs
    exact ⟨_, hF.comp Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun z => congrArg bitEncode (he z)⟩
  exact hlen.conj (Test.truth ((enc.pair hw).comp (PolyRaw.of_bitsPair hR)))

-- If the canonical input has M bits, the encoded split takes at most 3M bits.
-- Delimiting the input in the pair therefore gives the inner verifier at most 5M + 1 bits.
private theorem certificate_length (p : Polynomial ℕ) (i : GraphThicknessTwoInstance)
    (s w : Bits) (hs : s.length = i.2.length)
    (hw : w.length ≤ p.eval (bitEncode (i, s)).length) :
    (bitEncode (s, w)).length ≤ (6 * X + 1 + 3 * p.comp (5 * X + 1)).eval (bitEncode i).length := by
  have h := (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
  have hpair : (bitEncode (i, s)).length ≤ 5 * (bitEncode i).length + 1 := by
    simp only [PolyRaw.length_encode_prod (i, s), length_bitEncode_bits]
    omega
  have bound := hw.trans (TM2Composition.eval_mono p hpair)
  simp only [PolyRaw.length_encode_prod (s, w), length_bitEncode_bits, eval_add, eval_mul,
    eval_X, eval_one, eval_comp, eval_ofNat]
  omega

/-- **GRAPH THICKNESS 2 belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphThicknessTwo_mem_NP :
    graphThicknessTwoDec ∈ Cslib.Complexity.NP := by
  classical
  have ci : PolyCanonical GraphThicknessTwoInstance :=
    polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have di : PolyDecodable GraphThicknessTwoInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  obtain ⟨p, R, hR, hboth⟩ := both_mem_NP ci di
  have htest := (check_input.pre PolyRaw.fst).conj (check_split p hR)
  unfold Test at htest
  have hc := polyCanonical_list polyCanonical_bool
  have hd := polyDecodable_list polyDecodable_bool
  refine mem_NP_of_polyRaw ci di (polyCanonical_prod hc hc) (polyDecodable_prod hd hd)
    (P := fun i => GraphThickness.WellFormed (withBound i) ∧ GraphThicknessFeasible (withBound i))
    (fun x => ?_) htest ?_ (6 * X + 1 + 3 * p.comp (5 * X + 1)) ?_
  · cases h : bitDecode (α := GraphThicknessTwoInstance) x <;> simp [graphThicknessTwoDec, h]
  · rintro i ⟨s, w⟩ ha
    simp only [decide_eq_true_eq] at ha
    obtain ⟨hi, hw, hr⟩ := ha
    exact ⟨hi, assignment i s, (both_iff hi s).mp ((hboth _).mpr ⟨w, hw, hr⟩)⟩
  · rintro i ⟨hi, f, hf⟩
    let s := List.ofFn fun j : Fin i.2.length => finTwoEquiv (f j)
    have hs : s.length = i.2.length := List.length_ofFn
    have he : assignment i s = f := by
      funext j
      unfold assignment
      rw [List.getD_eq_getElem _ _ (hs.symm ▸ j.isLt)]
      simp only [s, List.getElem_ofFn]
      exact finTwoEquiv.symm_apply_apply _
    have hb := (both_iff hi s).mpr (by rw [he]; exact hf)
    obtain ⟨w, hw, hr⟩ := (hboth _).mp hb
    refine ⟨(s, w), ?_, certificate_length p i s w hs hw⟩
    simp only [decide_eq_true_eq]
    exact ⟨hi, hw, hr⟩

end MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo
