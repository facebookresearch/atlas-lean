/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KernelDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# KERNEL belongs to NP

A certificate is a list of arcs. Take as the proposed kernel all vertices that are not sources
of listed arcs. The verifier checks that the instance is well formed, every input arc has at least
one endpoint outside the proposed kernel, and every listed arc belongs to the input and ends
inside. If these checks pass, the proposed kernel is independent and every vertex outside has an
arc into it. The verifier never needs to enumerate all vertices.

For a well-formed instance with a kernel, `check_complete` selects all input arcs ending in the
kernel. This gives an accepted sublist of the input arcs, so its canonical encoding is no longer
than that of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kernel

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Certificate := List (ℕ × ℕ)

private def check (i : KernelInstance) (C : Certificate) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  let outside := C.map Prod.fst
  decide (WellFormed i ∧ (∀ a ∈ i.2, a.1 ∈ outside ∨ a.2 ∈ outside) ∧
    ∀ a ∈ C, a ∈ i.2 ∧ a.2 ∉ outside)

/-- **Soundness.** A passing certificate gives a well-formed instance with a kernel. -/
private theorem check_sound {i : KernelInstance} {C : Certificate} (h : check i C = true) :
    WellFormed i ∧ KernelFeasible i := by
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hw, hcover, harcs⟩ := h
  refine ⟨hw, Finset.univ.filter (fun v : Fin i.1 => v.val ∉ C.map Prod.fst), ?_, ?_⟩
  · intro u hu v hv huv
    exact (hcover (u.val, v.val) huv).elim (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
    obtain ⟨a, ha, hau⟩ := List.mem_map.mp hu
    obtain ⟨hA, ht⟩ := harcs a ha
    refine ⟨⟨a.2, (hw.2 a hA).2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, ?_⟩
    change (u.val, a.2) ∈ i.2
    rw [← hau]
    exact hA

/-- A well-formed instance with a kernel has an accepted sublist of its arcs. -/
private theorem check_complete {i : KernelInstance} (hw : WellFormed i) (hk : KernelFeasible i) :
    ∃ C : Certificate, check i C = true ∧ C.Sublist i.2 := by
  obtain ⟨S, hind, hdom⟩ := hk
  let C := i.2.filter fun a => decide (∃ v ∈ S, v.val = a.2)
  have hC (a) : a ∈ C ↔ a ∈ i.2 ∧ ∃ v ∈ S, v.val = a.2 := by simp [C]
  have source (u : Fin i.1) : u.val ∈ C.map Prod.fst ↔ u ∉ S := by
    constructor
    · intro hu huS
      obtain ⟨a, ha, hau⟩ := List.mem_map.mp hu
      obtain ⟨hA, v, hv, hav⟩ := (hC a).mp ha
      apply hind u huS v hv
      change (u.val, v.val) ∈ i.2
      rw [← hau, hav]
      exact hA
    · intro hu
      obtain ⟨v, hv, huv⟩ := hdom u hu
      exact List.mem_map.mpr ⟨(u.val, v.val), (hC _).mpr ⟨huv, v, hv, rfl⟩, rfl⟩
  refine ⟨C, ?_, List.filter_sublist⟩
  simp only [check, decide_eq_true_eq]
  refine ⟨hw, fun a ha => ?_, fun a ha => ?_⟩
  · let u : Fin i.1 := ⟨a.1, (hw.2 a ha).1⟩
    let v : Fin i.1 := ⟨a.2, (hw.2 a ha).2.1⟩
    by_cases hu : u ∈ S
    · exact Or.inr ((source v).mpr fun hv => hind u hu v hv ha)
    · exact Or.inl ((source u).mpr hu)
  · obtain ⟨hA, v, hv, hav⟩ := (hC a).mp ha
    rw [← hav, source]
    exact ⟨hA, not_not.mpr hv⟩

/-- **KERNEL belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem kernel_mem_NP :
    kernelDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ KernelFeasible i)
    (V := fun z => check z.1 z.2) (polyCanonical_prod polyCanonical_nat hc)
    (polyDecodable_prod polyDecodable_nat hd) hc hd ?_ ?_ (fun _ _ => check_sound)
    Polynomial.X ?_
  · intro x
    cases h : bitDecode (α := KernelInstance) x <;> simp [kernelDec, h]
  · simp only [check, WellFormed, ← List.dedup_eq_self, List.decide_forall_mem, Bool.decide_and,
      Bool.decide_or, ne_eq, decide_not]
    fun_prop
  · rintro i ⟨hw, hk⟩
    obtain ⟨C, hC, hsub⟩ := check_complete hw hk
    refine ⟨C, hC, (length_bitEncode_sublist hsub).trans ?_⟩
    rw [Polynomial.eval_X, length_bitEncode_prod]
    exact Nat.le_add_left _ _

end MetaMathlibExt.Complexity.NPComplete.Kernel
