/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespanDefs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespanMultiprocessorTaskFlowShopPrecedenceMakespanMemNP

/-!
# Membership in NP for the MPT open shop with precedence and unit times

`multiprocessorTaskOpenShopPrecedenceMakespan_mem_NP` uses a table of start times as its
certificate. A second table lists indices with unary counts so the verifier can quantify over
all jobs and stages by scanning explicitly encoded lists. The verifier does not check that the
precedence digraph is acyclic: the start times of the first stage strictly increase along the
arcs of any accepted schedule, which rules out cycles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopPrecedenceMakespan
  (WellFormed Input Cert Accept Covers cell schedule_iff stage_iff unit_iff
    finish_iff indicesOf covers_indicesOf tableOf cell_tableOf cert_length_le
    verifier_exists_of_testRel)

section Helpers

private abbrev Job (x : Input) : Type := Fin x.2.2.1.length
private abbrev Stage (x : Input) : Type := Fin x.2.1.length

private theorem sound {x : Input} {w : Cert} (h : Accept (· ≠ ·) x w) :
    WellFormed x ∧ MultiprocessorTaskOpenShopPrecedenceMakespanFeasible x := by
  obtain ⟨hs, hr, hm, hj, ha, hz⟩ := h
  have a := (schedule_iff (· ≠ ·) x w.2 hs hr).mp hz
  have hw := (stage_iff hs x.1).mp hm
  let σ := fun (i : Job x) (s : Stage x) => cell w.2 i s
  have s₀ : Stage x := ⟨0, List.length_pos_iff.mpr hw.1⟩
  have up (i k : Job x) (hik : Relation.TransGen (Prec x.2.2.2.1) i k) : σ i s₀ < σ k s₀ := by
    induction hik with
    | single hp => exact ((a _ s₀).2 _ s₀).2.2 hp
    | tail _ hp ih => exact ih.trans (((a _ s₀).2 _ s₀).2.2 hp)
  refine ⟨⟨hw, (unit_iff hs).mp hj, ha, fun j hc => lt_irrefl _ (up j j hc)⟩, σ,
    ⟨⟨?_, ?_⟩, ?_⟩, fun i => (finish_iff σ i _).mpr fun s => (a i s).1⟩
  · intro i s t ne
    simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using
      ((a i s).2 i t).1 rfl (mt Fin.ext ne)
  · intro i s j t ne hk
    simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using ((a i s).2 j t).2.1 ne hk
  · exact fun i j hij t => (finish_iff σ i _).mpr fun s => ((a i s).2 j t).2.2 hij

private theorem complete {x : Input} (hw : WellFormed x) {σ : Job x → Stage x → ℕ}
    (hs : IsMPTOpenShopPrecedenceSchedule x.2.1 x.2.2.2.1 σ)
    (hk : ∀ j, completionTime (fun _ _ => 1) σ j ≤ x.2.2.2.2) :
    Accept (· ≠ ·) x (indicesOf (x.2.1.length + x.2.2.1.length), tableOf x σ) := by
  have cs : Covers (indicesOf (x.2.1.length + x.2.2.1.length)) x.2.1 :=
    covers_indicesOf (by omega)
  have cr : Covers (indicesOf (x.2.1.length + x.2.2.1.length)) x.2.2.1 :=
    covers_indicesOf (by omega)
  obtain ⟨hm, hu, ha, -⟩ := hw
  refine ⟨cs, cr, (stage_iff cs x.1).mpr hm, (unit_iff cs).mpr hu, ha,
    (schedule_iff (· ≠ ·) x _ cs cr).mpr fun i s => ?_⟩
  obtain ⟨⟨hjob, hmach⟩, hprec⟩ := hs
  simp only [cell_tableOf]
  refine ⟨(finish_iff σ i _).mp (hk i) s, fun j t => ⟨?_, ?_, ?_⟩⟩
  · rintro rfl ne
    simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using
      hjob i s t (mt (congrArg Fin.val) ne)
  · intro ne he
    simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using hmach i s j t ne he
  · intro hp
    exact (finish_iff σ i _).mp (hprec i j hp t) s

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory DecodedInputTests in
private theorem verifier_exists : ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept (· ≠ ·) i c :=
  verifier_exists_of_testRel (· ≠ ·) (fun a b => (Checks.eq a b).not)

end Helpers

/-- **`OMPT|prec; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopPrecedenceMakespan_mem_NP :
    multiprocessorTaskOpenShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨R, hR, hiff⟩ := verifier_exists
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 3, R, hR, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := Input) x with
  | none =>
    simp [multiprocessorTaskOpenShopPrecedenceMakespanDec, hx, hiff]
  | some i =>
    simp only [multiprocessorTaskOpenShopPrecedenceMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs, hk⟩
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode
          ((indicesOf (i.2.1.length + i.2.2.1.length), tableOf i σ) : Cert),
        ?_, (hiff _ _).mpr ⟨i, _, hx, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _,
          complete hw hs hk⟩⟩
      simpa using cert_length_le hx σ fun j s => (finish_iff σ j _).mp (hk j) s
    · rintro ⟨w, -, hv⟩
      obtain ⟨i', c, hi', -, ha⟩ := (hiff _ _).mp hv
      rw [hx] at hi'
      cases hi'
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan
