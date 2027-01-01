/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|C_max` is NP-complete

Source:
J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor
tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994),
259-272, doi:10.1016/0166-218X(94)90012-4, Theorem 2.7;
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Multiprocessor task problems with dedicated processors"
(`P2|chains;p_i=1;fix_i|C_max`, minimal NP-hard in the strong sense).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainFilling
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|C_max` is NP-complete

INSTANCE: `m = 2` processors, each processing at most one task at a time; tasks `1, …, n`, each
with unit processing time `p_i = 1` and a prespecified set `fix_i ⊆ {1, 2}` of processors, all
of which it requires simultaneously during its processing (so two tasks whose sets intersect
cannot overlap in time); a precedence relation on the tasks consisting of chains (every task has
at most one immediate predecessor and at most one immediate successor): if `i` precedes `j`,
then `j` cannot start before `i` is completed; and a positive integer `K`. QUESTION: is there a
feasible schedule with makespan `max_i C_i ≤ K`, where `C_i` is the completion time of task `i`?

This is `P|fix_j, p_j = 1|C_max` (`UnitDedicatedProcessorMakespanDefs`) restricted to `m = 2`
processors, with chain precedence constraints added. The instance extends that problem's
instance (`m`, the processor sets `fix_i` as nonempty lists without repetitions of processors
below `m`, and `K > 0`, with its well-formedness reused) by the chain arcs `(i, j)` (task `i`
immediately precedes task `j`), with the chain conditions of `F3UnitChainsLateJobs.ChainsWellFormed`
(distinct arcs naming tasks, no task with two immediate successors or two immediate
predecessors, no cycle). A schedule gives each task a start time `s i ∈ ℕ` and the completion
time `C_i = s i + 1`; two different tasks with a common processor run in disjoint unit time
intervals, and an arc `(i, j)` requires `s i + 1 ≤ s j` (the whole precedence relation follows
by transitivity). Integral start times lose no generality for unit tasks without release dates.
Binary encoding of all numbers (the problem is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module proves the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `twoProcessorUnitDedicatedChainsMakespan_mem_NP` proves membership in
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

-- The data `(L, p, arcs)` of `TwoProcessorUnitChainFilling` as an instance. Job `i` needs the one
-- processor `p[i]`, where the processors `1` and `2` become `0` and `1`. The makespan bound is `L`,
-- or `1` when there are no jobs.
private def toInstance (d : ℕ × List ℕ × List (ℕ × ℕ)) : TwoProcessorUnitDedicatedChainsInstance :=
  ((2, d.2.1.map fun t => [t - 1], d.1 + (1 - d.1)), d.2.2)

private theorem raw_toInstance : PolyRaw toInstance :=
  .pair (.pair (.const 2) (.pair
    (PolyRaw.snd_fst.listMap (f := fun _ t => [t - 1]) (.singleton (.natSub .snd (.const 1))))
    (.natAdd .fst (.natSub (.const 1) .fst)))) .snd_snd

section

variable {L : ℕ} {p : List ℕ} {arcs : List (ℕ × ℕ)} (hlen : p.length = 2 * L)
  (hp : ∀ t ∈ p, t = 1 ∨ t = 2) (harcs : ∀ e ∈ arcs, e.2 = e.1 + 1 ∧ e.2 < 2 * L)

include hlen hp harcs

-- The arcs are distinct and lead from `i` to `i + 1`, so they form chains.
private theorem wellFormed_toInstance (hnd : arcs.Nodup) :
    WellFormed (toInstance (L, p, arcs)) := by
  refine ⟨⟨two_pos, fun f hf => ?_, by dsimp only [toInstance]; omega⟩, rfl, hnd, fun e he => ?_,
    fun e he e' he' h => Prod.ext h ?_, fun e he e' he' h => Prod.ext ?_ h, fun i hi => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hf
    have := hp t ht
    exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun k hk => by
      rw [List.mem_singleton.1 hk]
      change t - 1 < 2
      omega⟩
  · have := harcs e he
    simp only [toInstance, List.length_map, hlen]
    omega
  · rw [(harcs e he).1, (harcs e' he').1, h]
  · have := (harcs e he).1
    have := (harcs e' he').1
    omega
  · have h := Relation.TransGen.mono (p := (· < ·)) (fun a b hab => ?_) _ _ hi
    · rw [Relation.transGen_eq_self] at h
      exact lt_irrefl i h
    · exact (Nat.lt_succ_self a).trans_eq (harcs _ hab).1.symm

-- A schedule with makespan at most the bound fills both processors, and conversely.
private theorem feasible_toInstance :
    TwoProcessorUnitDedicatedChainsMakespanFeasible (toInstance (L, p, arcs)) ↔
      ∃ s : ℕ → ℕ, (∀ i < 2 * L, s i < L) ∧
        (∀ i < 2 * L, ∀ j < 2 * L, p.getD i 0 = p.getD j 0 → s i = s j → i = j) ∧
        ∀ e ∈ arcs, s e.1 < s e.2 := by
  have hn : (toInstance (L, p, arcs)).1.2.1.length = 2 * L := by simp [toInstance, hlen]
  have hget : ∀ j, (toInstance (L, p, arcs)).1.2.1.get j = [p.getD j 0 - 1] := fun j => by
    rw [List.get_eq_getElem, List.getD_eq_getElem _ _ (j.2.trans_eq (hn.trans hlen.symm))]
    simp only [toInstance, List.getElem_map]
  have hproc : ∀ i < 2 * L, p.getD i 0 = 1 ∨ p.getD i 0 = 2 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (hi.trans_eq hlen.symm)]
    exact hp _ (List.getElem_mem _)
  -- Start times of the jobs are the restrictions of functions on the natural numbers.
  rw [TwoProcessorUnitDedicatedChainsMakespanFeasible,
    (Fin.val_injective.surjective_comp_right).exists]
  refine exists_congr fun s => ⟨fun ⟨⟨hdisj, harc⟩, hK⟩ => ⟨fun i hi => ?_,
    fun i hi j hj hij h => ?_, fun e he => ?_⟩, fun ⟨hK, hinj, harc⟩ => ⟨⟨fun j j' hne hk => ?_,
      fun j j' h => harc _ h⟩, fun j => ?_⟩⟩
  · have : s i + 1 ≤ L + (1 - L) := hK ⟨i, hi.trans_eq hn.symm⟩
    omega
  · by_contra hne
    have : s i + 1 ≤ s j ∨ s j + 1 ≤ s i := hdisj ⟨i, hi.trans_eq hn.symm⟩ ⟨j, hj.trans_eq hn.symm⟩
      (fun h => hne (Fin.mk.inj h)) ⟨p.getD i 0 - 1, by rw [hget]; exact List.mem_singleton_self _,
        by rw [hget, hij]; exact List.mem_singleton_self _⟩
    omega
  · have := harcs e he
    exact harc ⟨e.1, by omega⟩ ⟨e.2, by omega⟩ he
  · obtain ⟨k, hk, hk'⟩ := hk
    rw [hget, List.mem_singleton] at hk hk'
    have hj := j.2.trans_eq hn
    have hj' := j'.2.trans_eq hn
    have h₁ := hproc j hj
    have h₂ := hproc j' hj'
    have : s j ≠ s j' := fun h => hne (Fin.ext (hinj j hj j' hj' (by omega) h))
    change s j + 1 ≤ s j' ∨ s j' + 1 ≤ s j
    omega
  · have := hK j (j.2.trans_eq hn)
    change s j + 1 ≤ L + (1 - L)
    omega

end

/-- **SAT reduces to DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|C_max`.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Hoogeveen, van de Velde and Veltman (1994), Theorem 2.7. -/
public theorem satDec_polyManyOneRed_twoProcessorUnitDedicatedChainsMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorUnitDedicatedChainsMakespanDec := by
  obtain ⟨f, hf, h⟩ := TwoProcessorUnitChainFilling.satDec_unitChainFilling
  refine ⟨fun x => bitEncode (toInstance (f x)), (hf.comp raw_toInstance.isPolyTime).comp
    KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  obtain ⟨hlen, hp, hnd, harcs, hsat⟩ := h x
  rw [Bool.eq_iff_iff, hsat, ← feasible_toInstance hlen hp harcs]
  simp only [twoProcessorUnitDedicatedChainsMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => ⟨wellFormed_toInstance hlen hp harcs hnd, h⟩, And.right⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan
