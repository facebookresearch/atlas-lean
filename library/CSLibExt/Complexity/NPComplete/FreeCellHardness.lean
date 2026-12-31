/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FreeCellComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MONOTONE 3-SAT reduces to GENERALIZED FREECELL

The variables of a well-formed instance are renamed to their positions in the list of the
variables that occur, and the task of
`CSLibExt.Complexity.NPComplete.FreeCellGadget` is built from the renamed formula; a malformed
instance goes to a task with an empty pile.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell

open List MonotoneThreeSat Internal.Gadget
open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

/-! ### The reduction -/

/-- The variables that occur in a formula, each once. -/
private def vars (φ : List (List (ℕ × Bool))) : List ℕ :=
  (φ.flatMap fun c => c.map fun l => l.1).dedup

/-- The formula with each variable renamed to its position in `vars`. -/
private def compress (φ : List (List (ℕ × Bool))) : List (List (ℕ × Bool)) :=
  φ.map fun c => c.map fun l => ((vars φ).idxOf l.1, l.2)

/-- A task with an empty pile, which is not well formed. -/
private def badTask : FreeCellInstance := (1, 0, 0, [[]])

/-- The test of well-formedness of a MONOTONE 3-SAT instance. -/
private def wf (I : MonotoneThreeSatInstance) : Bool :=
  I.2.all fun c => decide (c.length = 3) && (c.all (fun l => decide (l.1 < I.1)) &&
    (c.all (fun l => l.2) || c.all (fun l => !l.2)))

private theorem wf_iff (I : MonotoneThreeSatInstance) :
    wf I = true ↔ MonotoneThreeSat.WellFormed I := by
  simp [wf, MonotoneThreeSat.WellFormed]

/-- The reduction from MONOTONE 3-SAT. -/
private def reduce (I : MonotoneThreeSatInstance) : FreeCellInstance :=
  if wf I then task (vars I.2).length (compress I.2) else badTask

private theorem mem_vars {φ : List (List (ℕ × Bool))} {c : List (ℕ × Bool)} (hc : c ∈ φ)
    {l : ℕ × Bool} (hl : l ∈ c) : l.1 ∈ vars φ :=
  List.mem_dedup.2 (List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨l, hl, rfl⟩⟩)

private theorem compress_ok {I : MonotoneThreeSatInstance} (hI : MonotoneThreeSat.WellFormed I) :
    FormulaOK (vars I.2).length (compress I.2) := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  refine ⟨by rw [length_map]; exact (hI c hc).1, fun l' hl' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
  exact List.idxOf_lt_length_of_mem (mem_vars hc hl)

private theorem compress_sat {I : MonotoneThreeSatInstance}
    (hI : MonotoneThreeSat.WellFormed I) :
    Sat (compress I.2) ↔ MonotoneThreeSatFeasible I := by
  obtain ⟨n, φ⟩ := I
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(List.range n).map fun x => a ((vars φ).idxOf x), by simp, fun c hc => ?_⟩
    obtain ⟨l', hl', hal'⟩ := ha _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    have hln : l.1 < n := (hI c hc).2.1 l hl
    refine ⟨l, hl, ?_⟩
    simp only [Cslib.Logic.LegacyPL.CNFLiteral.satisfies_def]
    rw [List.getD_eq_getElem _ _ (by simpa using hln)]
    simpa using hal'
  · rintro ⟨assign, -, hsat⟩
    refine ⟨fun t => assign.getD ((vars φ).getD t 0) false, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨l, hl, hal⟩ := hsat c hc
    refine ⟨((vars φ).idxOf l.1, l.2), List.mem_map.2 ⟨l, hl, rfl⟩, ?_⟩
    have hmem := mem_vars hc hl
    simp only
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
    exact hal

private theorem badTask_not_wellFormed : ¬ WellFormed badTask :=
  fun h => h.2.1 [] (by simp [badTask]) rfl

private theorem reduce_correct (I : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed I ∧ MonotoneThreeSatFeasible I) ↔
      (WellFormed (reduce I) ∧ FreeCellFeasible (reduce I)) := by
  by_cases hI : MonotoneThreeSat.WellFormed I
  · have hok := compress_ok hI
    rw [reduce, ite_eq_left ((wf_iff I).2 hI), and_iff_right hI,
      and_iff_right (task_wellFormed hok), ← compress_sat hI]
    exact ⟨fun ⟨_, ha⟩ => feasible_of_sat hok ha, sat_of_feasible hok⟩
  · rw [reduce, ite_eq_right (fun h => hI ((wf_iff I).1 h))]
    exact iff_of_false (fun h => hI h.1) (fun h => badTask_not_wellFormed h.1)

/-! ### Polynomial time -/

section Computation

private theorem raw_wf : PolyRaw wf := by unfold wf; fun_prop

private theorem raw_vars : PolyRaw vars := by unfold vars; fun_prop

private theorem raw_compress : PolyRaw compress := by
  unfold compress
  have := raw_vars
  fun_prop

/-- The variables and the renamed formula, the input of the construction. -/
private abbrev Input := List ℕ × List (List (ℕ × Bool))

/-- The number of variables of an input. -/
private abbrev nv (x : Input) : ℕ := x.1.length

/-- The number of clauses of an input. -/
private abbrev nc (x : Input) : ℕ := x.2.length

private theorem length_le_encode (x : Input) :
    x.1.length + x.2.length ≤ (bitEncode x).length := by
  rw [PolyRaw.length_encode_prod]
  have h₁ := PolyRaw.length_le_encode_list x.1
  have h₂ := PolyRaw.length_le_encode_list x.2
  omega

private theorem raw_reverse {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (hl : PolyRaw l) : PolyRaw fun a => (l a).reverse :=
  hl.comp PolyRaw.reverse

private theorem raw_range_suitLen : PolyRaw fun x : Input => List.range (suitLen (nv x) (nc x)) :=
  PolyRaw.range (by unfold suitLen iv; fun_prop) (8 * Polynomial.X + 3) fun x => by
    have := length_le_encode x
    simp only [suitLen, iv, nv, nc, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    omega

private theorem raw_allCards : PolyRaw fun x : Input => named (nv x) (nc x) := by
  have : (fun x : Input => named (nv x) (nc x)) = fun x =>
      (List.range (nv x)).flatMap (fun i => [inertC (nv x) (nc x) (2 * i), pC (nv x) (nc x) i,
        inertC (nv x) (nc x) (2 * i + 1), qC (nv x) (nc x) i]) ++
      (List.range (nc x)).flatMap (fun j => [inertC (nv x) (nc x) (2 * nv x + j),
        yC (nv x) (nc x) j, gC (nv x) (nc x) j]) ++
      (List.range (nc x)).flatMap (fun j => [d1C (nv x) (nc x) j, d2C (nv x) (nc x) j,
        d3C (nv x) (nc x) j]) ++
      (List.range (nv x)).flatMap (fun i => [sC (nv x) (nc x) i, stC (nv x) (nc x) i,
        guardC (nc x) i]) ++
      (List.range (nc x)).reverse.flatMap (fun j => [zC j, bC (nv x) (nc x) j]) ++
      (List.range (nc x)).reverse.flatMap (fun j => [r1C (nv x) (nc x) j, r2C (nv x) (nc x) j,
        r3C (nv x) (nc x) j]) := by
    funext x
    simp [named, allRoles, List.map_flatMap, Role.card]
  rw [this]
  have h1 : PolyRaw fun x : Input => (List.range (nc x)).reverse := raw_reverse (by fun_prop)
  unfold inertC pC qC yC gC d1C d2C d3C sC stC guardC zC bC r1C r2C r3C iv wv cv
  fun_prop

private theorem raw_fillers : PolyRaw fun x : Input => fillers (nv x) (nc x) := by
  have h1 : PolyRaw fun x : Input => (List.range (suitLen (nv x) (nc x))).reverse :=
    raw_reverse raw_range_suitLen
  have h2 := raw_allCards
  have h3 : PolyRaw fun q : Input × Card => decide (q.2 ∉ named (nv q.1) (nc q.1)) :=
    (PolyRaw.not_comp (PolyRaw.decide_mem PolyRaw.snd (PolyRaw.fst.comp h2))).congr fun q => by
      simp
  exact PolyRaw.filter_comp (p := fun (x : Input) c => decide (c ∉ named (nv x) (nc x)))
    (by fun_prop) h3

private theorem raw_resList : PolyRaw fun q : Input × ℕ × Bool =>
    resList (nv q.1) q.1.2 q.2.1 q.2.2 := by
  have h1 : PolyRaw fun q : Input × ℕ × Bool => (List.range (nc q.1)).reverse :=
    raw_reverse (by fun_prop)
  unfold resList resC r1C r2C r3C cv
  fun_prop

private theorem piles_eq (k : ℕ) (φ : List (List (ℕ × Bool))) :
    (ids k φ.length).map (pile0 k φ) =
      (List.range k).flatMap (fun i => [pile0 k φ (.lit i true), pile0 k φ (.lit i false)]) ++
        (List.range φ.length).map (fun j => pile0 k φ (.gp j)) ++
        (List.range φ.length).flatMap (fun j => [pile0 k φ (.dump j 0), pile0 k φ (.dump j 1),
          pile0 k φ (.dump j 2)]) ++
        (List.range k).flatMap (fun i => [pile0 k φ (.sink i), pile0 k φ (.twin i)]) ++
        [pile0 k φ .clock] := by
  simp [ids, List.map_flatMap]

private theorem raw_piles :
    PolyRaw fun x : Input => (ids (nv x) (nc x)).map (pile0 (nv x) x.2) := by
  have h1 : PolyRaw fun x : Input => (List.range (nc x)).reverse := raw_reverse (by fun_prop)
  have h2 := raw_fillers
  have h3 := raw_resList
  have h4 : ∀ σ : Bool, PolyRaw fun q : Input × ℕ => resList (nv q.1) q.1.2 q.2 σ := fun σ =>
    (PolyRaw.pair PolyRaw.fst (PolyRaw.pair PolyRaw.snd (PolyRaw.const σ))).comp h3
  simp only [piles_eq]
  simp only [pile0, topC, dumpC, inertC, pC, qC, yC, gC, d1C, d2C, d3C, sC, stC, guardC, zC, bC,
    iv, wv, cv]
  fun_prop

private theorem raw_task : PolyRaw fun x : Input => task (nv x) x.2 := by
  have h1 := raw_piles
  have h2 : (fun x : Input => (ids (nv x) (nc x)).length) =
      fun x => ((ids (nv x) (nc x)).map (pile0 (nv x) x.2)).length := by
    funext x; rw [length_map]
  have h3 : PolyRaw fun x : Input => (ids (nv x) (nc x)).length := by rw [h2]; fun_prop
  have h4 : PolyRaw fun x : Input => suitLen (nv x) (nc x) := by unfold suitLen iv; fun_prop
  unfold task
  fun_prop

private theorem raw_reduce : PolyRaw reduce := by
  have h1 := raw_wf
  have h2 := raw_vars
  have h3 := raw_compress
  have h4 : PolyRaw fun I : MonotoneThreeSatInstance => task (vars I.2).length (compress I.2) :=
    PolyRaw.comp (f := fun I : MonotoneThreeSatInstance => (vars I.2, compress I.2))
      (by fun_prop) raw_task
  unfold reduce
  fun_prop

end Computation

/-- **MONOTONE 3-SAT reduces to GENERALIZED FREECELL.** The reduction is polynomial-time and
preserves the decision on every bit string. NP-hardness of FREECELL is part of Theorem 46 of the
source; the reduction here, from MONOTONE 3-SAT, is constructed for this formalisation.

Source: [M. Helmert, *Complexity results for standard benchmark domains in planning*
(Theorem 46)][helmert2003complexity]. -/
public theorem monotoneThreeSat_polyManyOneRed_freeCell :
    Cslib.Complexity.PolyManyOneRed MonotoneThreeSat.monotoneThreeSatDec freeCellDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim badTask reduce),
    (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          FrameLoop.polyDecodable_bool)))) raw_reduce badTask).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases e : bitDecode (α := MonotoneThreeSatInstance) x with
  | none =>
    simp only [monotoneThreeSatDec, freeCellDec, e, Option.elim_none, bitDecode_bitEncode]
    simp [badTask_not_wellFormed]
  | some I =>
    simp only [monotoneThreeSatDec, freeCellDec, e, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (reduce_correct I)

end MetaMathlibExt.Complexity.NPComplete.FreeCell
