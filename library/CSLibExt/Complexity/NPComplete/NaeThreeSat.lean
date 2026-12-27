/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NaeThreeSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.MinOnesThreeSat
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# NOT-ALL-EQUAL 3-SAT belongs to NP

This module proves `naeThreeSat_mem_NP`: the decision problem NOT-ALL-EQUAL 3-SAT belongs to NP.

An assignment makes a clause not-all-equal exactly when it satisfies the clause and also the clause
with the polarity of every literal negated. Let $\varphi'$ be the formula $\varphi$ with every
literal negated. Then $(n, \varphi)$ is a yes-instance of NOT-ALL-EQUAL 3-SAT exactly when
$(n, \psi, n)$ is a yes-instance of MINIMUM ONES 3-SAT, where $\psi$ lists the clauses of
$\varphi$ followed by those of $\varphi'$: an assignment of $n$ variables sets at most $n$ of them
to true, and negating literals keeps clause lengths and variables, so both instances are
well-formed together. MINIMUM ONES 3-SAT belongs to NP
(`MinOnesThreeSat.minOnesThreeSat_npComplete`), and NP is closed under polynomial-time many-one
reductions (`mem_NP_of_polyManyOneRed`), so NOT-ALL-EQUAL 3-SAT belongs to NP.

The reduction works on raw bit strings. It copies the number field, writes the raw clause list
followed by its negated copy, computed by a finite-state scan mapped over the frames of clauses and
of literals (`frameMap`), and appends the number field again as the bound. Numeral payloads are
copied as they are, so noncanonical numerals decode as in the input. If the clause list is a
sequence of complete frames but some clause or literal does not decode, the output does not decode
either, as its clause list starts with the same frames. A clause list that is not a sequence of
complete frames gets the suffix `[true]` (`listRejectSuffix`), and so does an input without a
complete first frame; no sequence of complete frames ends in `true`, so neither output decodes.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NaeThreeSat

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Logic.LegacyPL Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MinOnesThreeSat (MinOnesThreeSatInstance MinOnesThreeSatFeasible minOnesThreeSatDec)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

/-! ### Not-all-equal satisfiability as minimum-ones satisfiability -/

-- The formula with the polarity of every literal negated.
private def flipCNF (φ : CNF) : CNF := φ.map (List.map fun l => (l.1, !l.2))

private theorem wellFormed_iff (n : ℕ) (φ : CNF) :
    MinOnesThreeSat.WellFormed (n, φ ++ flipCNF φ, n) ↔ WellFormed (n, φ) := by
  dsimp only [MinOnesThreeSat.WellFormed, WellFormed]
  constructor
  · intro h c hc
    exact h c (List.mem_append_left _ hc)
  · intro h c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hl, hv⟩ := h d hd
      refine ⟨by simpa using hl, fun l hl' => ?_⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl'
      exact hv m hm

-- A clause with every literal negated is satisfied exactly when some literal of the clause is not.
private theorem satisfies_flip (v : ℕ → Bool) (c : CNFClause) :
    CNFClause.Satisfies v (c.map fun l => (l.1, !l.2)) ↔ ∃ l ∈ c, ¬ CNFLiteral.Satisfies v l := by
  simp only [CNFClause.satisfies_def, CNFLiteral.satisfies_def, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, he⟩
    exact ⟨l, hl, Bool.eq_not.mp he⟩
  · rintro ⟨l, hl, he⟩
    exact ⟨_, ⟨l, hl, rfl⟩, Bool.eq_not.mpr he⟩

private theorem feasible_iff (n : ℕ) (φ : CNF) :
    MinOnesThreeSatFeasible (n, φ ++ flipCNF φ, n) ↔ NaeThreeSatFeasible (n, φ) := by
  dsimp only [MinOnesThreeSatFeasible, NaeThreeSatFeasible]
  simp only [CNF.satisfies_append]
  simp only [CNF.satisfies_def, flipCNF, List.forall_mem_map, satisfies_flip]
  constructor
  · rintro ⟨a, ha, ⟨h₁, h₂⟩, -⟩
    exact ⟨a, ha, fun c hc => ⟨h₁ c hc, h₂ c hc⟩⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩,
      ha ▸ List.length_filter_le _ _⟩

/-! ### Negating the literals of a raw clause list -/

-- The literal scan copies the raw literal `delimit p ++ [b]` and negates its last bit: state `0`
-- expects a framing bit of `p`, `1` a payload bit of `p`, `2` the polarity bit and `3` nothing.
private def litStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, true => (1, [true])
  | 0, false => (2, [false])
  | 1, c => (0, [c])
  | 2, c => (3, [!c])
  | _, c => (3, [c])

private theorem scan_litStep (p : List Bool) (b : Bool) :
    scan litStep (fun _ => []) 0 (delimit p ++ [b]) = delimit p ++ [!b] := by
  induction p with
  | nil => rfl
  | cons c p ih => simpa [delimit, scan, litStep] using ih

-- Negating every literal of a raw clause, frame by frame.
private def flipClauseRaw : List Bool → List Bool := frameMap litStep (fun _ => []) 0

-- Negating every literal of a raw clause list, frame by frame.
private def flipRaw : List Bool → List Bool :=
  frameMap (frameStep litStep (fun _ => []) 0) (fun _ => []) (false, 0)

private theorem decode_lit {l : List Bool} {a : ℕ × Bool} (h : bitDecode l = some a) :
    bitDecode (α := ℕ × Bool) (scan litStep (fun _ => []) 0 l) = some (a.1, !a.2) := by
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  obtain rfl : r = [a.2] := by
    match r, hr with
    | [b], hb => exact congrArg (fun b => [b]) (Option.some.inj hb)
  rw [scan_litStep, bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hp, Option.bind_some]
  rfl

private theorem decode_clause {b : List Bool} {c : CNFClause} (h : bitDecode b = some c) :
    bitDecode (α := CNFClause) (flipClauseRaw b) = some (c.map fun l => (l.1, !l.2)) := by
  change (undelimitBlocks b).bind (List.mapM bitDecode) = _ at h
  obtain ⟨ls, hls, hc⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hls, flipClauseRaw, frameMap_frames]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [show (ls.map fun p => delimit (scan litStep (fun _ => []) 0 p)) =
    (ls.map (scan litStep (fun _ => []) 0)).map delimit by simp,
    undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (List.mapM_eq_some_iff_forall₂.mp hc).imp fun _ _ => decode_lit

-- Appending the negated copy to a raw sequence of frames of clauses appends the negated formula,
-- and keeps every decoding failure inside the frames.
private theorem decode_formula {r : List Bool} {bs : List (List Bool)}
    (hb : undelimitBlocks r = some bs) :
    bitDecode (α := CNF) (r ++ flipRaw r) =
      (bitDecode (α := CNF) r).map (fun φ => φ ++ flipCNF φ) := by
  have hr := blocks_decode_sound hb
  have hf : flipRaw r = ((bs.map flipClauseRaw).map delimit).flatten := by
    rw [hr, flipRaw, frameMap_frames, List.map_map]
    rfl
  change (undelimitBlocks _).bind (List.mapM bitDecode) =
    ((undelimitBlocks r).bind (List.mapM bitDecode)).map _
  rw [hf, hb, hr, ← List.flatten_append, ← List.map_append, undelimitBlocks_flatten_delimit,
    Option.bind_some, Option.bind_some, List.mapM_append]
  cases hφ : bs.mapM (bitDecode (α := CNFClause)) with
  | none => rfl
  | some φ =>
    have hn : (bs.map flipClauseRaw).mapM (bitDecode (α := CNFClause)) = some (flipCNF φ) := by
      rw [List.mapM_eq_some_iff_forall₂, flipCNF, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff]
      exact (List.mapM_eq_some_iff_forall₂.mp hφ).imp fun _ _ => decode_clause
    simp [hn]

-- Every complete frame ends in `false`, so a final `true` makes a clause list undecodable.
private theorem decode_append_true (x : List Bool) : bitDecode (α := CNF) (x ++ [true]) = none := by
  have hlast (ps : List (List Bool)) : (ps.map delimit).flatten.getLast? ≠ some true := by
    induction ps with
    | nil => decide
    | cons p ps ih =>
      have hd : (delimit p).getLast? = some false := by
        clear ih
        induction p with
        | nil => simp [delimit]
        | cons b p ihp => simp [delimit, List.getLast?_cons, ihp]
      rw [List.map_cons, List.flatten_cons, List.getLast?_append, hd]
      cases h : (ps.map delimit).flatten.getLast? <;> simp_all
  change (undelimitBlocks _).bind (List.mapM bitDecode) = none
  cases h : undelimitBlocks (x ++ [true]) with
  | none => rfl
  | some ps =>
    exfalso
    apply hlast ps
    rw [← blocks_decode_sound h]
    simp

/-! ### Rejecting inputs without a complete first frame -/

-- State `0` expects a framing bit of the first frame, `1` a payload bit of it, and `2` follows
-- the first complete frame.
private def killStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [])
  | 1, _ => (0, [])
  | _, _ => (2, [])

-- `[]` after a complete first frame and `[true]` otherwise.
private def firstKill : List Bool → List Bool :=
  scan killStep (fun q => if q = 2 then [] else [true]) 0

private theorem firstKill_delimit (p r : List Bool) : firstKill (delimit p ++ r) = [] := by
  have done (u : List Bool) : scan killStep (fun q => if q = 2 then [] else [true]) 2 u = [] := by
    induction u with
    | nil => rfl
    | cons b u ih => simpa [scan, killStep] using ih
  induction p with
  | nil => simpa [firstKill, delimit, scan, killStep] using done r
  | cons c p ih => simpa [firstKill, delimit, scan, killStep] using ih

private theorem firstKill_none (x : List Bool) (h : undelimit x = none) : firstKill x = [true] := by
  induction x using undelimit.induct with
  | case1 r => simp [undelimit] at h
  | case2 b r ih =>
    have hr : undelimit r = none := by simpa [undelimit] using h
    simpa [firstKill, scan, killStep] using ih hr
  | case3 x h₁ h₂ =>
    have hx : x = [] ∨ x = [true] := by
      cases x with
      | nil => simp
      | cons b xs => cases b <;> cases xs <;> simp_all
    rcases hx with rfl | rfl <;> rfl

/-! ### The reduction -/

-- The clause-list field of the output.
private def formulaField (x : List Bool) : List Bool :=
  field false true x ++ flipRaw (field false true x) ++ listRejectSuffix (field false true x) ++
    firstKill x

private def reduce (x : List Bool) : List Bool :=
  delimit (field true false x) ++ delimit (formulaField x) ++ field true false x

private theorem polyReduce : IsPolyTime reduce := by
  have hp : IsPolyTime (field true false) := polyField true false
  have hr : IsPolyTime (field false true) := polyField false true
  have hf : IsPolyTime formulaField :=
    polyAppend (polyAppend (polyAppend hr (hr.comp (polyFrameMap _ _ _)))
      (hr.comp polyListRejectSuffix)) (polyScan _ _ _)
  exact polyAppend (polyAppend (hp.comp polyDelimit) (hf.comp polyDelimit)) hp

private theorem decode_output (p q : List Bool) :
    bitDecode (α := MinOnesThreeSatInstance) (delimit p ++ delimit q ++ p) =
      (bitDecode (α := CNF) q).map (fun φ => (decodeNat p, φ, decodeNat p)) := by
  have hp : bitDecode (α := ℕ) p = some (decodeNat p) := rfl
  rw [List.append_assoc, bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hp,
    Option.bind_some, bitDecode_prod_eq, undelimit_delimit, Option.bind_some]
  cases bitDecode (α := CNF) q <;> rfl

private theorem reduce_correct (x : List Bool) :
    naeThreeSatDec x = minOnesThreeSatDec (reduce x) := by
  unfold naeThreeSatDec minOnesThreeSatDec
  cases hx : undelimit x with
  | none =>
    have h₁ : bitDecode (α := NaeThreeSatInstance) x = none := by
      rw [bitDecode_prod_eq, hx]
      rfl
    have h₂ : bitDecode (α := MinOnesThreeSatInstance) (reduce x) = none := by
      rw [reduce, decode_output, formulaField, firstKill_none x hx, decode_append_true]
      rfl
    rw [h₁, h₂]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff x p r).mp hx
    have hd : bitDecode (α := NaeThreeSatInstance) (delimit p ++ r) =
        (bitDecode (α := CNF) r).map (fun φ => (decodeNat p, φ)) := by
      have hp : bitDecode (α := ℕ) p = some (decodeNat p) := rfl
      rw [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, hp, Option.bind_some]
    have hred : reduce (delimit p ++ r) =
        delimit p ++ delimit (r ++ flipRaw r ++ listRejectSuffix r) ++ p := by
      simp [reduce, formulaField, field_delimit, firstKill_delimit]
    rw [hd, hred, decode_output]
    cases hb : undelimitBlocks r with
    | none =>
      have hn : bitDecode (α := CNF) r = none := by
        change (undelimitBlocks r).bind _ = none
        rw [hb]
        rfl
      rw [hn, show listRejectSuffix r = [true] by simp [listRejectSuffix, hb], decode_append_true]
      rfl
    | some bs =>
      rw [show listRejectSuffix r = [] by simp [listRejectSuffix, hb], List.append_nil,
        decode_formula hb]
      cases hφ : bitDecode (α := CNF) r with
      | none => rfl
      | some φ =>
        exact decide_eq_decide.mpr (and_congr (wellFormed_iff _ _) (feasible_iff _ _)).symm

/-- **NOT-ALL-EQUAL 3-SAT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem naeThreeSat_mem_NP :
    naeThreeSatDec ∈ Cslib.Complexity.NP :=
  mem_NP_of_polyManyOneRed MinOnesThreeSat.minOnesThreeSat_npComplete.1
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.NaeThreeSat
