/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.HamPath
public import CSLibExt.Computability.CookLevin
public import Domains.Biology.ComputationalBiology.StringToGraphMatching
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# SAT reduces to binary string-to-graph compatibility

SAT has a polynomial-time many-one reduction to `compatibilityDec Bool` via HAMPATH.
-/

namespace Domains.Biology.ComputationalBiology.StringToGraphMatching

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-- **From a SAT input to a binary compatibility input.** Take the graph on `n` vertices of
`reduceHam` (two isolated vertices for an undecodable formula), forgetting its endpoints.
Return the canonical encoding of that graph with `n` labels of `n` false bits each and query
`binaryQuery n`.

Source: derived here by composing `reduceHam` with the construction of
`hasCompatiblePath_binaryQuery_iff`. -/
@[expose] public def satToBinaryCompatibility (x : List Bool) : List Bool :=
  let g : ℕ × List (ℕ × ℕ) := match decodeCNF x with
    | some φ => (hpT φ.length (hamVars φ).length + 1, hamEdges φ)
    | none => (2, [])
  bitEncode (g.1, g.2, List.replicate g.1 (List.replicate g.1 false), binaryQuery g.1)

/-! ### The endpoints are forced -/

private theorem isHamPath_of_forced_ends {n s t : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n)
    (he : ∀ e ∈ es, e.2 ≠ s ∧ e.1 ≠ t) (p : List ℕ) (hd : p.Nodup) (hl : p.length = n)
    (hb : ∀ v ∈ p, v < n) (hc : p.IsChain (Path.arc n es)) : IsHamPath n es s t p := by
  have hn : p ≠ [] := by intro h; simp [h] at hl; omega
  have hp : IsHamPath n es (p.head hn) (p.getLast hn) p :=
    ⟨hd, hl, hb, List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn, hc⟩
  refine ⟨hd, hl, hb, ?_, ?_, hc⟩
  · rw [List.head?_eq_some_head hn, Option.some.injEq]
    by_contra h
    exact hc.induction (· ≠ s) p (fun _ _ hxy _ => (he _ hxy.1).1) (fun _ => h)
      s (mem_of_isHamPath hp hs) rfl
  · rw [List.getLast?_eq_some_getLast hn, Option.some.injEq]
    by_contra h
    exact hc.backwards_induction (· ≠ t) p (fun _ _ hxy _ => (he _ hxy.1).2) (fun _ => h)
      t (mem_of_isHamPath hp ht) rfl

private theorem path_answer (s t n : ℕ) (es : List (ℕ × ℕ)) (hs : s < n) (ht : t < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (he : ∀ e ∈ es, e.2 ≠ s ∧ e.1 ≠ t) :
    hamPathDec (Path.encodeP s t n es) = compatibilityDec Bool
      (bitEncode (n, es, List.replicate n (List.replicate n false), binaryQuery n)) := by
  classical
  let i : CompatibilityInstance Bool :=
    (n, es, List.replicate n (List.replicate n false), binaryQuery n)
  have hw : WellFormedInstance i := ⟨List.length_replicate, hb⟩
  have hlabel : instanceLabel i = fun _ => List.replicate n false := by
    funext v
    change (List.replicate n (List.replicate n false)).getD v.val [] = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt),
      List.getElem_replicate]
  rw [Bool.eq_iff_iff, hamPathDec_encodeP]
  change _ ↔ compatibilityDec Bool (bitEncode i) = true
  simp only [compatibilityDec, bitDecode_bitEncode]
  rw [decide_eq_true_iff, IsCompatibleInstance, and_iff_right hw, hlabel]
  change _ ↔ HasCompatiblePath (instanceGraph i) (fun _ => List.replicate n false) (binaryQuery n)
  rw [hasCompatiblePath_binaryQuery_iff]
  constructor
  · rintro ⟨p, hd, hl, hp, _, _, hc⟩
    refine ⟨p.pmap (fun v h => (⟨v, h⟩ : Fin n)) hp, ?_, ?_, by simpa using hl⟩
    · exact List.isChain_pmap_of_isChain (fun _ _ _ _ h => h.1) hc hp
    · exact hd.pmap fun _ _ _ _ h => congrArg Fin.val h
  · rintro ⟨p, hc, hd, hl⟩
    refine ⟨p.map Fin.val, isHamPath_of_forced_ends hs ht he _ (hd.map Fin.val_injective)
      (by simpa using hl) ?_ ?_⟩
    · intro v hv
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
      exact u.isLt
    · exact List.isChain_map_of_isChain Fin.val (fun a b h => ⟨h, a.isLt, b.isLt⟩) hc

private theorem hamEnds (φ : CNF) (e : ℕ × ℕ) (h : e ∈ hamEdges φ) :
    e.2 ≠ hpT φ.length 0 ∧ e.1 ≠ hpT φ.length (hamVars φ).length := by
  obtain ⟨u, v⟩ := e
  obtain ⟨i, hi, ha⟩ := hamEdges_cases h
  have := hpT_add_le (m := φ.length) hi
  have := le_hpT φ.length i
  simp only [hpT_zero, hpR, hpT_succ] at ha ⊢
  rcases ha with ha | ha | ⟨l, hl, ha⟩ | ⟨j, hj, ha⟩ <;> omega

/-- **Answer preservation for the binary compatibility construction.** On every bit string,
including one that fails to decode as a CNF formula, SAT and binary compatibility on the
output of `satToBinaryCompatibility` give the same answer.

Source: derived here from `satDec_eq_hamPathDec_reduceHam` and
`hasCompatiblePath_binaryQuery_iff`. -/
public theorem satDec_eq_binaryCompatibility (x : List Bool) :
    satDec x = compatibilityDec Bool (satToBinaryCompatibility x) := by
  rw [satDec_eq_hamPathDec_reduceHam]
  unfold reduceHam satToBinaryCompatibility
  cases decodeCNF x with
  | none => exact path_answer 0 0 2 [] (by decide) (by decide) (by simp) (by simp)
  | some φ =>
    exact path_answer _ _ _ _ (Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)))
      (Nat.lt_succ_self _) (fun e h => ⟨Nat.lt_succ_of_le (EmitHam.hamEdges_bound φ e h).1,
        Nat.lt_succ_of_le (EmitHam.hamEdges_bound φ e h).2⟩) (hamEnds φ)

/-! ### Polynomial time on the encoded inputs -/

open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan)
open MetaMathlibExt.Complexity.NPComplete.BinaryCsp (BinaryCspInstance)

-- The three states read the unary source, read the unary target, then copy the graph.
private def graphSuffix : Option Bool → List Bool → List Bool :=
  scan (fun q b => match q with
    | some first => (if b then q else if first then some false else none, [])
    | none => (none, [b])) (fun _ => [])

private theorem graphSuffix_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    graphSuffix (some true) (Path.encodeP s t n es) = encodeE n es := by
  have skip (first : Bool) (k : ℕ) (r : List Bool) :
      graphSuffix (some first) (List.replicate k true ++ false :: r) =
        graphSuffix (if first then some false else none) r := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.cons_append]; exact ih
  have copy (r : List Bool) : graphSuffix none r = r := by
    induction r with
    | nil => rfl
    | cons b r ih => exact congrArg (List.cons b) ih
  simp only [Path.encodeP, skip, ↓reduceIte, Bool.false_eq_true, copy]

-- The CSP encoder supplies one domain per vertex and one constraint per arc. Only the
-- domain count and the two indices of each constraint matter, not the allowed colors.
private def binaryOfCsp (c : BinaryCspInstance) : CompatibilityInstance Bool :=
  let n := c.1.length
  (n, c.2.map (fun e => (e.1, e.2.1)), List.replicate n (List.replicate n false), binaryQuery n)

private theorem rawBinaryOfCsp : PolyRaw binaryOfCsp := by
  have hz : PolyRaw (fun xs : List (List ℕ) => List.replicate xs.length false) := by
    simpa only [List.map_const'] using PolyRaw.listMap (h := fun xs : List (List ℕ) => xs)
      (f := fun _ _ => false) PolyRaw.id (PolyRaw.const false)
  have hl : PolyRaw (fun xs : List (List ℕ) =>
      List.replicate xs.length (List.replicate xs.length false)) := by
    simpa only [List.map_const'] using PolyRaw.listMap (h := fun xs : List (List ℕ) => xs)
      (f := fun xs _ => List.replicate xs.length false) PolyRaw.id (PolyRaw.comp PolyRaw.fst hz)
  have hr := (PolyRaw.fst (α := List (List ℕ)) (β := ℕ)).comp PolyRaw.rangeLength
  have hb : PolyRaw (fun p : List (List ℕ) × ℕ => binaryBlock p.1.length p.2) :=
    PolyRaw.listMap (h := fun p : List (List ℕ) × ℕ => List.range p.1.length)
      (f := fun p j => decide (j = p.2)) hr
      (PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) PolyRaw.natEq)
  have hq : PolyRaw (fun xs : List (List ℕ) => binaryQuery xs.length) :=
    (PolyRaw.listMap (f := fun xs : List (List ℕ) => binaryBlock xs.length)
      PolyRaw.rangeLength hb).comp PolyRaw.flatten
  have he : PolyRaw (fun c : BinaryCspInstance => c.2.map fun e => (e.1, e.2.1)) :=
    PolyRaw.listMap (h := fun c : BinaryCspInstance => c.2) (f := fun _ e => (e.1, e.2.1))
      PolyRaw.snd
      (PolyRaw.comp PolyRaw.snd (PolyRaw.pair PolyRaw.fst (PolyRaw.comp PolyRaw.snd PolyRaw.fst)))
  exact PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.length)
    (PolyRaw.pair he (PolyRaw.comp PolyRaw.fst (PolyRaw.pair hl hq)))

/-- **Polynomial time for the binary compatibility construction.** The function
`satToBinaryCompatibility` on bit strings is computable in polynomial time with respect to the
canonical bitstring encoding.

Source: derived here using the graph-to-CSP encoding idea of
`Domains.Biology.ComputationalBiology.StringToGraphMatchingBinaryHardness`. -/
public theorem isPolyTime_satToBinaryCompatibility : IsPolyTime satToBinaryCompatibility := by
  obtain ⟨F, hF, henc⟩ := rawBinaryOfCsp
  have hg : IsPolyTime (graphSuffix (some true)) := polyScan _ _ _
  have path (s t n : ℕ) (es : List (ℕ × ℕ)) :
      F (reduceCsp (graphSuffix (some true) (Path.encodeP s t n es))) =
        bitEncode (n, es, List.replicate n (List.replicate n false), binaryQuery n) := by
    rw [graphSuffix_encodeP, reduceCsp, decodeE_encodeE]
    simp [henc, binaryOfCsp, cspOfGraph, Function.comp_def]
  have h : satToBinaryCompatibility = fun x => F (reduceCsp (graphSuffix (some true)
      (reduceHam x))) := by
    funext x
    unfold reduceHam satToBinaryCompatibility
    cases decodeCNF x <;> simp only [noHam, toHam, path]
  rw [h]
  exact ((isPolyTime_reduceHam.comp hg).comp isPolyTime_reduceCsp).comp hF

end Domains.Biology.ComputationalBiology.StringToGraphMatching

namespace WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted

open Domains.Biology.ComputationalBiology.StringToGraphMatching

/-- **SAT reduces to binary compatibility** (Theorem 2, hardness). There is a polynomial-time
many-one reduction (`Cslib.Complexity.PolyManyOneRed`) from SAT (`Cslib.CookLevin.satDec`) to
`compatibilityDec Bool`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2, Lemma 2 and
Theorem 2 (by reduction from h-Path). -/
public theorem polyManyOneRed_satDec_binaryCompatibilityDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (compatibilityDec Bool) :=
  ⟨satToBinaryCompatibility, isPolyTime_satToBinaryCompatibility, satDec_eq_binaryCompatibility⟩

end WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
