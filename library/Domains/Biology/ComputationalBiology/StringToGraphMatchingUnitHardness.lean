/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.StringToGraphMatching
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Data.List.ToChunksUniform

/-!
# Hardness of finding a restricted matching with labels of length one

Run the unit-label matcher on Sipser's directed HAMPATH graph for a CNF formula, giving every
vertex the label `[0]` and querying the pairwise distinct word `List.range n`. On a satisfiable
formula, any compatible path is a simple path through all `n` vertices and, because nothing enters
the initial top or leaves the final top, it is a Hamiltonian path from the start vertex to the
target vertex.

To reduce in polynomial time, we strip the source and target from the HAMPATH encoding, invoke
the 3-COLOR-to-CSP encoder (`reduceCsp`) to emit an `n`-element domain list and binary-encoded
edge constraints, and use `PolyRaw` combinators (`rawToUnit`) to write that domain list's length
as `n`, drop relation tables from edges, and attach labels and query. For verifier re-encoding,
`capEnc` caps each vertex number at `(reduceHam x).length`, while the length of the vertex list
`A (satInstance x)` itself stays polynomial because the polynomial-time matcher `A` has to write
its output.
-/

namespace WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyDecode)
open MetaMathlibExt.Complexity.NPComplete.BinaryCsp (BinaryCspInstance)
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### The unit-label instance on the HAMPATH graph -/

private def unitInstance (n : ℕ) (es : List (ℕ × ℕ)) : CompatibilityInstance ℕ :=
  (n, es, List.replicate n [0], List.range n)

private theorem hasUnitLabels_unitInstance (n : ℕ) (es : List (ℕ × ℕ)) :
    HasUnitLabels (unitInstance n es) := by
  intro l hl
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl
  rfl

-- Removing the unary source and target leaves the binary-free graph encoding used by 3-COLOR.
private def skipNumber : Bits → Bits :=
  scan (fun done b => (done || !b, if done then [b] else [])) (fun _ => []) false

private theorem skipNumber_unary (n : ℕ) (r : Bits) :
    skipNumber (List.replicate n true ++ false :: r) = r := by
  induction n with
  | zero =>
    simp only [skipNumber, List.replicate_zero, List.nil_append, scan]
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan] using congrArg (List.cons b) ih
  | succ n ih => simpa [skipNumber, List.replicate_succ, scan] using ih

private def rawToUnit : BinaryCspInstance → CompatibilityInstance ℕ :=
  fun q => unitInstance q.1.length (q.2.map fun e => (e.1, e.2.1))

private theorem polyRaw_rawToUnit : PolyRaw rawToUnit := by
  have hn : PolyRaw (fun q : BinaryCspInstance => q.1.length) :=
    PolyRaw.fst.comp PolyRaw.length
  have hes : PolyRaw (fun q : BinaryCspInstance => q.2.map fun e => (e.1, e.2.1)) :=
    PolyRaw.listMap PolyRaw.snd
      (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)))
  have hlbl : PolyRaw (fun q : BinaryCspInstance => List.replicate q.1.length [0]) :=
    (PolyRaw.listMap (h := fun q : BinaryCspInstance => q.1) (f := fun _ _ => [0])
      PolyRaw.fst (PolyRaw.const [0])).congr fun q =>
      List.eq_replicate_iff.mpr ⟨by simp, by simp⟩
  have hqry : PolyRaw (fun q : BinaryCspInstance => List.range q.1.length) :=
    PolyRaw.fst.comp PolyRaw.rangeLength
  exact PolyRaw.pair hn (PolyRaw.pair hes (PolyRaw.pair hlbl hqry))

private theorem rawToUnit_cspOfGraph (n : ℕ) (es : List (ℕ × ℕ)) :
    rawToUnit (cspOfGraph n es) = unitInstance n es := by
  simp [rawToUnit, cspOfGraph, unitInstance, Function.comp_def]

open Cslib.CookLevin Cslib.Logic.LegacyPL

private def satInstance (x : Bits) : CompatibilityInstance ℕ :=
  match decodeCNF x with
  | some φ => unitInstance (hpT φ.length (hamVars φ).length + 1) (hamEdges φ)
  | none => unitInstance 2 []

private theorem polySatInstance : IsPolyTime satInstance := by
  have hskip : IsPolyTime skipNumber := polyScan _ _ _
  obtain ⟨F, hF, hFe⟩ := polyRaw_rawToUnit
  apply polyDecode
  have hraw : IsPolyTime (fun x =>
      F (reduceCsp (skipNumber (skipNumber (reduceHam x))))) :=
    (((isPolyTime_reduceHam.comp hskip).comp hskip).comp isPolyTime_reduceCsp).comp hF
  convert hraw using 2 with x
  have henc (s t n : ℕ) (es : List (ℕ × ℕ)) :
      F (reduceCsp (skipNumber (skipNumber (Path.encodeP s t n es)))) =
        bitEncode (unitInstance n es) := by
    rw [Path.encodeP, skipNumber_unary, skipNumber_unary, reduceCsp, decodeE_encodeE, hFe,
      rawToUnit_cspOfGraph]
  simp only [satInstance, reduceHam]
  cases decodeCNF x with
  | none => exact (henc 0 0 2 []).symm
  | some φ => exact (henc (hpT φ.length 0) (hpT φ.length (hamVars φ).length)
      (hpT φ.length (hamVars φ).length + 1) (hamEdges φ)).symm

/-! ### Re-encoding a proposed path for the HAMPATH verifier -/

-- Cap each unary vertex at |x| so even malformed matcher outputs stay polynomial-time to encode.
private def capEnc (x : Bits) (p : List ℕ) : Bits :=
  p.flatMap fun v =>
    ((List.range x.length).flatMap fun j => if j < v then [true] else []) ++ [false]

private theorem polyCapEnc : PolyRaw (fun q : Bits × List ℕ => capEnc q.1 q.2) := by
  have hr : PolyRaw (fun r : (Bits × List ℕ) × ℕ => List.range r.1.1.length) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.rangeLength
  have hlt : PolyRaw (fun s : ((Bits × List ℕ) × ℕ) × ℕ => decide (s.2 < s.1.2)) :=
    (PolyRaw.pair PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natLt
  have hstep : PolyRaw (fun s : ((Bits × List ℕ) × ℕ) × ℕ => if s.2 < s.1.2 then [true] else []) :=
    (PolyRaw.ite hlt (PolyRaw.const [true]) (PolyRaw.const [])).congr fun s => by simp
  have hblk : PolyRaw (fun r : (Bits × List ℕ) × ℕ =>
      ((List.range r.1.1.length).flatMap fun j => if j < r.2 then [true] else []) ++ [false]) :=
    PolyRaw.append (PolyRaw.listFlatMap hr hstep) (PolyRaw.const [false])
  exact (PolyRaw.listFlatMap PolyRaw.snd hblk).congr fun q => rfl

private theorem capEnc_eq_encW (x : Bits) (p : List ℕ) (hp : ∀ v ∈ p, v ≤ x.length) :
    capEnc x p = HamVerify.encW p := by
  rw [capEnc, HamVerify.encW]
  refine List.flatMap_congr fun v hv => ?_
  have h (n : ℕ) : ((List.range n).flatMap fun j => if j < v then [true] else []) =
      List.replicate (min n v) true := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      by_cases hn : n < v
      · rw [ite_eq_left hn, min_eq_left hn.le, min_eq_left hn, List.replicate_succ']
      · rw [ite_eq_right hn, min_eq_right (by omega), min_eq_right (by omega), List.append_nil]
  rw [h, min_eq_right (hp v hv)]

/-! ### Every feasible output on a yes-instance is a Hamiltonian path -/

private theorem instance_labels (n : ℕ) (es : List (ℕ × ℕ)) :
    instanceLabel (unitInstance n es) = fun _ => [0] := by
  funext v
  change (List.replicate n [0]).getD v.val [] = [0]
  exact List.getD_replicate _ v.isLt

private theorem compatible_of_hamPath {s t n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {p : List ℕ} (hp : IsHamPath n es s t p) :
    IsCompatibleInstance (unitInstance n es) := by
  refine ⟨⟨List.length_replicate, he⟩, ?_⟩
  rw [instance_labels]
  apply (hasCompatiblePath_iff_exists_nodup_of_length_one (fun _ => rfl) List.nodup_range).2
  obtain ⟨hnd, hlen, hv, _, _, hc⟩ := hp
  refine ⟨p.pmap (fun a ha => (⟨a, ha⟩ : Fin n)) hv, ?_, ?_, ?_⟩
  · exact List.isChain_pmap_of_isChain (fun _ _ _ _ h => h.1) hc hv
  · exact hnd.pmap fun _ _ _ _ e => congrArg Fin.val e
  · simpa [unitInstance] using hlen

private theorem flatten_map_singleton_range (n : ℕ) :
    ((List.range n).map fun k => [k]).flatten = List.range n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih]

private theorem returned_path {n : ℕ} {es : List (ℕ × ℕ)}
    {p : List (Fin n)} (hp : IsCompatible (instanceGraph (unitInstance n es))
      (instanceLabel (unitInstance n es)) (List.range n) p) :
    (p.map Fin.val).Nodup ∧ (p.map Fin.val).length = n ∧
      (p.map Fin.val).IsChain (Path.arc n es) := by
  rw [instance_labels] at hp
  dsimp only [unitInstance] at hp
  obtain ⟨hc, τ, hτ, hspell⟩ := hp
  have heq : p.map τ = (List.range n).map fun k => [k] := by
    refine List.eq_of_flatten_eq_of_length_eq Nat.one_pos _ _ ?_ ?_ ?_
    · intro b hb
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
      exact hτ v
    · intro b hb
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
      rfl
    · simpa [spell, flatten_map_singleton_range] using hspell
  have hnd : (p.map τ).Nodup := by
    rw [heq]
    exact List.nodup_range.map (fun _ _ h => by simpa using h)
  refine ⟨(List.Nodup.of_map τ hnd).map Fin.val_injective, ?_, ?_⟩
  · simpa using congrArg List.length heq
  · rw [List.isChain_map]
    exact List.IsChain.imp (fun {a b} h => ⟨h, a.isLt, b.isLt⟩) hc

-- Nothing enters the initial top `hpT m 0`, and nothing leaves the final top `hpT m k`, so any
-- Hamiltonian-length path in `hamEdges φ` runs from `hpT m 0` to `hpT m k`.
private theorem forcedEndpoints (φ : CNF) {p : List ℕ}
    (hd : p.Nodup) (hl : p.length = hpT φ.length (hamVars φ).length + 1)
    (hv : ∀ v ∈ p, v < hpT φ.length (hamVars φ).length + 1)
    (hc : p.IsChain (Path.arc (hpT φ.length (hamVars φ).length + 1) (hamEdges φ))) :
    IsHamPath (hpT φ.length (hamVars φ).length + 1) (hamEdges φ)
      (hpT φ.length 0) (hpT φ.length (hamVars φ).length) p := by
  have hne : p ≠ [] := by intro he; simp [he] at hl
  have h : IsHamPath _ _ (p.head hne) (p.getLast hne) p :=
    ⟨hd, hl, hv, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne, hc⟩
  refine ⟨hd, hl, hv, ?_, ?_, hc⟩
  · have hs := mem_of_isHamPath h (Nat.lt_succ_of_le
      (hpT_mono (m := φ.length) (Nat.zero_le (hamVars φ).length)))
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hs
    cases i with
    | zero => rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, he]
    | succ i =>
      have ha := (hc.getElem i hi).1
      rw [he] at ha
      obtain ⟨j, _, hj⟩ := hamEdges_cases ha
      have := le_hpT φ.length j
      rw [hpT_zero] at hj
      rcases hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨l, _, h⟩ | ⟨l, _, h⟩ <;>
        simp only [hpR, hpT_succ] at h <;> omega
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (mem_of_isHamPath h (Nat.lt_succ_self _))
    have hlast : i = p.length - 1 := by
      by_contra hn
      have ha := (hc.getElem i (by omega)).1
      rw [he] at ha
      have hb := (EmitHam.hamEdges_bound φ _ ha).2
      rcases hpT_arc ha with h | h <;> simp only [hpR, h] at hb <;> omega
    rw [List.getLast?_eq_getElem?, ← hlast, List.getElem?_eq_getElem hi, he]

/-- **Restricted matching is not approximable with labels of length one unless P = NP** (Theorem 3).
Let `A` be a polynomial-time computable map (`IsPolyTime`) from encoded instances over `ℕ` to lists
of numbers such that, on every compatible encoded instance `i` with labels of length one, `A i`
lists the vertices of a restricted approximate matching of the query of `i`, requiring some number
of edit operations. Then `Cslib.Complexity.NP ⊆ Cslib.Complexity.P`. An approximation algorithm for
String to Graph Restricted Approximate Matching with any factor returns such a matching whenever one
exists.

Source: [R. Dondi, G. Mauri and I. Zoppis, *Complexity Issues of String to Graph Approximate
Matching* (arXiv:2001.01961v1, §3.2, Theorem 3, p. 7)][dondi2020complexityv1], which proves
inapproximability for labels of length one via Theorem 1's $h$-Path reduction; the direct
reduction from SAT via directed Hamiltonian path with uniform vertex label `[0]` is formalized
here. -/
public theorem np_subset_p_of_unitRestrictedMatchingAlgorithm
    (A : CompatibilityInstance ℕ → List ℕ) (hA : IsPolyTime A)
    (hfeas : ∀ i : CompatibilityInstance ℕ, HasUnitLabels i → IsCompatibleInstance i →
      ∃ p : List (Fin i.1), A i = p.map Fin.val ∧
        ∃ k, IsRestrictedApproxMatching (instanceGraph i) (instanceLabel i) i.2.2.2 p k) :
    Cslib.Complexity.NP ⊆ Cslib.Complexity.P := by
  let w (x : Bits) := capEnc (reduceHam x) (A (satInstance x))
  have hw : IsPolyTime w :=
    ((PolyRaw.pair (PolyRaw.of_bits isPolyTime_reduceHam)
      (PolyRaw.of_bits (polySatInstance.comp hA))).comp polyCapEnc).isPolyTime
  have heq : satDec = fun x => HamVerify.hamCheck (reduceHam x) (w x) := by
    funext x
    rw [satDec_eq_hamPathDec_reduceHam, Bool.eq_iff_iff]
    constructor
    · intro hy
      unfold w satInstance
      cases hx : decodeCNF x with
      | none => simp [reduceHam, hx, hamPathDec_noHam] at hy
      | some φ =>
        let t := hpT φ.length (hamVars φ).length
        have hy' : ∃ p, IsHamPath (t + 1) (hamEdges φ) (hpT φ.length 0) t p := by
          simpa only [reduceHam, hx, toHam, hamPathDec_encodeP] using hy
        obtain ⟨p, hp⟩ := hy'
        have he : ∀ e ∈ hamEdges φ, e.1 < t + 1 ∧ e.2 < t + 1 := by
          simpa only [Nat.lt_succ_iff] using EmitHam.hamEdges_bound φ
        obtain ⟨q, hq, hr⟩ :=
          hfeas _ (hasUnitLabels_unitInstance _ _) (compatible_of_hamPath he hp)
        have hcomp := isCompatible_iff_exists_isRestrictedApproxMatching.mpr hr
        obtain ⟨hd, hl, hc⟩ := returned_path hcomp
        have hv : ∀ v ∈ q.map Fin.val, v < t + 1 := by
          intro v h
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
          exact u.isLt
        have hbound : t + 1 ≤ (toHam φ).length := by
          rw [toHam, HamVerify.length_encodeP]
          unfold t
          omega
        simp only [reduceHam, hx]
        rw [hq, capEnc_eq_encW (toHam φ) _ (fun v h => (hv v h).le.trans hbound),
          toHam, HamVerify.hamCheck_encode]
        exact HamVerify.hamOk_iff.mpr (forcedEndpoints φ hd hl hv hc)
    · intro h
      obtain ⟨s, t, n, es, p, he, _, hp⟩ := (HamVerify.hamCheck_iff _ _).mp h
      rw [← he, hamPathDec_encodeP]
      exact ⟨p, hp⟩
  apply NPHard.NP_subset_P (L := satDec) Cslib.Complexity.CookLevin.Hardness.satDec_npHard
  rw [heq]
  exact (polyPair isPolyTime_reduceHam hw).comp isPolyTime_hamCheck

end WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
