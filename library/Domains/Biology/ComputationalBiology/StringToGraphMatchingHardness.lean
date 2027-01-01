/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.HamPathComplete
public import CSLibExt.Computability.Complexity.Karp.HamPathEnds
public import CSLibExt.Computability.Complexity.Karp.PathToCompatibilityMachine
public import Domains.Biology.ComputationalBiology.StringToGraphMatching

/-!
# SAT reduces to compatibility with labels of length one

The reduction is Sipser's SAT-to-HAMPATH map `Karp.reduceHam` followed by `Karp.convPath`, which
turns a PATH instance on `n` vertices into the compatibility instance with the same arcs, every
label `[0]` and the query `0 1 ⋯ (n - 1)`. On a well-formed instance with labels of length one and a
query of `n` distinct symbols, compatibility is the existence of a simple path through `n` vertices
(`hasCompatiblePath_iff_exists_nodup_of_length_one`), that is, of a path visiting every vertex
once. In Sipser's graph no arc enters the source and none leaves the target, so such a path is a
Hamiltonian path from the source to the target (`Karp.exists_isHamPath_toHam_iff`). Both maps run
in polynomial time (`Karp.isPolyTime_reduceHam`, `Karp.isPolyTime_convPath`).

Dondi, Mauri and Zoppis reduce from h-Path; here the reduction runs from SAT through HAMPATH.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.StringToGraphMatching

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

/-- **Compatibility of the instance of a PATH graph.** The compatibility decision problem for
labels of length one accepts the encoding of `pathToCompatibility n E` exactly when every arc of
`E` has both ends below `n` and some duplicate-free list of `n` vertices below `n` has an arc of
`E` between every two consecutive entries. -/
theorem unitCompatibilityDec_bitEncode_pathToCompatibility (n : ℕ) (es : List (ℕ × ℕ)) :
    unitCompatibilityDec (bitEncode (pathToCompatibility n es)) = true ↔
      (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
        ∃ p : List ℕ, p.Nodup ∧ p.length = n ∧ (∀ v ∈ p, v < n) ∧
          p.IsChain (Cslib.Complexity.Path.arc n es) := by
  classical
  unfold unitCompatibilityDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  have hunit : HasUnitLabels (pathToCompatibility n es) := by
    intro l hl
    rw [List.eq_of_mem_replicate hl]
    rfl
  have hσ : ∀ v : Fin n, (instanceLabel (pathToCompatibility n es) v).length = 1 := by
    intro v
    simp [instanceLabel, pathToCompatibility, List.getD_eq_getElem?_getD, v.isLt]
  have hσ' : ∀ v : Fin (pathToCompatibility n es).1,
      (instanceLabel (pathToCompatibility n es) v).length = 1 := hσ
  have hs : (pathToCompatibility n es).2.2.2.Nodup := List.nodup_range
  have key := hasCompatiblePath_iff_exists_nodup_of_length_one
    (G := instanceGraph (pathToCompatibility n es)) hσ' hs
  unfold IsCompatibleInstance WellFormedInstance
  constructor
  · rintro ⟨-, ⟨-, hwf⟩, hcp⟩
    obtain ⟨p, hpath, hnd, hlen⟩ := key.1 hcp
    refine ⟨hwf, p.map Fin.val, List.Nodup.map Fin.val_injective hnd, ?_, ?_, ?_⟩
    · rw [List.length_map, hlen]
      simp [pathToCompatibility]
    · intro v hv
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
      exact a.isLt
    · rw [List.isChain_map]
      exact List.IsChain.imp (fun a b h => And.intro h (And.intro a.isLt b.isLt))
        (hpath : List.IsChain (instanceGraph (pathToCompatibility n es)).Adj p)
  · rintro ⟨hwf, q, hnd, hlen, hlt, hc⟩
    refine ⟨hunit, ⟨?_, hwf⟩, key.2 ?_⟩
    · simp [pathToCompatibility]
    · obtain ⟨p, rfl⟩ : ∃ p : List (Fin (pathToCompatibility n es).1), p.map Fin.val = q :=
        ⟨q.attach.map fun x : {v // v ∈ q} =>
          (⟨x.1, hlt x.1 x.2⟩ : Fin (pathToCompatibility n es).1), by
          rw [List.map_map]
          exact List.attach_map_subtype_val q⟩
      rw [List.isChain_map] at hc
      rw [List.length_map] at hlen
      refine ⟨p, ?_, List.Nodup.of_map Fin.val hnd, ?_⟩
      · exact (List.IsChain.imp (fun _ _ h => And.left h) hc :
          List.IsChain (instanceGraph (pathToCompatibility n es)).Adj p)
      · rw [hlen]
        simp [pathToCompatibility]

/-- **The reduction preserves the answer.** For every bit string `x`, SAT accepts `x` exactly
when compatibility with labels of length one accepts `convPath (reduceHam x)`. -/
theorem satDec_eq_unitCompatibilityDec_convPath (x : List Bool) :
    satDec x = unitCompatibilityDec (convPath (reduceHam x)) := by
  unfold reduceHam
  split
  next φ h =>
    rw [decodeCNF_eq_some_iff] at h
    subst h
    rw [Bool.eq_iff_iff, DenseSAT.ToBinary.satDec_encodeCNF, toHam, convPath_encodeP,
      unitCompatibilityDec_bitEncode_pathToCompatibility, ← exists_isHamPath_iff_cnfSat,
      exists_isHamPath_toHam_iff]
    refine ⟨fun h => ⟨fun e he => ?_, h⟩, fun h => h.2⟩
    obtain ⟨h1, h2⟩ := EmitHam.hamEdges_bound φ e he
    exact ⟨by omega, by omega⟩
  next h =>
    rw [DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none h, noHam, convPath_encodeP,
      eq_comm, Bool.eq_false_iff, ne_eq, unitCompatibilityDec_bitEncode_pathToCompatibility]
    rintro ⟨-, p, -, hlen, -, hc⟩
    rcases p with _ | ⟨a, _ | ⟨b, p⟩⟩
    · simp at hlen
    · simp at hlen
    · rw [List.isChain_cons_cons] at hc
      exact absurd hc.1.1 (by simp)

end Domains.Biology.ComputationalBiology.StringToGraphMatching

namespace WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted

open Domains.Biology.ComputationalBiology.StringToGraphMatching

/-- **SAT reduces to compatibility with labels of length one** (Theorem 1, hardness). There is a
polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) from SAT
(`Cslib.CookLevin.satDec`) to `unitCompatibilityDec`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.1, Lemma 1 and
Theorem 1 (by reduction from h-Path). -/
theorem polyManyOneRed_satDec_unitCompatibilityDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec unitCompatibilityDec :=
  ⟨Cslib.Complexity.Karp.convPath ∘ Cslib.Complexity.Karp.reduceHam,
    Cslib.Complexity.Karp.isPolyTime_reduceHam.comp Cslib.Complexity.Karp.isPolyTime_convPath,
    satDec_eq_unitCompatibilityDec_convPath⟩

end WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
