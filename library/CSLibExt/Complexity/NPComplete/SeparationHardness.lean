/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SeparationDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Complexity.NPComplete.L21LabelingSatDecPolyManyOneRedL21Labeling
import CSLibExt.Computability.Complexity.Basic
import Mathlib.Data.List.FinRange
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to SEPARATION

The reduction goes through undirected Hamiltonian path and only needs the separation bound 1.
A layout respects this bound when no edge joins two vertices in consecutive positions. So the
layouts that respect it for the complement of a graph are the Hamiltonian paths of the graph.
The reduction from Hamiltonian path at this bound is credited to Z. Miller and D. Pritikin,
*On the separation number of a graph*, Networks 19 (1989), 651-666.

`L21Labeling.validatedComplement` writes the complement in polynomial time although the vertex
count is binary: for a malformed graph, or one with too many vertices for its edges to join them
in a path, it returns the graph without vertices. That graph has a layout for every bound, so the
reduction sets its bound to 0, which SEPARATION does not allow.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Separation

open Bandwidth (BandwidthInstance)
open BitstringEncoding (bitDecode)
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible
  hamiltonianPathUndirectedDec satDec_polyManyOneRed_hamiltonianPathUndirected)
open L21Labeling (validatedComplement validatedComplement_spec polyValidatedComplement)
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The positions in a layout are distinct, so two of them are more than 1 apart unless one
-- directly follows the other.
private theorem layout_iff {n : ℕ} {es : List (ℕ × ℕ)} (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    SeparationFeasible (n, es, 1) ↔ ∃ r : Fin n → Fin n, Function.Injective r ∧
      ∀ u v : Fin n, (u.val, v.val) ∈ es →
        (r u).val + 1 ≠ (r v).val ∧ (r v).val + 1 ≠ (r u).val := by
  constructor
  · rintro ⟨perm, hp, h⟩
    have mem (v : Fin n) : v.val ∈ perm := hp.mem_iff.mpr (List.mem_range.mpr v.isLt)
    refine ⟨fun v => ⟨perm.idxOf v.val, by
      simpa [hp.length_eq] using List.idxOf_lt_length_of_mem (mem v)⟩,
      fun u v huv => Fin.ext ((List.idxOf_inj (mem u)).mp (Fin.val_eq_of_eq huv)),
      fun u v huv => ?_⟩
    have := h _ huv
    simp only [Nat.dist] at this
    dsimp only
    omega
  · rintro ⟨r, hr, h⟩
    let σ : Equiv.Perm (Fin n) := .ofBijective r (Finite.injective_iff_bijective.mp hr)
    let perm := (List.finRange n).map (Fin.val ∘ σ.symm)
    have idx (v : Fin n) : perm.idxOf v.val = (r v).val := by
      have hv : (· == v.val) ∘ Fin.val ∘ σ.symm = (· == r v) := by
        funext j
        rw [Bool.eq_iff_iff]
        simp [Fin.val_inj, Equiv.symm_apply_eq, σ]
      rw [List.idxOf, List.findIdx_map, hv]
      exact List.idxOf_finRange (r v)
    refine ⟨perm, ?_, fun e hm => ?_⟩
    · have := (Equiv.Perm.map_finRange_perm σ.symm).map Fin.val
      rwa [List.map_map, List.map_coe_finRange_eq_range] at this
    · obtain ⟨huv, hv⟩ := he e hm
      let u : Fin n := ⟨e.1, huv.trans hv⟩
      let v : Fin n := ⟨e.2, hv⟩
      have hd := h u v hm
      have hne : (r u).val ≠ (r v).val := fun h => huv.ne (Fin.val_eq_of_eq (hr (Fin.ext h)))
      change 1 < Nat.dist (perm.idxOf u.val) (perm.idxOf v.val)
      rw [idx, idx, Nat.dist]
      omega

private def reduce (g : HamiltonianPathUndirectedInstance) : BandwidthInstance :=
  let c := validatedComplement g
  (c.1, c.2, if 0 < c.1 then 1 else 0)

private theorem reduce_correct (g : HamiltonianPathUndirectedInstance) :
    (HamiltonianPathUndirected.WellFormed g ∧ HamiltonianPathUndirectedFeasible g) ↔
      WellFormed (reduce g) ∧ SeparationFeasible (reduce g) := by
  obtain ⟨-, hd, hm, hp⟩ := validatedComplement_spec g
  have he : ∀ e ∈ (validatedComplement g).2, e.1 < e.2 ∧ e.2 < (validatedComplement g).1 :=
    fun e h => ⟨((hm _ _).mp h).1, ((hm _ _).mp h).2.1⟩
  rw [hp]
  by_cases hn : 0 < (validatedComplement g).1
  · have hw : WellFormed (reduce g) :=
      ⟨⟨hd, fun e h => ⟨(he e h).1.trans (he e h).2, (he e h).2, (he e h).1.ne,
        fun h' => (he e h).1.asymm (he _ h').1⟩⟩, by simp [reduce, hn]⟩
    rw [and_iff_right hn, and_iff_right hw, ← layout_iff he]
    simp [reduce, hn]
  · exact iff_of_false (fun h => hn h.1) fun h => by simpa [reduce, hn] using h.1.2

private theorem polyReduce : PolyRaw reduce := by
  have hn : PolyRaw fun g => (validatedComplement g).1 :=
    ((polyValidatedComplement.comp .fst).comp .length).congr fun _ => List.length_range
  have hk := PolyRaw.ite (((PolyRaw.const 0).pair hn).comp .natLt) (.const 1) (.const 0)
  exact hn.pair ((polyValidatedComplement.comp .snd).pair (hk.congr fun _ => by simp))

/-- **SAT reduces to SEPARATION.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Leung, Vornberger and Witthoff (1984); Miller and Pritikin
(1989); Garey and Johnson (1979), [GT40] (the dual problem). -/
public theorem satDec_polyManyOneRed_separation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec separationDec := by
  refine .trans satDec_polyManyOneRed_hamiltonianPathUndirected ?_
  have hf := PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    polyReduce (0, [], 0)
  refine ⟨_, hf.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [hamiltonianPathUndirectedDec, separationDec, hx, WellFormed]
  | some g => simp [hamiltonianPathUndirectedDec, separationDec, hx, reduce_correct g]

end MetaMathlibExt.Complexity.NPComplete.Separation
