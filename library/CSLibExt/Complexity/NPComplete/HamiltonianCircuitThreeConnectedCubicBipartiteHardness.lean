/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Connected
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Emit

/-!
# Hardness of Hamiltonian circuit on 3-connected cubic bipartite graphs

Close the directed Hamiltonian path instance through one extra vertex. A pair of
selectors at each vertex chooses its incoming and outgoing arcs. The extra links for
connectivity use the forbidden terminal of a two-copy fragment.

## References

* T. Akiyama, T. Nishizeki and N. Saito, *NP-completeness of the Hamiltonian cycle problem for
  bipartite graphs*, Journal of Information Processing 3(2) (1980), 73–76 (not read; unverified).
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT37] (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

private theorem valid {k : ℕ} (hk : 2 ≤ k) (arc : ℕ → ℕ → Bool) : WellFormed (render k arc) := by
  have pos : 0 < k := by omega
  exact ⟨Layout.simple pos arc, Layout.connected hk arc, Layout.regular pos arc,
    Layout.bipartite pos arc⟩

/-- **SAT reduces to HAMILTONIAN CIRCUIT on 3-connected cubic bipartite graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Akiyama, Nishizeki and Saito (1980); Garey and Johnson
(1979), [GT37]. -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitThreeConnectedCubicBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitThreeConnectedCubicBipartiteDec := by
  obtain ⟨f, hf, he⟩ := Emit.transducer
  refine ⟨f ∘ reduceHam, isPolyTime_reduceHam.comp hf, fun x => ?_⟩
  have hr : ∃ s t n es, reduceHam x = Path.encodeP s t n es ∧ s < n ∧ t < n := by
    unfold reduceHam
    split
    · refine ⟨_, _, _, _, show toHam _ = _ from rfl, Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)),
        Nat.lt_succ_self _⟩
    · exact ⟨0, 0, 2, [], rfl, by decide, by decide⟩
  obtain ⟨s, t, n, es, hx, hs, ht⟩ := hr
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, hx, he, Bool.eq_iff_iff,
    hamPathDec_encodeP, close_iff hs ht, hamiltonianCircuitThreeConnectedCubicBipartiteDec,
    bitDecode_bitEncode]
  have hn : 2 ≤ n + 1 := by omega
  simp only [decide_eq_true_eq, valid hn, true_and]
  exact Layout.tours hn _

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
