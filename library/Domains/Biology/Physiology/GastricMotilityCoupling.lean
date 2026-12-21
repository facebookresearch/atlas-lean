/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Electrical and second-messenger coupling in the gastric motility network

Two chains of `N` cells, interstitial cells of Cajal and smooth-muscle cells, are coupled to their
nearest neighbours within each chain and to each other cell by cell. This file defines the
neighbours of a cell in a chain, counts them, and defines the coupling currents and fluxes of the
network.

## Main definitions

* `chainNeighbours N i`: the neighbours of cell `i` in a chain of `N` cells.
* `electricalAndSecondMessengerCoupling`: the coupling map of the network, with the neighbour
  counts it relies on.

## Main results

* `card_chainNeighbours`: in a chain of at least two cells, the end cells have one neighbour and
  every other cell has two.

## Implementation notes

The declarations keep the namespace `WantedExt.Biology.GastricMotilityCouplingWanted` in which
they were stated, so their full names match the pages.

## References

* [M. A. Ahmed, S. Venugopal and R. Jung, *Engaging biological oscillators through second
  messenger pathways permits emergence of a robust gastric slow-wave during peristalsis* (Results,
  p. 6, and Methods, equations (5)–(10))][ahmed2021engaging]: the network's architecture and its
  coupling terms.
-/

@[expose] public section

namespace WantedExt.Biology.GastricMotilityCouplingWanted

open scoped BigOperators NNReal

/-- The neighbours of `i` in a chain of `N` cells without wraparound: the indices `j : Fin N` with
`j.val + 1 = i.val` or `i.val + 1 = j.val`. Lean index `i` labels cell `i.val + 1` when the cells
are numbered from 1. -/
def chainNeighbours (N : ℕ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => j.val + 1 = i.val ∨ i.val + 1 = j.val

/-- **Neighbour counts in a chain of cells.** In a chain of $N \ge 2$ cells without wraparound,
numbered $0, \dots, N - 1$, where cells $i$ and $j$ are neighbours when $j + 1 = i$ or
$i + 1 = j$, the two end cells $0$ and $N - 1$ have one neighbour each and every other cell has
two.

Source: [M. A. Ahmed, S. Venugopal and R. Jung, *Engaging biological oscillators through second
messenger pathways permits emergence of a robust gastric slow-wave during peristalsis* (Results,
p. 6)][ahmed2021engaging], which states it for the chains of the gastric motility network; the
proof is derived here. -/
theorem card_chainNeighbours {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (chainNeighbours N i).card = if i.val = 0 ∨ i.val + 1 = N then 1 else 2 := by
  have hi := i.isLt
  split_ifs with h
  · rw [Finset.card_eq_one]
    rcases h with h | h
    · refine ⟨⟨1, by omega⟩, ?_⟩
      ext j
      have := j.isLt
      simp only [chainNeighbours, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      ext j
      have := j.isLt
      simp only [chainNeighbours, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      omega
  · rw [Finset.card_eq_two]
    refine ⟨⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩, ?_, ?_⟩
    · rw [Ne, Fin.ext_iff]
      dsimp only
      omega
    · ext j
      have := j.isLt
      simp only [chainNeighbours, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega

/-- The coupling map for two chains of `N ≥ 2` ICC and smooth-muscle cells each, paired at the
same index. The tuple order is ICC electrical current, calcium flux, IP₃ flux,
SM electrical current, and paired ICC–SM current. End cells have one neighbour and
interior cells have two. Voltages are real; concentrations and the fixed coefficients
are nonnegative. Concentrations are coerced to real numbers before subtraction.

This map takes supplied state coordinates; it does not specify an initial-value problem.

Source: M. A. Ahmed, S. Venugopal and R. Jung, "Engaging biological oscillators through
second messenger pathways permits emergence of a robust gastric slow-wave during
peristalsis", PLOS Computational Biology 17(12) (2021), e1009644, Methods, Eqs. (5)–(10)
and the paragraph following Eq. (10); Results, subsection "A biologically realistic gastric
motility network (GMN) model for the stomach", the paragraph beginning "The gastric motility
network architecture consists of", and Fig 2, https://doi.org/10.1371/journal.pcbi.1009644. -/
def electricalAndSecondMessengerCoupling (N : ℕ) (hN : 2 ≤ N)
    (G G_SM P_Ca P_IP3 g_coup : ℝ≥0)
    (V U : Fin N → ℝ) (c p : Fin N → ℝ≥0) :
    { coupling : Fin N → ℝ × ℝ × ℝ × ℝ × ℝ //
      (∀ i : Fin N, (chainNeighbours N i).card =
        if i.val = 0 ∨ i.val + 1 = N then 1 else 2) ∧
      ∀ i : Fin N, coupling i =
        ((G : ℝ) * ∑ j ∈ chainNeighbours N i, (V i - V j),
         -(P_Ca : ℝ) * ∑ j ∈ chainNeighbours N i, ((c i : ℝ) - (c j : ℝ)),
         -(P_IP3 : ℝ) * ∑ j ∈ chainNeighbours N i, ((p i : ℝ) - (p j : ℝ)),
         (G_SM : ℝ) * ∑ j ∈ chainNeighbours N i, (U i - U j),
         (g_coup : ℝ) * (V i - U i)) } :=
  ⟨fun i =>
    ((G : ℝ) * ∑ j ∈ chainNeighbours N i, (V i - V j),
     -(P_Ca : ℝ) * ∑ j ∈ chainNeighbours N i, ((c i : ℝ) - (c j : ℝ)),
     -(P_IP3 : ℝ) * ∑ j ∈ chainNeighbours N i, ((p i : ℝ) - (p j : ℝ)),
     (G_SM : ℝ) * ∑ j ∈ chainNeighbours N i, (U i - U j),
     (g_coup : ℝ) * (V i - U i)),
    card_chainNeighbours hN, fun _ => rfl⟩

end WantedExt.Biology.GastricMotilityCouplingWanted
