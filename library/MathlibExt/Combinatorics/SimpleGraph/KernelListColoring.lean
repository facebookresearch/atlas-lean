/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.SecondNeighborhood
public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.Combinatorics.SimpleGraph.ListColoring
import Mathlib.Order.SuccPred.ENat

/-!
# List coloring from kernels

The kernel is specified by its vertex set in the original digraph, even when it is a kernel of
an induced subdigraph. This lets an application such as a line-graph coloring use the original
vertices throughout. To color from lists, give one color to a kernel among the vertices offering
that color. Every other vertex that loses a color loses an out-neighbor as well.
-/

namespace Digraph

variable {V : Type*} (D : Digraph V)

/-- **Kernel on a vertex set.** A kernel of the digraph induced on $S$ is a subset $K$ of $S$
with no arc between its members. Each vertex in $S\setminus K$ sends an arc to some member of $K$.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §5.4, p. 137, definition before Lemma 5.4.3,
[Chapter 5](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=15).
-/
@[expose] public def IsKernelOn (S K : Set V) : Prop :=
  K ⊆ S ∧ (∀ u ∈ K, ∀ v ∈ K, ¬ D.Adj u v) ∧ ∀ u ∈ S, u ∉ K → ∃ v ∈ K, D.Adj u v

variable {D} in
/-- **A kernel on a nonempty vertex set is nonempty.** If $S$ contains a vertex, so does each
kernel of the digraph induced on $S$.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §5.4, p. 137, observation before Lemma 5.4.3,
[Chapter 5](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=15).
-/
public theorem IsKernelOn.nonempty {S K : Set V} (hk : D.IsKernelOn S K) (hs : S.Nonempty) :
    K.Nonempty := by
  obtain ⟨v, hv⟩ := hs
  by_cases h : v ∈ K
  · exact ⟨v, h⟩
  · obtain ⟨w, hw, _⟩ := hk.2.2 v hv h
    exact ⟨w, hw⟩

/-- **Kernel-perfect digraph.** A digraph $D$ is kernel-perfect when each choice of a vertex
set $S$ admits a kernel in the digraph induced by $S$.

Sources:
- Ian Gossett, *A Note on Kernel-Perfect Orientations and DP-Colorings from Derangement
  Assignments*, [§2.1, Definition 3, p. 2](https://arxiv.org/pdf/2407.10007v1#page=2),
  defines kernel-perfectness by the existence of a kernel on every induced subdigraph,
  for finite loopless multidigraphs. The definition here uses the same condition without
  assuming finiteness or excluding loops.
- Jessica McDonald, *On Galvin orientations of line graphs and list-edge-colouring*,
  §1, p. 2, definitions before Lemma 1. -/
@[expose] public def IsKernelPerfect : Prop := ∀ S : Set V, ∃ K, D.IsKernelOn S K

end Digraph

namespace SimpleGraph

open Finset Digraph.SecondNeighborhood

variable {V C : Type*} {G : SimpleGraph V} {D : Digraph V}

-- The induction uses only the lists on T. Coloring its subtype avoids assuming the palette
-- has a default color, even in the base case.
private lemma color_subset [DecidableRel D.Adj]
    (hD : ∀ ⦃x y⦄, G.Adj x y → D.Adj x y ∨ D.Adj y x)
    (hk : D.IsKernelPerfect) (T : Finset V) (L : V → Finset C)
    (hL : ∀ v ∈ T, (T.filter (D.Adj v)).card < (L v).card) :
    ∃ c : T → C, (∀ v : T, c v ∈ L v.val) ∧ ∀ v w, G.Adj v.val w.val → c v ≠ c w := by
  classical
  induction T using Finset.strongInductionOn generalizing L with
  | _ T ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨a, ha⟩ := hT
      obtain ⟨i, hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hL a ha))
      let S := T.filter fun v => i ∈ L v
      obtain ⟨K, hK⟩ := hk (S : Set V)
      obtain ⟨k, hkK⟩ := hK.nonempty ⟨a, mem_filter.mpr ⟨ha, hi⟩⟩
      obtain ⟨hKS, hind, habs⟩ := hK
      let U := S.filter (· ∈ K)
      have hU {v} : v ∈ U ↔ v ∈ K :=
        ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hKS h, h⟩⟩
      have hsv {v} (h : v ∈ K) : v ∈ T ∧ i ∈ L v := mem_filter.mp (hKS h)
      have hUT : U ⊆ T := fun v hv => (hsv (hU.mp hv)).1
      let R := T \ U
      have fresh (v : V) (hv : v ∈ R) :
          (R.filter (D.Adj v)).card < ((L v).erase i).card := by
        obtain ⟨hvT, hvU⟩ := mem_sdiff.mp hv
        have hsub := filter_subset_filter (D.Adj v) (sdiff_subset (s := T) (t := U))
        have hold := hL v hvT
        by_cases h : i ∈ L v
        · obtain ⟨w, hw, hvw⟩ := habs v (mem_filter.mpr ⟨hvT, h⟩) (fun hv => hvU (hU.mpr hv))
          have hlt : (R.filter (D.Adj v)).card < (T.filter (D.Adj v)).card := by
            apply card_lt_card ((ssubset_iff_of_subset hsub).mpr ?_)
            exact ⟨w, mem_filter.mpr ⟨(hsv hw).1, hvw⟩, fun hw' =>
              (mem_sdiff.mp (mem_filter.mp hw').1).2 (hU.mpr hw)⟩
          rw [card_erase_of_mem h]
          omega
        · rw [erase_eq_of_notMem h]
          exact (card_le_card hsub).trans_lt hold
      obtain ⟨c, hc, hp⟩ := ih R (sdiff_ssubset hUT ⟨k, hU.mpr hkK⟩) (fun v => (L v).erase i) fresh
      let f (v : T) := if hv : v.val ∈ U then i else c ⟨v.val, mem_sdiff.mpr ⟨v.property, hv⟩⟩
      have memR {v : T} (h : v.val ∉ U) : v.val ∈ R := mem_sdiff.mpr ⟨v.property, h⟩
      refine ⟨f, fun v => ?_, fun v w hvw => ?_⟩
      · by_cases hv : v.val ∈ U
        · simpa [f, hv] using (hsv (hU.mp hv)).2
        · simpa [f, hv] using (mem_erase.mp (hc ⟨v.val, memR hv⟩)).2
      · by_cases hv : v.val ∈ U <;> by_cases hw : w.val ∈ U
        · rcases hD hvw with h | h
          · exact (hind _ (hU.mp hv) _ (hU.mp hw) h).elim
          · exact (hind _ (hU.mp hw) _ (hU.mp hv) h).elim
        · simpa [f, hv, hw] using (mem_erase.mp (hc ⟨w.val, memR hw⟩)).1.symm
        · simpa [f, hv, hw] using (mem_erase.mp (hc ⟨v.val, memR hv⟩)).1
        · simpa [f, hv, hw] using hp ⟨v.val, memR hv⟩ ⟨w.val, memR hw⟩ hvw
    · exact ⟨fun v => (hT ⟨v.val, v.property⟩).elim, fun v => (hT ⟨v.val, v.property⟩).elim,
        fun v => (hT ⟨v.val, v.property⟩).elim⟩

-- It suffices that the arcs cover the edges; parallel incidences may give opposite arcs.
private lemma color_from_finsets [Finite V]
    (hD : ∀ ⦃x y⦄, G.Adj x y → D.Adj x y ∨ D.Adj y x) (hk : D.IsKernelPerfect) (L : V → Finset C)
    (hL : ∀ v, outDegree D v < (L v).card) : ∃ c : G.Coloring C, ∀ v, c v ∈ L v := by
  classical
  let := Fintype.ofFinite V
  have he (v : V) : (univ.filter (D.Adj v)).card = outDegree D v := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext; simp [outNeighborhood]
  obtain ⟨f, hf, hp⟩ := color_subset hD hk univ L (fun v _ => (he v) ▸ hL v)
  exact ⟨Coloring.mk (fun v => f ⟨v, mem_univ _⟩) (fun {v w} h => hp _ _ h),
    fun v => hf ⟨v, mem_univ _⟩⟩

/-- **List coloring from a kernel-perfect orientation.** Let $D$ be a kernel-perfect orientation
of a finite simple graph $G$. Assign a set $L(v)$ of colors to each vertex $v$. If
$d_D^+(v)<|L(v)|$ at each vertex, then $G$ has a proper coloring $c$ with $c(v)\in L(v)$.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §5.4, Lemma 5.4.3, p. 137,
[Chapter 5](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=15).
-/
public theorem IsOrientation.exists_listColoring_of_kernelPerfect [Finite V]
    (hD : G.IsOrientation D.Adj) (hk : D.IsKernelPerfect) (L : V → Set C)
    (hL : ∀ v, (outDegree D v : ℕ∞) < (L v).encard) : ∃ c : G.Coloring C, ∀ v, c v ∈ L v := by
  classical
  -- Keep one more color than the outdegree at each vertex, even if the offered list is infinite.
  have small (v : V) : ∃ F : Finset C, (↑F : Set C) ⊆ L v ∧ outDegree D v < F.card := by
    have h : ((outDegree D v + 1 : ℕ) : ℕ∞) ≤ (L v).encard := by
      simpa only [Nat.cast_succ] using ENat.natCast_add_one_le_iff.mpr (hL v)
    obtain ⟨S, hs, hcard⟩ := Set.exists_subset_encard_eq h
    have hf := Set.finite_of_encard_eq_coe hcard
    refine ⟨hf.toFinset, by simpa using hs, ?_⟩
    rw [hf.encard_eq_coe_toFinset_card] at hcard
    exact (Nat.lt_succ_self _).trans_eq (Nat.cast_injective hcard).symm
  choose F hsub hsize using small
  obtain ⟨c, hc⟩ := color_from_finsets (G := G)
    (fun {_ _} h => (hD.2 _ _ h).imp And.left And.left) hk F hsize
  exact ⟨c, fun v => hsub v (hc v)⟩

/-- **Choosability under an outdegree bound.** Suppose a finite simple graph $G$ admits a
kernel-perfect orientation in which each vertex has fewer than $k$ out-neighbors. Then $G$ is
$k$-list-colorable.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., §5.4, Lemma 5.4.3, pp. 137–138,
[Chapter 5](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=15),
specialized to the uniform bound. -/
public theorem IsOrientation.isListColorable_of_kernelPerfect [Finite V] {k : ℕ}
    (hD : G.IsOrientation D.Adj) (hk : D.IsKernelPerfect) (hd : ∀ v, outDegree D v < k) :
    G.IsListColorable k := fun _ _ L hL =>
  color_from_finsets (G := G) (fun {_ _} h => (hD.2 _ _ h).imp And.left And.left) hk L
    (fun v => (hd v).trans_le (hL v))

end SimpleGraph
