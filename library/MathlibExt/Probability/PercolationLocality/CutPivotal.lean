/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.WindowEscape
public import MathlibExt.Probability.PercolationLocality.CylinderPivotal

/-! # Boundary bonds pivotal for escape on a fixed surface event -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph StatMech MeasureTheory

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

private theorem inner_subset_window {S L : Finset V} (h : S ⊆ L) :
    S.sym2 ⊆ escapeWindow G L := by
  classical
  intro i hi
  exact Finset.mem_union_left _
    (Finset.mem_sym2_iff.mpr fun x hx => h (Finset.mem_sym2_iff.mp hi x hx))

omit [G.LocallyFinite] in
private theorem windowGraph_mono {F : Finset (Sym2 V)} {ω η : Sym2 V → Bool} (hle : ω ≤ η) :
    windowGraph G F ω ≤ windowGraph G F η := by
  intro a b h
  obtain ⟨hg, hw, hf⟩ := mem_window_edges.mp (show s(a,b) ∈ (windowGraph G F ω).edgeSet from h)
  exact mem_window_edges.mpr ⟨hg, le_antisymm (Bool.le_true _) (hw ▸ hle s(a,b)), hf⟩

/-- **Closed pivotal boundary bonds.** On the event that $S$ is the separated set inside $L$,
if $o\in S$ reaches the inner endpoint of a boundary edge using bonds of $S$, that edge is
closed and pivotal for escape from $L$ in the escape window.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem cut_boundary_pivotal [DecidableEq V] {L S : Finset V} (hSL : S ⊆ L) {o : V} (ho : o ∈ S)
    {e : V × V} (he : e ∈ boundaryPairs G S) :
    windowConnection G S.sym2 o e.1 ∩ cutEvent G (escapeWindow G L) L S ⊆
      closedPivotal (windowEscape G (escapeWindow G L) L o) s(e.1,e.2) := by
  classical
  let F := escapeWindow G L
  let i := s(e.1,e.2)
  intro ω hω
  obtain ⟨hx, hG, hy⟩ := mem_boundaryPairs.mp he
  have hcut : dryVertices (windowGraph G F ω) L = S := hω.2
  have hF : i ∈ F := boundary_mem_escapeWindow G hSL he
  have hclosed : ω i = false := by
    cases h : ω i with
    | false => rfl
    | true =>
      exact (no_adj_of_dry _ L (hcut ▸ hx) (hcut ▸ hy)
        (mem_window_edges.mpr ⟨show i ∈ G.edgeSet from hG, h, hF⟩)).elim
  have hforce : setClosed i ω = ω := by
    funext j
    by_cases h : j = i
    · subst j; simpa only [setClosed_self] using hclosed.symm
    · exact setClosed_of_ne h ω
  have hle : windowGraph G F ω ≤ windowGraph G F (setOpen i ω) := by
    apply windowGraph_mono
    intro j
    by_cases h : j = i
    · subst j; simp
    · rw [setOpen_of_ne h]
  refine ⟨(isPivotal_iff_of_isIncreasing (windowEscape_increasing G F L o) ω).mpr ⟨?_, ?_⟩, hclosed⟩
  · rw [hforce]
    exact mem_dryVertices.mp (hcut ▸ ho : o ∈ dryVertices (windowGraph G F ω) L)
  · have hpre : (windowGraph G F ω).Reachable o e.1 :=
      windowConnection_mono G o e.1 (inner_subset_window G hSL) hω.1
    obtain ⟨t, ht, hw⟩ := of_not_not (mt mem_dryVertices.mpr
      (hcut ▸ hy : e.2 ∉ dryVertices (windowGraph G F ω) L))
    have hadj : (windowGraph G F (setOpen i ω)).Adj e.1 e.2 :=
      mem_window_edges.mpr ⟨hG, setOpen_self i ω, hF⟩
    exact ⟨t, ht, (hpre.mono hle).trans (hadj.reachable.trans (hw.mono hle))⟩

end MathlibExt.Probability.PercolationLocality
