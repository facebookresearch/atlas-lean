/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ExteriorCut

/-! # Finite determination of escape and of the separated vertex set -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation StatMech

variable {V : Type*} (G : SimpleGraph V)

/-- **Open graph of a window.** Retain exactly the open edges of $G$ that belong to the
finite edge set $F$, without removing vertices.

Source: Local definition for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
abbrev windowGraph (F : Finset (Sym2 V)) (ω : Sym2 V → Bool) : SimpleGraph V :=
  openSubgraph G ω ⊓ fromEdgeSet (F : Set (Sym2 V))

/-- **Escape window.** Take all unordered pairs inside $L$, together with all graph edges
crossing from $L$ to the complement. This window determines escape from $L$.

Source: Local definition for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
noncomputable def escapeWindow [G.LocallyFinite] (L : Finset V) : Finset (Sym2 V) := by
  classical
  exact L.sym2 ∪ (boundaryPairs G L).image (fun e => s(e.1,e.2))

/-- **Boundary bonds lie in the escape window.** Every boundary bond of $S\subseteq L$ is
in the escape window of $L$.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem boundary_mem_escapeWindow [G.LocallyFinite] {L S : Finset V} (hs : S ⊆ L)
    {e : V × V} (he : e ∈ boundaryPairs G S) : s(e.1,e.2) ∈ escapeWindow G L := by
  classical
  obtain ⟨hx, hxy, _⟩ := mem_boundaryPairs.mp he
  by_cases hy : e.2 ∈ L
  · exact Finset.mem_union_left _ (Finset.mk_mem_sym2_iff.mpr ⟨hs hx, hy⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, mem_boundaryPairs.mpr ⟨hs hx, hxy, hy⟩,
      rfl⟩)

/-- **Escape event in a window.** A configuration belongs if the open window graph connects
$x$ to the complement of the finite vertex set $L$.

Source: Local definition for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
def windowEscape (F : Finset (Sym2 V)) (L : Finset V) (x : V) : Set (Sym2 V → Bool) :=
  {ω | Escapes (windowGraph G F ω) L x}

/-- **Window escape depends on its finite bonds.** Configurations agreeing on $F$ agree on
whether $x$ can escape $L$ in the window.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem windowEscape_dependsOn (F : Finset (Sym2 V)) (L : Finset V) (x : V) :
    StatMech.DependsOn (windowEscape G F L x) (F : Set (Sym2 V)) := by
  intro ω η h
  constructor
  · rintro ⟨y, hy, hw⟩
    exact ⟨y, hy, ((windowConnection_dependsOn G F x y) ω η h).mp hw⟩
  · rintro ⟨y, hy, hw⟩
    exact ⟨y, hy, ((windowConnection_dependsOn G F x y) ω η h).mpr hw⟩

/-- **Window escape is increasing.** Opening more bonds cannot destroy a path from the root $o$
to the exterior.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem windowEscape_increasing (F : Finset (Sym2 V)) (L : Finset V) (o : V) :
    IsIncreasing (windowEscape G F L o) := by
  intro ω η h
  rintro ⟨y, hy, hreach⟩
  exact ⟨y, hy, windowConnection_increasing G F o y h hreach⟩

/-- **Surface event.** Fix the set of vertices of $L$ that cannot reach its complement using
open bonds of $F$, and require it to be exactly $S$.

Source: Local definition for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
def cutEvent (F : Finset (Sym2 V)) (L S : Finset V) : Set (Sym2 V → Bool) :=
  {ω | dryVertices (windowGraph G F ω) L = S}

/-- **The surface event ignores interior bonds.** Knowing the bonds in the window except
for pairs with both endpoints in $S$ determines whether the separated set is exactly $S$.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem cutEvent_dependsOn [DecidableEq V] (F : Finset (Sym2 V)) (L S : Finset V) :
    StatMech.DependsOn (cutEvent G F L S) ((F \ S.sym2 : Finset _) : Set (Sym2 V)) := by
  intro ω η h
  have hag {a b : V} (hab : a ∉ S ∨ b ∉ S) :
      (windowGraph G F ω).Adj a b ↔ (windowGraph G F η).Adj a b := by
    change s(a,b) ∈ (windowGraph G F ω).edgeSet ↔ s(a,b) ∈ (windowGraph G F η).edgeSet
    rw [mem_window_edges, mem_window_edges]
    by_cases hf : s(a,b) ∈ F
    · have hs : s(a,b) ∉ S.sym2 := fun h' => hab.elim
        (fun hx => hx (Finset.mk_mem_sym2_iff.mp h').1)
        (fun hy => hy (Finset.mk_mem_sym2_iff.mp h').2)
      rw [h _ (Finset.mem_sdiff.mpr ⟨hf, hs⟩)]
    · simp [hf]
  exact ⟨fun hw => dryVertices_eq_of_agree _ L hw (fun _ _ hh => hag hh),
    fun hη => dryVertices_eq_of_agree _ L hη (fun _ _ hh => (hag hh).symm)⟩

end MathlibExt.Probability.PercolationLocality
