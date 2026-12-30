/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.FirstExitWalk
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! # Vertices separated from the exterior of a finite set -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph

variable {V : Type*} (H : SimpleGraph V) (L : Finset V)

/-- **Escape from a finite set.** A vertex escapes when it is connected to a vertex outside the
given set. This includes every exterior vertex, by the walk of length $0$.

Source: Local definition for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
def Escapes (x : V) : Prop := ∃ y ∉ L, H.Reachable x y

/-- **Vertices separated from the exterior.** Take precisely the vertices of $L$ that cannot
reach its complement in the given graph.

Source: Local definition for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
noncomputable def dryVertices : Finset V := by
  classical
  exact L.filter (fun x => ¬Escapes H L x)

variable {H L} in
/-- **Membership in the separated set.** A vertex is in the separated set if and only if it
does not escape, whether or not one already knows that it is in $L$.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem mem_dryVertices {x : V} : x ∈ dryVertices H L ↔ ¬Escapes H L x := by
  classical
  rw [dryVertices, Finset.mem_filter]
  exact and_iff_right_of_imp fun h => of_not_not (fun hn => h ⟨x, hn, .refl x⟩)

/-- **Separated vertices stay inside.** The separated set is contained in the finite set $S$.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem dryVertices_subset : dryVertices H L ⊆ L := by
  classical
  exact Finset.filter_subset _ _

/-- **The cut of the separated set is closed.** No edge joins a vertex in the separated set $D$
to a vertex in its complement $D^{\mathrm c}$.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem no_adj_of_dry {x y : V} (hx : x ∈ dryVertices H L) (hy : y ∉ dryVertices H L) :
    ¬H.Adj x y := by
  classical
  obtain ⟨t, ht, hyt⟩ := of_not_not (mt mem_dryVertices.mpr hy)
  exact fun hxy => mem_dryVertices.mp hx ⟨t, ht, hxy.reachable.trans hyt⟩

/-- **Editing internal edges does not change separation.** If $S$ is exactly the set separated
from the exterior in one graph, changing only edges whose two endpoints lie in $S$ preserves
that separated set.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem dryVertices_eq_of_agree {J : SimpleGraph V} {S : Finset V} (hS : dryVertices H L = S)
    (hag : ∀ a b, (a ∉ S ∨ b ∉ S) → (H.Adj a b ↔ J.Adj a b)) : dryVertices J L = S := by
  classical
  have hsub : S ⊆ L := hS ▸ dryVertices_subset H L
  have hstay {x y : V} (p : H.Walk x y) (hy : y ∉ L) : ∀ z ∈ p.support, z ∉ S := by
    intro z hz hzin
    exact mem_dryVertices.mp (hS ▸ hzin : z ∈ dryVertices H L)
      ⟨y, hy, (p.dropUntil z hz).reachable⟩
  have transfer {x y : V} (p : H.Walk x y) (havoid : ∀ z ∈ p.support, z ∉ S) : J.Reachable x y := by
    induction p with
    | nil => exact .refl _
    | @cons a b c h p ih =>
      have ha : a ∉ S := havoid a (by simp)
      exact ((hag _ _ (Or.inl ha)).mp h).reachable.trans
        (ih (fun z hz => havoid z (by simp [hz])))
  ext x
  rw [mem_dryVertices]
  constructor
  · intro hx
    by_contra hxs
    have hout : Escapes H L x := of_not_not (mt mem_dryVertices.mpr (hS ▸ hxs))
    obtain ⟨y, hy, ⟨p⟩⟩ := hout
    exact hx ⟨y, hy, transfer p (hstay p hy)⟩
  · rintro hxs ⟨y, hy, ⟨p⟩⟩
    obtain ⟨a, b, _, hab, _, ha, hb, _, _⟩ :=
      split_first_exit p (S : Set V) hxs (fun hys => hy (hsub hys))
    exact no_adj_of_dry H L (hS ▸ ha) (hS ▸ hb) ((hag _ _ (Or.inr hb)).mpr hab)

attribute [inherit_doc dryVertices] dryVertices.eq_1

end MathlibExt.Probability.PercolationLocality
