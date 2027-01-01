/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.RectangularDeletion.Sheets
import Mathlib.Tactic

/-!
# Recognizing connectedness of all factors from one rectangular deletion
-/

public section
open Set Function
namespace Topology.RectangularDeletion

variable {ι : Type*} {X : ι → Type*} {C A : ∀ i, Set (X i)}

variable [∀ i, TopologicalSpace (X i)]

lemma projection_section (two : ∃ i ∈ active C A, ∃ j ∈ active C A, i ≠ j)
    (ne : ∀ i, (C i).Nonempty) (k : ι) : ∃ s : X k → ∀ i, X i,
      Continuous s ∧ MapsTo s (C k) (univ.pi C \ univ.pi A) ∧ ∀ v, s v k = v := by
  classical
  obtain ⟨i, hi, j, hj, neq⟩ := two; choose b hb using ne
  have escape : ∃ l ≠ k, (C l \ A l).Nonempty := by
    by_cases e : i = k
    · exact ⟨j, e ▸ neq.symm, hj⟩
    · exact ⟨i, e, hi⟩
  obtain ⟨l, hl, v, hv, out⟩ := escape
  refine ⟨fun z => update (update b l v) k z, continuous_const.update k continuous_id, ?_,
    fun z => by simp⟩
  intro z hz; refine ⟨?_, fun h => out (by simpa [update_of_ne hl] using h l trivial)⟩
  have mem : b ∈ univ.pi C := fun j _ => hb j
  exact (update_mem_pi_iff_of_mem ((update_mem_pi_iff_of_mem mem).mpr (fun _ => hv))).mpr
    (fun _ => hz)

/-- **A box complement with two escape coordinates detects connectedness of every factor set.**
Remove a product of arbitrary subsets from a product of sets $C_i$. If at least two distinct
$C_i$ contain an outside value, the remainder is connected exactly when every $C_i$ is
connected. It is path-connected exactly when every $C_i$ is path-connected. Indices may be
infinite; an empty factor makes both corresponding connectedness claims false.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problem 20.39, printed p. 111. -/
theorem factor_iff (two : ∃ i ∈ active C A, ∃ j ∈ active C A, i ≠ j) :
    (IsConnected (univ.pi C \ univ.pi A) ↔ ∀ i, IsConnected (C i)) ∧
    (IsPathConnected (univ.pi C \ univ.pi A) ↔ ∀ i, IsPathConnected (C i)) := by
  have image (m : (univ.pi C \ univ.pi A).Nonempty) (k : ι) :
      (fun z : ∀ j, X j => z k) '' (univ.pi C \ univ.pi A) = C k := by
    obtain ⟨x, hx⟩ := m
    obtain ⟨s, _, sub, h⟩ := projection_section two (fun i => ⟨x i, hx.1 i trivial⟩) k
    exact Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz.1 k trivial)
      (fun v hv => ⟨s v, sub hv, h v⟩)
  constructor
  · constructor
    · intro h i; exact image h.1 i ▸ h.image _ (continuous_apply i).continuousOn
    · intro hc; have two' := two; obtain ⟨k, _, _⟩ := two; obtain ⟨v, hv⟩ := (hc k).1
      obtain ⟨s, _, sub, _⟩ := projection_section two' (fun i => (hc i).1) k
      exact ⟨⟨s v, sub hv⟩, preconnected (fun i => (hc i).2) two'⟩
  · exact ⟨fun h i => image h.nonempty i ▸ h.image (continuous_apply i),
      fun h => path_connected h two⟩

end Topology.RectangularDeletion
