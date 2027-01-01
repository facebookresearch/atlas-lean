/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-! # Report sets of sliding tape conjunctions -/

@[expose] public section
namespace ErodeTape
open Finset

/-- **A report is positive exactly when every cell in its forward window is marked.**
The tape is indexed by natural addresses. Its set of marked cells need not be finite.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed tape cells. The conjunction readout is local. Defined here. -/
def Full (k : Nat) (X : Set Nat) (s : Nat) := ∀ t,s≤t → t<s+k → t ∈ X

/-- **For positive window width $k$, finite conjunction reports are feasible exactly
when nearby positive runs have no hole.**
A gap between distinct positive runs must contain at least the window width many
negative starts. For feasible reports, the union of the reported positive windows is
the least realizing tape. All other preimages may add marks provided every negative
window retains a hole. In particular an empty report set has the empty tape as its
least preimage.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape cells. The image and least-preimage law are local. Proved here. -/
theorem image {k : Nat} (pos : 0 < k) (Y : Finset Nat) :
    let D : Set Nat := {t | ∃ a ∈ Y,a≤t ∧ t<a+k}
    let fits := fun X : Set Nat => ∀ s,Full k X s ↔ s ∈ Y
    let closed' := ∀ a ∈ Y,∀ b ∈ Y,a<b → b≤a+k → ∀ s,a≤s → s≤b → s ∈ Y
    ((∃ X,fits X) ↔ closed') ∧ (closed' → IsLeast {X | fits X} D) ∧
      ∀ X,fits X ↔ D ⊆ X ∧ ∀ s,s ∉ Y → ∃ t,s≤t ∧ t<s+k ∧ t ∉ X := by
  classical
  intro D fits closed'
  have within s (m : s ∈ Y) : Full k D s := fun t a b => ⟨s,m,a,b⟩
  have classify X : fits X ↔ D ⊆ X ∧ ∀ s,s ∉ Y → ∃ t,s≤t ∧ t<s+k ∧ t ∉ X := by
    constructor
    · intro ok; refine ⟨?_,?_⟩
      · rintro t ⟨s,m,a,b⟩; exact (ok s).2 m t a b
      · intro s sm; have h := mt (ok s).1 sm; simpa [Full] using h
    · rintro ⟨sub,no⟩ s; constructor
      · intro full; by_contra bad; obtain ⟨t,l,r,absent⟩ := no s bad; exact absent (full t l r)
      · intro m t l r; exact sub (within s m t l r)
  have least (ok : closed') : fits D := by
    intro s; refine ⟨?_,within s⟩; intro full; by_contra bad
    obtain ⟨u,um,us,ul⟩ := full s le_rfl (by omega)
    let L := Y.filter (· ≤ s); have ne : L.Nonempty := ⟨u,mem_filter.mpr ⟨um,us⟩⟩
    let a := L.max' ne; have am := mem_filter.mp (max'_mem L ne)
    have au : u≤a := le_max' L u (mem_filter.mpr ⟨um,us⟩)
    have lt : a<s := lt_of_le_of_ne am.2 (fun e => bad (e ▸ am.1))
    obtain ⟨b,bm,ba,bb⟩ := full (a+k) (by omega) (by omega)
    have greater : s<b := by
      by_contra! le; have h : b≤a := le_max' L b (mem_filter.mpr ⟨bm,le⟩); omega
    exact bad (ok a am.1 b bm (by omega) ba s lt.le greater.le)
  refine ⟨⟨?_,fun ok => ⟨D,least ok⟩⟩,fun ok => ⟨least ok,fun X h => ((classify X).1 h).1⟩,classify⟩
  rintro ⟨X,ok⟩ a am b bm _ near s as' sb; apply (ok s).1; intro t l r
  by_cases h : t<a+k
  · exact (ok a).2 am t (by omega) h
  · exact (ok b).2 bm t (by omega) (by omega)

end ErodeTape
