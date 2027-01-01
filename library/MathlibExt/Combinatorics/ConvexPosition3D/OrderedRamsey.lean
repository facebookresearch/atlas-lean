/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
import MathlibExt.Combinatorics.ConvexPosition3D.FiniteRamsey

/-!
# Finite Ramsey bounds for increasing tuples

Sorting each colored subset transfers the uniform subset theorem to increasing tuples in a
finite initial segment.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

/-- **Ramsey homogeneity for increasing tuples.** Given a finite nonempty palette $C$ and
natural numbers $r,k$, some $N$ has the following property. For every coloring of ordered
$r$-tuples from $\{0,\ldots,N-1\}$, there is an increasing $k$-term sequence on which the
increasing $r$-subtuples all have one common color. -/
public theorem finite_ordered_ramsey (C : Type*) [Finite C] [Nonempty C] (r k : ℕ) :
    ∃ N, ∀ χ : (Fin r → Fin N) → C, ∃ g : Fin k → Fin N, StrictMono g ∧
      ∃ c, ∀ t : Fin r → Fin k, StrictMono t → χ (g ∘ t) = c := by
  classical
  obtain ⟨N, hN⟩ := finite_uniform_ramsey C r k
  refine ⟨N, fun χ ↦ ?_⟩
  let color (S : Finset ℕ) : C := if h : S.card = r ∧ S ⊆ Finset.range N then
    χ (fun i ↦ ⟨S.orderEmbOfFin h.1 i, Finset.mem_range.mp (h.2 (S.orderEmbOfFin_mem h.1 i))⟩)
    else Classical.ofNonempty
  obtain ⟨A, hA, hk, c, hc⟩ := hN color
  let g (i : Fin k) : Fin N :=
    ⟨A.orderEmbOfFin hk i, Finset.mem_range.mp (hA (A.orderEmbOfFin_mem hk i))⟩
  refine ⟨g, (A.orderEmbOfFin hk).strictMono, c, ?_⟩
  intro t ht
  let f := (⇑(A.orderEmbOfFin hk)) ∘ t
  have hf : StrictMono f := (A.orderEmbOfFin hk).strictMono.comp ht
  let S := Finset.univ.image f
  have hs : S.card = r := by simp [S, Finset.card_image_of_injective _ hf.injective]
  have hSA : S ⊆ A := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact A.orderEmbOfFin_mem hk _
  have hcolor := hc S (Finset.mem_powersetCard.mpr ⟨hSA, hs⟩)
  rw [show color S = _ from dite_eq_left (show S.card = r ∧ S ⊆ Finset.range N from
    ⟨hs, hSA.trans hA⟩)] at hcolor
  refine Eq.trans (congrArg χ (funext fun i ↦ Fin.ext ?_)) hcolor
  exact congrFun (Finset.orderEmbOfFin_unique hs (f := f)
    (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hf) i

end MathlibExt.Combinatorics.ConvexPosition3D
