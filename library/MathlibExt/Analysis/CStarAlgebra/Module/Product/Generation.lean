/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Module.Generation
public import MathlibExt.Analysis.CStarAlgebra.Module.Product.Basic
public import Mathlib.Logic.Equiv.Nat

/-!
# Countable generation of binary C-star-module products

Two generating sequences are interleaved.  Density is transported through
the actual adjointable coordinate inclusions, so the theorem uses the
coefficient-inner-product product topology.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped RightActions

namespace CStarModule.IsCountablyGenerated

universe uB uE uF

variable {B : Type uB} [NonUnitalCStarAlgebra B]
variable [PartialOrder Bᵐᵒᵖ] [StarOrderedRing Bᵐᵒᵖ]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]

omit [StarOrderedRing Bᵐᵒᵖ] in
/-- Let `B` be a possibly nonunital complex C-star algebra with a partial order on `Bᵐᵒᵖ`, and let
`E` and `F` be normed right C-star modules over `B` with compatible complex normed-space
structures. Let `g : ℕ → E` be a sequence such that the complex span of all `g n <• b`
(`n : ℕ`, `b : B`) is dense in `E`, and let `C` be a closed complex subspace of `F`. If an
adjointable operator `L : E → F` satisfies `L (g n) <• b ∈ C` for all `n` and `b`, then
`L x ∈ C` for every `x : E`. -/
private lemma apply_mem_of_dense_span (L : CStarModule.AdjointableOperator B E F) {g : ℕ → E}
    (hg : Dense (Submodule.span ℂ (Set.range fun p : ℕ × B ↦ g p.1 <• p.2) : Set E))
    {C : Submodule ℂ F} (hC : IsClosed (C : Set F))
    (hgen : ∀ (n : ℕ) (b : B), L (g n) <• b ∈ C) (x : E) : L x ∈ C := by
  let U : Submodule ℂ E := Submodule.comap L.toContinuousLinearMap.toLinearMap C
  have hspan : Submodule.span ℂ (Set.range fun p : ℕ × B ↦ g p.1 <• p.2) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n, b⟩, rfl⟩
    apply Submodule.mem_comap.mpr
    change L (g n <• b) ∈ C
    rw [L.map_right_smul]
    exact hgen n b
  exact hg.induction (P := fun y : E => L y ∈ C)
    (fun _ hy => Submodule.mem_comap.mp (hspan hy))
    (hC.preimage L.toContinuousLinearMap.continuous) x

/-- Let B be a possibly nonunital complex C-star algebra and let the factors be normed right
C-star modules over B, with their coefficient-valued inner products. If E and F are countably
generated, their two-factor C-star-module product is countably generated.

Completeness of E and F is not needed. The statement for complete countably generated right
Hilbert B-modules, whose product is again a Hilbert B-module, is the special case. -/
theorem prod
    (hE : CStarModule.IsCountablyGenerated (B := B) (E := E))
    (hF : CStarModule.IsCountablyGenerated (B := B) (E := F)) :
    CStarModule.IsCountablyGenerated
      (B := B) (E := CStarModule.Product B E F) := by
  rcases hE with ⟨gE, hgE⟩
  rcases hF with ⟨gF, hgF⟩
  let g : ℕ → CStarModule.Product B E F := fun n =>
    match Equiv.natSumNatEquivNat.symm n with
    | Sum.inl k => CStarModule.Product.inl (B := B) (E := E) (F := F) (gE k)
    | Sum.inr k => CStarModule.Product.inr (B := B) (E := E) (F := F) (gF k)
  let M : Submodule ℂ (CStarModule.Product B E F) :=
    Submodule.span ℂ (Set.range fun p : ℕ × B ↦ g p.1 <• p.2)
  let C : Submodule ℂ (CStarModule.Product B E F) := M.topologicalClosure
  have hCclosed : IsClosed (C : Set (CStarModule.Product B E F)) :=
    M.isClosed_topologicalClosure
  have hgC (n : ℕ) (b : B) : g n <• b ∈ C :=
    M.le_topologicalClosure (Submodule.subset_span ⟨(n, b), rfl⟩)
  have hinl (x : E) :
      CStarModule.Product.inl (B := B) (E := E) (F := F) x ∈ C :=
    apply_mem_of_dense_span CStarModule.Product.inl hgE hCclosed
      (fun n b => by simpa [g] using hgC (Equiv.natSumNatEquivNat (Sum.inl n)) b) x
  have hinr (x : F) :
      CStarModule.Product.inr (B := B) (E := E) (F := F) x ∈ C :=
    apply_mem_of_dense_span CStarModule.Product.inr hgF hCclosed
      (fun n b => by simpa [g] using hgC (Equiv.natSumNatEquivNat (Sum.inr n)) b) x
  refine ⟨g, Submodule.dense_iff_topologicalClosure_eq_top.mpr ?_⟩
  apply top_unique
  intro x _
  have hsum := C.add_mem (hinl x.1) (hinr x.2)
  have hdecomp :
      CStarModule.Product.inl (B := B) (E := E) (F := F) x.1 +
        CStarModule.Product.inr (B := B) (E := E) (F := F) x.2 = x := by
    apply (WithCStarModule.equiv Bᵐᵒᵖ (E × F)).injective
    apply Prod.ext
    · change x.1 + 0 = x.1
      simp
    · change 0 + x.2 = x.2
      simp
  rwa [hdecomp] at hsum

end CStarModule.IsCountablyGenerated
