/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactSequence
public import Mathlib.CategoryTheory.Abelian.Exact
meta import Lean.Elab.Tactic.Omega

/-!
# Kernel and cokernel compression of a cyclic exact triple

For `i : D ⟶ D`, `j : D ⟶ E` and `k : E ⟶ D`, the three consecutive
exact pairs give a canonical short exact sequence
`cokernel i ⟶ E ⟶ kernel i`. Its maps are the cokernel descent of `j`
and the kernel lift of `k`. The sequence specializes the four-arrow construction to
`i, j, k, i`.

Maps of the cyclic data induce maps of these short exact sequences through
the original kernel and cokernel maps. The induced outer comparisons detect
invertibility of the middle comparison by the short five lemma.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex.CyclicCompression

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D E : C} (i : D ⟶ D) (j : D ⟶ E) (k : E ⟶ D)
  (hij : i ≫ j = 0) (hjk : j ≫ k = 0) (hki : k ≫ i = 0)

local notation "A" => ComposableArrows.mk₄ i j k i

private theorem cyclicArrows_isComplex
    (h₀ : i ≫ j = 0) (h₁ : j ≫ k = 0) (h₂ : k ≫ i = 0) :
    ComposableArrows.IsComplex A := by
  constructor
  intro n hn
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · exact h₀
  · exact h₁
  · exact h₂

/-- The cyclic maps descend and lift to a native short complex with outer
objects the cokernel and kernel of the original endomorphism. -/
@[implicit_reducible]
def compressed : ShortComplex C :=
  ComposableArrows.middleKernelCokernelSequence A
    (by exact cyclicArrows_isComplex i j k hij hjk hki)

/-- Precomposition by the original cokernel projection recovers `j`. -/
@[reassoc]
theorem π_comp_f : cokernel.π i ≫ (compressed i j k hij hjk hki).f = j :=
  cokernel.π_desc i j hij

/-- Postcomposition by the original kernel inclusion recovers `k`. -/
@[reassoc]
theorem g_comp_ι : (compressed i j k hij hjk hki).g ≫ kernel.ι i = k :=
  kernel.lift_ι i k hki

/-- Exactness of the three original consecutive pairs makes the canonical
compressed short complex short exact. -/
theorem shortExact
    (h₁ : (ShortComplex.mk i j hij).Exact)
    (h₂ : (ShortComplex.mk j k hjk).Exact)
    (h₃ : (ShortComplex.mk k i hki).Exact) :
    (compressed i j k hij hjk hki).ShortExact := by
  have hA : ComposableArrows.Exact A :=
    { toIsComplex := cyclicArrows_isComplex i j k hij hjk hki
      exact := by
        intro n hn
        obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        · exact h₁
        · exact h₂
        · exact h₃ }
  exact ComposableArrows.middleKernelCokernelSequence_shortExact A hA

variable {D' E' : C} (i' : D' ⟶ D') (j' : D' ⟶ E') (k' : E' ⟶ D')
  (hij' : i' ≫ j' = 0) (hjk' : j' ≫ k' = 0) (hki' : k' ≫ i' = 0)
  (α : D ⟶ D') (β : E ⟶ E')
  (hi : i ≫ α = α ≫ i') (hj : j ≫ β = α ≫ j') (hk : k ≫ α = β ≫ k')

local notation "A'" => ComposableArrows.mk₄ i' j' k' i'

/-- A commuting map of the cyclic data induces the original middle map and
the canonical maps on the two outer kernel and cokernel objects. -/
def map : compressed i j k hij hjk hki ⟶ compressed i' j' k' hij' hjk' hki' :=
  let φ : A ⟶ A' := ComposableArrows.homMk₄ (f := A) (g := A') α α β α α hi hj hk hi
  ComposableArrows.middleKernelCokernelSequenceMap φ
    (by exact cyclicArrows_isComplex i j k hij hjk hki)
    (by exact cyclicArrows_isComplex i' j' k' hij' hjk' hki')

/-- The left comparison retains the original cokernel-projection square. -/
@[reassoc]
theorem π_comp_map_τ₁ :
    cokernel.π i ≫ (map i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk).τ₁ =
      α ≫ cokernel.π i' :=
  cokernel.π_desc _ _ _

/-- The right comparison retains the original kernel-inclusion square. -/
@[reassoc]
theorem map_τ₃_comp_ι :
    (map i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk).τ₃ ≫ kernel.ι i' =
      kernel.ι i ≫ α :=
  kernel.lift_ι _ _ _

/-- The induced compressed comparison preserves the identity cyclic map. -/
@[simp]
theorem map_id : map i j k hij hjk hki i j k hij hjk hki (𝟙 D) (𝟙 E)
    (by simp only [Category.comp_id, Category.id_comp])
    (by simp only [Category.comp_id, Category.id_comp])
    (by simp only [Category.comp_id, Category.id_comp]) = 𝟙 (compressed i j k hij hjk hki) := by
  apply ShortComplex.hom_ext
  · change cokernel.map i i (𝟙 D) (𝟙 D)
      (by simp only [Category.comp_id, Category.id_comp]) = 𝟙 (cokernel i)
    exact cokernel.map_id i (𝟙 D) (by simp only [Category.comp_id, Category.id_comp])
  · rfl
  · change kernel.map i i (𝟙 D) (𝟙 D)
      (by simp only [Category.comp_id, Category.id_comp]) = 𝟙 (kernel i)
    exact kernel.map_id i (𝟙 D) (by simp only [Category.comp_id, Category.id_comp])

variable {D'' E'' : C} (i'' : D'' ⟶ D'') (j'' : D'' ⟶ E'') (k'' : E'' ⟶ D'')
  (hij'' : i'' ≫ j'' = 0) (hjk'' : j'' ≫ k'' = 0) (hki'' : k'' ≫ i'' = 0)
  (α' : D' ⟶ D'') (β' : E' ⟶ E'')
  (hi' : i' ≫ α' = α' ≫ i'') (hj' : j' ≫ β' = α' ≫ j'') (hk' : k' ≫ α' = β' ≫ k'')

/-- Composing the original cyclic maps composes their canonical compressed
maps; the composite commuting equations are consequences of the original ones. -/
@[reassoc]
theorem map_comp :
    map i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk ≫
      map i' j' k' hij' hjk' hki' i'' j'' k'' hij'' hjk'' hki'' α' β' hi' hj' hk' =
    map i j k hij hjk hki i'' j'' k'' hij'' hjk'' hki'' (α ≫ α') (β ≫ β')
      (by
        calc
          i ≫ (α ≫ α') = α ≫ (i' ≫ α') := by rw [← Category.assoc, hi, Category.assoc]
          _ = α ≫ (α' ≫ i'') := by rw [hi']
          _ = (α ≫ α') ≫ i'' := (Category.assoc _ _ _).symm)
      (by
        calc
          j ≫ (β ≫ β') = α ≫ (j' ≫ β') := by rw [← Category.assoc, hj, Category.assoc]
          _ = α ≫ (α' ≫ j'') := by rw [hj']
          _ = (α ≫ α') ≫ j'' := (Category.assoc _ _ _).symm)
      (by
        calc
          k ≫ (α ≫ α') = β ≫ (k' ≫ α') := by rw [← Category.assoc, hk, Category.assoc]
          _ = β ≫ (β' ≫ k'') := by rw [hk']
          _ = (β ≫ β') ≫ k'' := (Category.assoc _ _ _).symm) := by
  apply ShortComplex.hom_ext
  · apply (cancel_epi (cokernel.π i)).1
    rw [ShortComplex.comp_τ₁, π_comp_map_τ₁_assoc, π_comp_map_τ₁,
      π_comp_map_τ₁, Category.assoc]
  · rfl
  · apply (cancel_mono (kernel.ι i'')).1
    simp only [ShortComplex.comp_τ₃, Category.assoc,
      map_τ₃_comp_ι, map_τ₃_comp_ι_assoc]

include hj hk in
/-- For exact cyclic triples, invertibility of the induced cokernel and
kernel comparisons forces invertibility of the original middle comparison. -/
theorem isIso_middle_of_isIso_outer
    (h₁ : (ShortComplex.mk i j hij).Exact)
    (h₂ : (ShortComplex.mk j k hjk).Exact)
    (h₃ : (ShortComplex.mk k i hki).Exact)
    (h₁' : (ShortComplex.mk i' j' hij').Exact)
    (h₂' : (ShortComplex.mk j' k' hjk').Exact)
    (h₃' : (ShortComplex.mk k' i' hki').Exact)
    [IsIso (cokernel.map i i' α α hi)] [IsIso (kernel.map i i' α α hi)] : IsIso β := by
  let φ := map i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk
  have : IsIso φ.τ₁ := by
    change IsIso (cokernel.map i i' α α hi)
    infer_instance
  have : IsIso φ.τ₃ := by
    change IsIso (kernel.map i i' α α hi)
    infer_instance
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ
    (shortExact i j k hij hjk hki h₁ h₂ h₃)
    (shortExact i' j' k' hij' hjk' hki' h₁' h₂' h₃')

include hi hj hk in
/-- An invertible comparison on the endomorphism object induces an invertible
comparison on the middle object of exact cyclic triples. -/
theorem isIso_middle_of_isIso_left
    (h₁ : (ShortComplex.mk i j hij).Exact)
    (h₂ : (ShortComplex.mk j k hjk).Exact)
    (h₃ : (ShortComplex.mk k i hki).Exact)
    (h₁' : (ShortComplex.mk i' j' hij').Exact)
    (h₂' : (ShortComplex.mk j' k' hjk').Exact)
    (h₃' : (ShortComplex.mk k' i' hki').Exact) [IsIso α] : IsIso β := by
  have : IsIso (cokernel.map i i' α α hi) := inferInstance
  have : IsIso (kernel.map i i' α α hi) := inferInstance
  exact isIso_middle_of_isIso_outer i j k hij hjk hki i' j' k' hij' hjk' hki'
    α β hi hj hk h₁ h₂ h₃ h₁' h₂' h₃'

end CategoryTheory.ShortComplex.CyclicCompression
