/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Native normalization of pointwise split short-complex diagrams

The first and second arrows are the natural arrows of the original diagram.
Pointwise splittings prove that the first arrow is a kernel and the second
an epimorphism. Kernel uniqueness proves naturality of the universal lift;
the supplied pointwise sections and retractions need not be natural.

The native Dold--Kan equivalence then preserves the earned short exact
sequence for the diagonal of a bisimplicial diagram of short complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w z

namespace CategoryTheory.ShortComplex

variable {J : Type w} [Category.{z} J] {C : Type u} [Category.{v} C] [Abelian C]

/-- A natural map annihilated by the diagram second arrow is annihilated at every original point. -/
theorem ofDiagram_component_zero (D : J ⥤ ShortComplex C) {T : J ⥤ C}
    (g : T ⟶ ((functorEquivalence J C).inverse.obj D).X₂)
    (hg : g ≫ ((functorEquivalence J C).inverse.obj D).g = 0) (j : J) :
    g.app j ≫ (D.obj j).g = 0 := by
  have h := NatTrans.congr_app hg j
  change g.app j ≫ (D.obj j).g = 0 at h
  exact h

/-- The universal lift is assembled from the genuine kernels in each original degree. -/
def ofDiagramKernelLift (D : J ⥤ ShortComplex C)
    (s : ∀ j, (D.obj j).Splitting) {T : J ⥤ C}
    (g : T ⟶ ((functorEquivalence J C).inverse.obj D).X₂)
    (hg : g ≫ ((functorEquivalence J C).inverse.obj D).g = 0) :
    T ⟶ ((functorEquivalence J C).inverse.obj D).X₁ := by
  let q (j : J) : T.obj j ⟶ (D.obj j).X₂ := g.app j
  let l (j : J) : T.obj j ⟶ (D.obj j).X₁ :=
    (KernelFork.IsLimit.lift' ((s j).fIsKernel) (q j)
      (ofDiagram_component_zero D g hg j)).1
  have hl (j : J) : l j ≫ (D.obj j).f = q j :=
    (KernelFork.IsLimit.lift' ((s j).fIsKernel) (q j)
      (ofDiagram_component_zero D g hg j)).2
  refine { app := l, naturality := ?_ }
  intro j j' a
  change T.map a ≫ l j' = l j ≫ (D.map a).τ₁
  let _ : Mono (D.obj j').f := (s j').shortExact.mono_f
  apply (cancel_mono (D.obj j').f).1
  have hnat := g.naturality a
  change T.map a ≫ q j' = q j ≫ (D.map a).τ₂ at hnat
  calc
    (T.map a ≫ l j') ≫ (D.obj j').f = T.map a ≫ q j' :=
      (Category.assoc _ _ _).trans (congrArg (fun x => T.map a ≫ x) (hl j'))
    _ = q j ≫ (D.map a).τ₂ := hnat
    _ = (l j ≫ (D.obj j).f) ≫ (D.map a).τ₂ :=
      congrArg (fun x => x ≫ (D.map a).τ₂) (hl j).symm
    _ = l j ≫ ((D.map a).τ₁ ≫ (D.obj j').f) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun x => l j ≫ x) (D.map a).comm₁₂.symm)
    _ = (l j ≫ (D.map a).τ₁) ≫ (D.obj j').f := (Category.assoc _ _ _).symm

/-- The natural kernel lift has its original componentwise factorization. -/
theorem ofDiagramKernelLift_fac (D : J ⥤ ShortComplex C)
    (s : ∀ j, (D.obj j).Splitting) {T : J ⥤ C}
    (g : T ⟶ ((functorEquivalence J C).inverse.obj D).X₂)
    (hg : g ≫ ((functorEquivalence J C).inverse.obj D).g = 0) :
    ofDiagramKernelLift D s g hg ≫ ((functorEquivalence J C).inverse.obj D).f = g := by
  apply NatTrans.ext
  funext j
  change (KernelFork.IsLimit.lift' ((s j).fIsKernel) (g.app j)
    (ofDiagram_component_zero D g hg j)).1 ≫ (D.obj j).f = g.app j
  simpa only [KernelFork.ι_ofι] using
    (KernelFork.IsLimit.lift' ((s j).fIsKernel) (g.app j)
      (ofDiagram_component_zero D g hg j)).2

/-- Pointwise splitting earns the kernel in the diagram category without natural splitting maps. -/
def ofDiagram_fIsKernel (D : J ⥤ ShortComplex C) (s : ∀ j, (D.obj j).Splitting) :
    IsLimit (KernelFork.ofι ((functorEquivalence J C).inverse.obj D).f
      ((functorEquivalence J C).inverse.obj D).zero) := by
  refine Fork.IsLimit.mk _
    (fun c => ofDiagramKernelLift D s c.ι (KernelFork.condition c))
    (fun c => ofDiagramKernelLift_fac D s c.ι (KernelFork.condition c)) ?_
  intro c l hl
  apply NatTrans.ext
  funext j
  let _ : Mono (D.obj j).f := (s j).shortExact.mono_f
  apply (cancel_mono (D.obj j).f).1
  have h₁ := NatTrans.congr_app hl j
  have h₂ := NatTrans.congr_app (ofDiagramKernelLift_fac D s c.ι (KernelFork.condition c)) j
  change l.app j ≫ (D.obj j).f = c.ι.app j at h₁
  change (ofDiagramKernelLift D s c.ι (KernelFork.condition c)).app j ≫ (D.obj j).f =
    c.ι.app j at h₂
  exact h₁.trans h₂.symm

/-- The exact diagram sequence is earned solely from its pointwise computed splittings. -/
theorem ofDiagram_shortExact (D : J ⥤ ShortComplex C) (s : ∀ j, (D.obj j).Splitting) :
    ((functorEquivalence J C).inverse.obj D).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (ofDiagram_fIsKernel D s)
  mono_f := ⟨fun {T} a b h => by
    apply NatTrans.ext
    funext j
    let _ : Mono (D.obj j).f := (s j).shortExact.mono_f
    have hj := NatTrans.congr_app h j
    change a.app j ≫ (D.obj j).f = b.app j ≫ (D.obj j).f at hj
    exact (cancel_mono (D.obj j).f).1 hj⟩
  epi_g := ⟨fun {T} a b h => by
    apply NatTrans.ext
    funext j
    let _ : Epi (D.obj j).g := (s j).shortExact.epi_g
    have hj := NatTrans.congr_app h j
    change (D.obj j).g ≫ a.app j = (D.obj j).g ≫ b.app j at hj
    exact (cancel_epi (D.obj j).g).1 hj⟩

end CategoryTheory.ShortComplex

namespace AlgebraicTopology.DoldKan

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Diagonal restriction followed by the native abelian Dold--Kan normalization. -/
def normalizedRowsFunctor :
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ ShortComplex C) ⥤
      ShortComplex (ChainComplex C ℕ) :=
  (Functor.whiskeringLeft SimplexCategoryᵒᵖ
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) (ShortComplex C)).obj
      (Functor.diag SimplexCategoryᵒᵖ) ⋙
    (ShortComplex.functorEquivalence SimplexCategoryᵒᵖ C).inverse ⋙
      (CategoryTheory.Abelian.DoldKan.equivalence (A := C)).functor.mapShortComplex

/-- The normalized short complex of the diagonal of `D`. -/
abbrev normalizedRows (D : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ ShortComplex C) :=
  normalizedRowsFunctor.obj D

/-- Native Dold--Kan preserves the short exact sequence already earned in the diagram category. -/
theorem normalizedRows_shortExact
    (D : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ ShortComplex C)
    (s : ∀ pq, (D.obj pq).Splitting) : (normalizedRows D).ShortExact := by
  have h := ShortComplex.ofDiagram_shortExact
    (Functor.diag SimplexCategoryᵒᵖ ⋙ D) (fun n => s (n, n))
  change (((ShortComplex.functorEquivalence SimplexCategoryᵒᵖ C).inverse.obj
    (Functor.diag SimplexCategoryᵒᵖ ⋙ D)).map
    (CategoryTheory.Abelian.DoldKan.equivalence (A := C)).functor).ShortExact
  exact h.map_of_exact (CategoryTheory.Abelian.DoldKan.equivalence (A := C)).functor

end AlgebraicTopology.DoldKan

end
