/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Order.WithBotTop

/-!
# A given diagram with its original maps receives faithful zero and full endpoints

Let $F:I\to C$ be the given diagram on a preorder, with an actual natural
transformation $\iota:F\to\mathrm{const}(K)$. On
$\mathrm{WithBot}(\mathrm{WithTop}(I))$, place the zero object at the new
bottom, the same $K$ at the new top, and the same original $F(i)$ at every finite
index. Maps between finite indices are the original maps of $F$, maps to the top
are the original components of $\iota$, and maps from the bottom are zero.

The original naturality square proves functoriality at the top. If the original
diagram maps and inclusions are monic, every map of this actual extended diagram
is monic. No original object or index map is replaced.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  {I : Type w} [Preorder I] (F : I ⥤ C) (K : C)
  (ι : F ⟶ (Functor.const I).obj K)

/-- **The actual zero/full endpoint index.** For the given preorder $I$, the
extended index is $\mathrm{WithBot}(\mathrm{WithTop}(I))$: its bottom is zero,
its top is the full object, and every original $i\in I$ remains a finite index.

Source: derived here. -/
abbrev OriginalEndpointIndex (I : Type w) := WithBot (WithTop I)

/-- **The same objects at finite indices and the actual two endpoints.**

Let $C$ be a category with zero object and zero morphisms, $I$ a preorder, $F:I\to C$ the given
diagram, $K\in C$ the given full object, and $\iota:F\to\mathrm{const}(K)$ its actual natural
transformation. Write $J=\mathrm{WithBot}(\mathrm{WithTop}(I))$.

For the given $C,I,F,K,\iota$, define $F^+(⊥)=0$, $F^+(⊤)=K$ and
$F^+(i)=F(i)$ for each original finite index.

Source: derived here. -/
def originalEndpointObj : OriginalEndpointIndex I → C :=
  WithBotTop.rec 0 F.obj K

/-- **The endpoint maps are the original diagram maps and inclusions.**

Let $C$ be a category with zero object and zero morphisms, $I$ a preorder, $F:I\to C$ the given
diagram, $K\in C$ the given full object, and $\iota:F\to\mathrm{const}(K)$ its actual natural
transformation. Write $J=\mathrm{WithBot}(\mathrm{WithTop}(I))$.

For the same $C,I,F,K,\iota$, the finite map $i\to j$ is $F(i\to j)$,
the map $i\to⊤$ is $\iota_i$, every map from $⊥$ is zero, and the
map at $⊤$ is its identity. The remaining endpoint directions have no arrows.

Source: derived here. -/
def originalEndpointMap {i j : OriginalEndpointIndex I} (f : i ⟶ j) :
    originalEndpointObj F K i ⟶ originalEndpointObj F K j := by
  induction i using WithBotTop.rec with
  | bot => exact 0
  | coe i =>
    induction j using WithBotTop.rec with
    | bot => exact (WithBot.not_coe_le_bot (i : WithTop I) (leOfHom f)).elim
    | coe j => exact F.map (homOfLE (WithBotTop.coe_le_coe.mp (leOfHom f)))
    | top => exact ι.app i
  | top =>
    induction j using WithBotTop.rec with
    | bot => exact (WithBot.not_coe_le_bot (⊤ : WithTop I) (leOfHom f)).elim
    | coe j =>
      have h : (⊤ : WithTop I) ≤ (j : WithTop I) := WithBot.coe_le_coe.mp (leOfHom f)
      exact (WithTop.not_top_le_coe j h).elim
    | top => exact 𝟙 K

/-- **The actual endpoint data form a functor.**

Let $C$ be a category with zero object and zero morphisms, $I$ a preorder, $F:I\to C$ the given
diagram, $K\in C$ the given full object, and $\iota:F\to\mathrm{const}(K)$ its actual natural
transformation. Write $J=\mathrm{WithBot}(\mathrm{WithTop}(I))$.

 For the given $C,I,F,K,\iota$,
let $F^+$ be the diagram with the displayed original objects and maps. Its
finite composition law is the original law of $F$, and its finite-to-top law is
the original naturality of $\iota$.

Source: derived here. -/
def originalZeroFullEndpointFunctor : OriginalEndpointIndex I ⥤ C where
  obj := originalEndpointObj F K
  map f := originalEndpointMap F K ι f
  map_id i := by
    induction i using WithBotTop.rec with
    | bot =>
      change (0 : (0 : C) ⟶ (0 : C)) = 𝟙 (0 : C)
      exact (isZero_zero C).eq_of_src _ _
    | coe i =>
      change F.map (𝟙 i) = 𝟙 (F.obj i)
      exact F.map_id i
    | top => rfl
  map_comp {i j k} f g := by
    have topTarget {l : OriginalEndpointIndex I}
        (h : (⊤ : OriginalEndpointIndex I) ≤ l) : l = ⊤ := by
      induction l using WithBotTop.rec with
      | bot => exact (WithBot.not_coe_le_bot (⊤ : WithTop I) h).elim
      | coe l =>
        have htop : (⊤ : WithTop I) ≤ (l : WithTop I) := WithBot.coe_le_coe.mp h
        exact (WithTop.not_top_le_coe l htop).elim
      | top => rfl
    induction i using WithBotTop.rec with
    | bot =>
      exact (show IsZero (originalEndpointObj F K (⊥ : OriginalEndpointIndex I)) from
        isZero_zero C).eq_of_src _ _
    | coe i =>
      induction j using WithBotTop.rec with
      | bot => exact (WithBot.not_coe_le_bot (i : WithTop I) (leOfHom f)).elim
      | coe j =>
        have hij : i ≤ j := WithBotTop.coe_le_coe.mp (leOfHom f)
        induction k using WithBotTop.rec with
        | bot => exact (WithBot.not_coe_le_bot (j : WithTop I) (leOfHom g)).elim
        | coe k =>
          have hjk : j ≤ k := WithBotTop.coe_le_coe.mp (leOfHom g)
          change F.map (homOfLE (hij.trans hjk)) =
            F.map (homOfLE hij) ≫ F.map (homOfLE hjk)
          exact F.map_comp (homOfLE hij) (homOfLE hjk)
        | top =>
          change ι.app i = F.map (homOfLE hij) ≫ ι.app j
          have h : F.map (homOfLE hij) ≫ ι.app j = ι.app i ≫ 𝟙 K :=
            ι.naturality (homOfLE hij)
          exact (h.trans (Category.comp_id (ι.app i))).symm
      | top =>
        have hk : k = ⊤ := topTarget (leOfHom g)
        subst k
        change ι.app i = ι.app i ≫ 𝟙 K
        exact (Category.comp_id (ι.app i)).symm
    | top =>
      have hj : j = ⊤ := topTarget (leOfHom f)
      subst j
      have hk : k = ⊤ := topTarget (leOfHom g)
      subst k
      change 𝟙 K = 𝟙 K ≫ 𝟙 K
      exact (Category.id_comp (𝟙 K)).symm

/-- **Finite objects of the endpoint functor are literally original objects.**

Let $C$ be a category with zero object and zero morphisms, $I$ a preorder, $F:I\to C$ the given
diagram, $K\in C$ the given full object, and $\iota:F\to\mathrm{const}(K)$ its actual natural
transformation. Write $J=\mathrm{WithBot}(\mathrm{WithTop}(I))$.

For the same $C,I,F,K,\iota$ and $i\in I$, the finite object is exactly
$F(i)$; neither an isomorphism nor an expected-object premise is needed.

Source: derived here. -/
lemma originalZeroFullEndpointFunctor_finite_obj (i : I) :
    (originalZeroFullEndpointFunctor F K ι).obj (some (some i)) = F.obj i := rfl

/-- **Actual monic finite maps and inclusions make the extended diagram monic.**

Let $C$ be a category with zero object and zero morphisms, $I$ a preorder, $F:I\to C$ the given
diagram, $K\in C$ the given full object, and $\iota:F\to\mathrm{const}(K)$ its actual natural
transformation. Write $J=\mathrm{WithBot}(\mathrm{WithTop}(I))$.

For the same $C,I,F,K,\iota$, assume every original $F(i\to j)$ and every
original $\iota_i:F(i)\to K$ is monic. Every actual extended map is then
monic: bottom maps have zero source, top maps are identities, and all other
existing maps are the original monomorphisms.

Source: derived here. -/
lemma originalZeroFullEndpointFunctor_map_mono
    (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
    (hι : ∀ i : I, Mono (ι.app i))
    {i j : OriginalEndpointIndex I} (f : i ⟶ j) :
    Mono ((originalZeroFullEndpointFunctor F K ι).map f) := by
  induction i using WithBotTop.rec with
  | bot =>
    change Mono (0 : (0 : C) ⟶ originalEndpointObj F K j)
    exact (isZero_zero C).mono _
  | coe i =>
    induction j using WithBotTop.rec with
    | bot => exact (WithBot.not_coe_le_bot (i : WithTop I) (leOfHom f)).elim
    | coe j =>
      have hij : i ≤ j := WithBotTop.coe_le_coe.mp (leOfHom f)
      change Mono (F.map (homOfLE hij))
      exact hF (homOfLE hij)
    | top =>
      change Mono (ι.app i)
      exact hι i
  | top =>
    induction j using WithBotTop.rec with
    | bot => exact (WithBot.not_coe_le_bot (⊤ : WithTop I) (leOfHom f)).elim
    | coe j =>
      have h : (⊤ : WithTop I) ≤ (j : WithTop I) := WithBot.coe_le_coe.mp (leOfHom f)
      exact (WithTop.not_top_le_coe j h).elim
    | top =>
      change Mono (𝟙 K)
      infer_instance

end CategoryTheory
