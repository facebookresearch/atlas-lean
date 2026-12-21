/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Order.GaloisConnection.Defs

/-!
# Embedding-projection pairs of ω-complete partial orders

An embedding-projection pair from an ω-complete partial order `D` to another, `E`, is a pair of
Scott-continuous maps `e : D → E` and `p : E → D` with `p ∘ e = id` and `e ∘ p ≤ id`
(S. Abramsky and A. Jung, *Domain theory*, Handbook of Logic in Computer Science, vol. 3, 1994,
Definition 3.1.15). This file defines them over Mathlib's ω-complete partial orders and
ω-Scott-continuous maps `α →𝒄 β`, that is, monotone maps preserving suprema of ω-chains, and
proves:

* `EmbeddingProjectionPair.gc` and `EmbeddingProjectionPair.toGaloisCoinsertion`: `e` is left
  adjoint to `p`, and the pair is a Galois coinsertion; hence `e` is injective, `p` is
  surjective, each map determines the other, and on pointed orders both maps preserve `⊥`
  (Section 3.1.4);
* `EmbeddingProjectionPair.refl` and `EmbeddingProjectionPair.trans`: identities and composition;
* `ContinuousHom.arrowMap` and `EmbeddingProjectionPair.arrow`: pairs `D ⇄ E` and `D' ⇄ E'` lift
  to a pair between the ω-Scott-continuous function spaces `D →𝒄 D'` and `E →𝒄 E'`, by
  `f ↦ e' ∘ f ∘ p` and `g ↦ p' ∘ g ∘ e`, the function-space construction (Section 3.2.2)
  applied to embeddings as in Proposition 5.2.6; `EmbeddingProjectionPair.lift` is the case of
  `D →𝒄 D` and `E →𝒄 E`;
* `EmbeddingProjectionPair.arrow_refl` and `EmbeddingProjectionPair.arrow_trans`: the lifting
  preserves identities and composition.

Abramsky and Jung work with directed-complete partial orders, and their Scott-continuous maps
preserve suprema of all directed sets. Here the orders are ω-complete and the maps are only
required to preserve suprema of ω-chains, which is a weaker condition in general; the laws and
the formulas of the lifting are the same.
-/

@[expose] public section

namespace OmegaCompletePartialOrder

universe u v w u' v' w'

/-- **Embedding-projection pair.** For ω-complete partial orders `D` and `E`, an
embedding-projection pair from `D` to `E` consists of ω-Scott-continuous maps (monotone maps
preserving suprema of ω-chains) `emb : D → E` and `proj : E → D` such that `proj (emb x) = x`
for every `x` in `D` and `emb (proj y) ≤ y` for every `y` in `E`. -/
structure EmbeddingProjectionPair (D : Type u) (E : Type v)
    [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder E] where
  /-- The embedding. -/
  emb : D →𝒄 E
  /-- The projection. -/
  proj : E →𝒄 D
  /-- The projection undoes the embedding. -/
  proj_emb (x : D) : proj (emb x) = x
  /-- The embedding of the projection lies below the identity. -/
  emb_proj_le (y : E) : emb (proj y) ≤ y

namespace EmbeddingProjectionPair

variable {D : Type u} {E : Type v} {F : Type w} {D' : Type u'} {E' : Type v'} {F' : Type w'}
  [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder E] [OmegaCompletePartialOrder F]
  [OmegaCompletePartialOrder D'] [OmegaCompletePartialOrder E'] [OmegaCompletePartialOrder F']

/-- **Extensionality.** Two embedding-projection pairs from `D` to `E` with the same embedding
and the same projection are equal. -/
@[ext] theorem ext {p q : EmbeddingProjectionPair D E} (h₁ : p.emb = q.emb)
    (h₂ : p.proj = q.proj) : p = q := by
  obtain ⟨e₁, p₁, _, _⟩ := p
  obtain ⟨e₂, p₂, _, _⟩ := q
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

/-- **The embedding is left adjoint to the projection.** For an embedding-projection pair `p`
from `D` to `E`, `p.emb x ≤ y` holds if and only if `x ≤ p.proj y`, for every `x` in `D` and
`y` in `E`. -/
theorem gc (p : EmbeddingProjectionPair D E) : GaloisConnection p.emb p.proj :=
  GaloisConnection.monotone_intro p.proj.monotone p.emb.monotone (fun x => (p.proj_emb x).ge)
    p.emb_proj_le

/-- **An embedding-projection pair is a Galois coinsertion.** The embedding of an
embedding-projection pair is left adjoint to its projection, and the projection of the embedding
is the identity. -/
def toGaloisCoinsertion (p : EmbeddingProjectionPair D E) : GaloisCoinsertion p.emb p.proj :=
  p.gc.toGaloisCoinsertion fun x => (p.proj_emb x).le

/-- **The embedding is injective.** The embedding of an embedding-projection pair from `D` to
`E` sends distinct elements of `D` to distinct elements of `E`. -/
theorem emb_injective (p : EmbeddingProjectionPair D E) : Function.Injective p.emb := by
  exact p.toGaloisCoinsertion.l_injective

/-- **The projection is surjective.** Every element of `D` is the projection of some element of
`E` under an embedding-projection pair from `D` to `E`. -/
theorem proj_surjective (p : EmbeddingProjectionPair D E) : Function.Surjective p.proj := by
  exact p.toGaloisCoinsertion.u_surjective

/-- **The embedding determines the projection.** Two embedding-projection pairs from `D` to `E`
with the same embedding have the same projection. -/
theorem proj_eq_of_emb_eq {p q : EmbeddingProjectionPair D E} (h : p.emb = q.emb) :
    p.proj = q.proj := by
  exact ContinuousHom.ext _ _ fun y => p.gc.u_unique q.gc fun x => DFunLike.congr_fun h x

/-- **The projection determines the embedding.** Two embedding-projection pairs from `D` to `E`
with the same projection have the same embedding. -/
theorem emb_eq_of_proj_eq {p q : EmbeddingProjectionPair D E} (h : p.proj = q.proj) :
    p.emb = q.emb := by
  exact ContinuousHom.ext _ _ fun x => p.gc.l_unique q.gc fun y => DFunLike.congr_fun h y

/-- **The embedding is strict.** If `D` and `E` have least elements, the embedding of an
embedding-projection pair from `D` to `E` sends `⊥` to `⊥`. -/
theorem emb_bot [OrderBot D] [OrderBot E] (p : EmbeddingProjectionPair D E) : p.emb ⊥ = ⊥ := by
  exact p.gc.l_bot

/-- **The projection is strict.** If `D` and `E` have least elements, the projection of an
embedding-projection pair from `D` to `E` sends `⊥` to `⊥`. -/
theorem proj_bot [OrderBot D] [OrderBot E] (p : EmbeddingProjectionPair D E) :
    p.proj ⊥ = ⊥ := by
  calc p.proj ⊥ = p.proj (p.emb ⊥) := by rw [p.emb_bot]
    _ = ⊥ := p.proj_emb ⊥

/-- **The identity pair.** For an ω-complete partial order `D`, the identity map of `D` is both
the embedding and the projection of an embedding-projection pair from `D` to itself. -/
protected def refl (D : Type u) [OmegaCompletePartialOrder D] : EmbeddingProjectionPair D D where
  emb := ContinuousHom.id
  proj := ContinuousHom.id
  proj_emb _ := rfl
  emb_proj_le _ := le_rfl

/-- **Composition of embedding-projection pairs.** For embedding-projection pairs `p` from `D`
to `E` and `q` from `E` to `F`, the composite embedding `q.emb ∘ p.emb` and the composite
projection `p.proj ∘ q.proj` form an embedding-projection pair from `D` to `F`. -/
protected def trans (p : EmbeddingProjectionPair D E) (q : EmbeddingProjectionPair E F) :
    EmbeddingProjectionPair D F where
  emb := q.emb.comp p.emb
  proj := p.proj.comp q.proj
  proj_emb := by intro x; exact (congrArg p.proj (q.proj_emb (p.emb x))).trans (p.proj_emb x)
  emb_proj_le := by intro z; exact (q.emb.monotone (p.emb_proj_le _)).trans (q.emb_proj_le z)

end EmbeddingProjectionPair

variable {D : Type u} {E : Type v} {F : Type w} {D' : Type u'} {E' : Type v'} {F' : Type w'}
  [OmegaCompletePartialOrder D] [OmegaCompletePartialOrder E] [OmegaCompletePartialOrder F]
  [OmegaCompletePartialOrder D'] [OmegaCompletePartialOrder E'] [OmegaCompletePartialOrder F']

/-- **Conjugation of ω-Scott-continuous maps.** For ω-Scott-continuous maps (monotone maps
preserving suprema of ω-chains) `e : D' → E'` and `p : E → D`, the map sending an
ω-Scott-continuous map `f : D → D'` to `e ∘ f ∘ p : E → E'` is an ω-Scott-continuous map between
the spaces of ω-Scott-continuous maps, ordered pointwise. -/
def ContinuousHom.arrowMap (e : D' →𝒄 E') (p : E →𝒄 D) : (D →𝒄 D') →𝒄 (E →𝒄 E') :=
  ContinuousHom.ofFun (fun f => e.comp (f.comp p)) (by exact .of_monotone_map_ωSup ⟨
    fun f g h y => e.monotone (h (p y)), fun c => ContinuousHom.ext _ _ fun y => by
      change e (ContinuousHom.ωSup c (p y)) = ContinuousHom.ωSup _ y
      simp only [ContinuousHom.ωSup_apply]
      rw [e.continuous]
      rfl⟩)

/-- **Applying a conjugation.** The conjugation of `f` by `e` and `p` is `e ∘ f ∘ p`. -/
theorem ContinuousHom.arrowMap_apply (e : D' →𝒄 E') (p : E →𝒄 D) (f : D →𝒄 D') :
    ContinuousHom.arrowMap e p f = e.comp (f.comp p) := rfl

namespace EmbeddingProjectionPair

/-- **Lifting to ω-Scott-continuous function spaces.** For embedding-projection pairs `p` from
`D` to `E` and `q` from `D'` to `E'`, the maps `f ↦ q.emb ∘ f ∘ p.proj` and
`g ↦ q.proj ∘ g ∘ p.emb` form an embedding-projection pair from the space `D →𝒄 D'` of
ω-Scott-continuous maps to the space `E →𝒄 E'` of ω-Scott-continuous maps. -/
def arrow (p : EmbeddingProjectionPair D E) (q : EmbeddingProjectionPair D' E') :
    EmbeddingProjectionPair (D →𝒄 D') (E →𝒄 E') where
  emb := ContinuousHom.arrowMap q.emb p.proj
  proj := ContinuousHom.arrowMap q.proj p.emb
  proj_emb := by exact fun f => ContinuousHom.ext _ _ fun x =>
    (show q.proj (q.emb (f (p.proj (p.emb x)))) = f x by rw [p.proj_emb, q.proj_emb])
  emb_proj_le := by intro g y; exact (q.emb_proj_le _).trans (g.monotone (p.emb_proj_le y))

/-- **Lifting to ω-Scott-continuous endomaps.** An embedding-projection pair `p` from `D` to `E`
lifts to an embedding-projection pair from the ω-Scott-continuous self-maps of `D` to those of
`E`. -/
def lift (p : EmbeddingProjectionPair D E) : EmbeddingProjectionPair (D →𝒄 D) (E →𝒄 E) :=
  p.arrow p

/-- **The embedding of the lifted pair.** For an embedding-projection pair `p` from `D` to `E`,
the lifted embedding sends an ω-Scott-continuous self-map `f` of `D` to
`p.emb ∘ f ∘ p.proj`. -/
theorem lift_emb_apply (p : EmbeddingProjectionPair D E) (f : D →𝒄 D) :
    p.lift.emb f = p.emb.comp (f.comp p.proj) := by
  rfl

/-- **The projection of the lifted pair.** For an embedding-projection pair `p` from `D` to `E`,
the lifted projection sends an ω-Scott-continuous self-map `g` of `E` to
`p.proj ∘ g ∘ p.emb`. -/
theorem lift_proj_apply (p : EmbeddingProjectionPair D E) (g : E →𝒄 E) :
    p.lift.proj g = p.proj.comp (g.comp p.emb) := by
  rfl

/-- **Lifting preserves identities.** The lifting of the identity pairs of `D` and `D'` is the
identity pair of the space `D →𝒄 D'` of ω-Scott-continuous maps. -/
theorem arrow_refl :
    (EmbeddingProjectionPair.refl D).arrow (EmbeddingProjectionPair.refl D') =
      EmbeddingProjectionPair.refl (D →𝒄 D') := by
  exact EmbeddingProjectionPair.ext
    (ContinuousHom.ext _ _ fun _ => ContinuousHom.ext _ _ fun _ => rfl)
    (ContinuousHom.ext _ _ fun _ => ContinuousHom.ext _ _ fun _ => rfl)

/-- **Lifting preserves composition.** For embedding-projection pairs `p₁` from `D` to `E`, `p₂`
from `E` to `F`, `q₁` from `D'` to `E'` and `q₂` from `E'` to `F'`, lifting the composites is
composing the liftings. -/
theorem arrow_trans (p₁ : EmbeddingProjectionPair D E) (p₂ : EmbeddingProjectionPair E F)
    (q₁ : EmbeddingProjectionPair D' E') (q₂ : EmbeddingProjectionPair E' F') :
    (p₁.trans p₂).arrow (q₁.trans q₂) = (p₁.arrow q₁).trans (p₂.arrow q₂) := by
  exact EmbeddingProjectionPair.ext
    (ContinuousHom.ext _ _ fun _ => ContinuousHom.ext _ _ fun _ => rfl)
    (ContinuousHom.ext _ _ fun _ => ContinuousHom.ext _ _ fun _ => rfl)

end EmbeddingProjectionPair

end OmegaCompletePartialOrder
