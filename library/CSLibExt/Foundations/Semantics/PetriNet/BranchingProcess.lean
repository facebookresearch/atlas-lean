/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.PetriNet

/-!
# Branching processes of Petri nets

A branching process of a net `N₀` (`PetriNet.BranchingProcess`) is an occurrence net together
with a homomorphism to `N₀` that does not identify two distinct transitions with the same preset.
One branching process is below another (`Embeds`) when an injective homomorphism that commutes
with the maps to `N₀` leads from the first to the second, and a branching process above all others
is an unfolding (`IsUnfolding`).

## Main results

* `BranchingProcess.hom_ext`: at most one homomorphism that commutes with the maps to `N₀` leads
  from one branching process to another.
* `BranchingProcess.Embeds.antisymm`: two branching processes that are below each other are
  isomorphic.

## References

* P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF 2023,
  Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, §2, pp. 116–117,
  <https://arxiv.org/abs/2310.01000v1> (not read; unverified).
-/

@[expose] public section

namespace Cslib.PetriNet

open Function

universe u v

/-- **Branching process.** A branching process of a net $N_0$ is a pair $(N, \pi)$ of an occurrence
net $N$, with place type `P` and transition type `T`, and a homomorphism $\pi$ from $N$ to $N_0$,
such that two transitions of $N$ with the same preset and the same image coincide.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, pp. 116–117, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
structure BranchingProcess {P₀ T₀ : Type*} (N₀ : PetriNet P₀ T₀) (P T : Type*) where
  /-- The underlying net. -/
  net : PetriNet P T
  /-- The homomorphism to `N₀`. -/
  proj : net.Hom N₀
  /-- The underlying net is an occurrence net. -/
  isOccurrenceNet : net.IsOccurrenceNet
  /-- Two transitions with the same preset and the same image coincide. -/
  eq_of_pre_eq : ∀ t t', net.pre t = net.pre t' →
    proj.onTransitions t = proj.onTransitions t' → t = t'

namespace BranchingProcess

variable {P₀ : Type u} {T₀ : Type v} {N₀ : PetriNet P₀ T₀}
variable {P₁ T₁ P₂ T₂ P₃ T₃ : Type*}

/-- The branching process `β₁` is below `β₂` when there is an injective homomorphism from the net
of `β₁` to the net of `β₂` that commutes with the homomorphisms to `N₀`. -/
def Embeds (β₁ : BranchingProcess N₀ P₁ T₁) (β₂ : BranchingProcess N₀ P₂ T₂) : Prop :=
  ∃ f : β₁.net.Hom β₂.net, Injective f.onPlaces ∧ Injective f.onTransitions ∧
    β₂.proj.comp f = β₁.proj

/-- Two branching processes are isomorphic when there are mutually inverse homomorphisms between
their nets that commute with the homomorphisms to `N₀`. -/
def Isomorphic (β₁ : BranchingProcess N₀ P₁ T₁) (β₂ : BranchingProcess N₀ P₂ T₂) : Prop :=
  ∃ (f : β₁.net.Hom β₂.net) (g : β₂.net.Hom β₁.net), g.comp f = Hom.id β₁.net ∧
    f.comp g = Hom.id β₂.net ∧ β₂.proj.comp f = β₁.proj ∧ β₁.proj.comp g = β₂.proj

/-- **Unfolding.** A branching process of a net $N_0$ is an unfolding of $N_0$ when it is the
largest one: every branching process of $N_0$ is below it, through an injective homomorphism that
commutes with the maps to $N_0$. The definition compares it with the branching processes whose
places and transitions form types in the universe `max u v`, for a net with places in the
universe `u` and transitions in the universe `v`; `IsUnfolding.embeds` extends the comparison to
all universes, `exists_isUnfolding` gives an unfolding of every net, and `IsUnfolding.isomorphic`
shows that any two are isomorphic.

Source: P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, GandALF
2023, EPTCS 390, §2, pp. 116–117, <https://arxiv.org/abs/2310.01000v1> (not read; unverified). -/
def IsUnfolding {P T : Type*} (β : BranchingProcess N₀ P T) : Prop :=
  ∀ (P' T' : Type (max u v)) (β' : BranchingProcess N₀ P' T'), β'.Embeds β

/-- Every branching process is below itself. -/
protected theorem Embeds.refl (β : BranchingProcess N₀ P₁ T₁) : β.Embeds β :=
  ⟨Hom.id _, injective_id, injective_id, rfl⟩

/-- The order on branching processes is transitive. -/
protected theorem Embeds.trans {β₁ : BranchingProcess N₀ P₁ T₁} {β₂ : BranchingProcess N₀ P₂ T₂}
    {β₃ : BranchingProcess N₀ P₃ T₃} (h₁₂ : β₁.Embeds β₂) (h₂₃ : β₂.Embeds β₃) :
    β₁.Embeds β₃ := by
  obtain ⟨f, hfP, hfT, hf⟩ := h₁₂
  obtain ⟨g, hgP, hgT, hg⟩ := h₂₃
  refine ⟨g.comp f, hgP.comp hfP, hgT.comp hfT, ?_⟩
  rw [← hf, ← hg]
  rfl

/-- Isomorphic branching processes are below each other. -/
theorem Isomorphic.embeds {β₁ : BranchingProcess N₀ P₁ T₁} {β₂ : BranchingProcess N₀ P₂ T₂}
    (h : β₁.Isomorphic β₂) : β₁.Embeds β₂ :=
  let ⟨f, _, hgf, _, hf, _⟩ := h
  ⟨f, LeftInverse.injective (congrFun (congrArg Hom.onPlaces hgf)),
    LeftInverse.injective (congrFun (congrArg Hom.onTransitions hgf)), hf⟩

/-- Isomorphism of branching processes is symmetric. -/
theorem Isomorphic.symm {β₁ : BranchingProcess N₀ P₁ T₁} {β₂ : BranchingProcess N₀ P₂ T₂}
    (h : β₁.Isomorphic β₂) : β₂.Isomorphic β₁ :=
  let ⟨f, g, hgf, hfg, hf, hg⟩ := h
  ⟨g, f, hfg, hgf, hg, hf⟩

/-- Two homomorphisms from the net of a branching process to the net of another one are equal if
both commute with the homomorphisms to `N₀`. -/
theorem hom_ext {β₁ : BranchingProcess N₀ P₁ T₁} {β₂ : BranchingProcess N₀ P₂ T₂}
    {f g : β₁.net.Hom β₂.net} (hf : β₂.proj.comp f = β₁.proj) (hg : β₂.proj.comp g = β₁.proj) :
    f = g := by
  have hfgP (p : P₁) : β₂.proj.onPlaces (f.onPlaces p) = β₂.proj.onPlaces (g.onPlaces p) :=
    congrFun (congrArg Hom.onPlaces (hf.trans hg.symm)) p
  have hfgT (t : T₁) :
      β₂.proj.onTransitions (f.onTransitions t) = β₂.proj.onTransitions (g.onTransitions t) :=
    congrFun (congrArg Hom.onTransitions (hf.trans hg.symm)) t
  have key (x : P₁ ⊕ T₁) :
      x.map f.onPlaces f.onTransitions = x.map g.onPlaces g.onTransitions := by
    induction x using β₁.isOccurrenceNet.wellFounded_flow.induction with
    | _ x ih =>
    rcases x with p | t
    · refine congrArg Sum.inl ?_
      by_cases hp : p ∈ β₁.net.initial
      · exact β₂.proj.bijOn_initial.injOn (f.bijOn_initial.mapsTo hp)
          (g.bijOn_initial.mapsTo hp) (hfgP p)
      · rw [β₁.isOccurrenceNet.mem_initial_iff, not_forall_not] at hp
        obtain ⟨t, ht⟩ := hp
        have htt : f.onTransitions t = g.onTransitions t := Sum.inr_injective (ih (.inr t) ht)
        refine (β₂.proj.bijOn_post (f.onTransitions t)).injOn ((f.bijOn_post t).mapsTo ht) ?_
          (hfgP p)
        rw [htt]
        exact (g.bijOn_post t).mapsTo ht
    · refine congrArg Sum.inr (β₂.eq_of_pre_eq _ _ (Finset.coe_injective ?_) (hfgT t))
      rw [← (f.bijOn_pre t).image_eq, ← (g.bijOn_pre t).image_eq]
      exact Set.image_congr fun p hp => Sum.inl_injective (ih (.inl p) hp)
  exact Hom.ext (funext fun p => Sum.inl_injective (key (.inl p)))
    (funext fun t => Sum.inr_injective (key (.inr t)))

/-- Two branching processes that are below each other are isomorphic. -/
theorem Embeds.antisymm {β₁ : BranchingProcess N₀ P₁ T₁} {β₂ : BranchingProcess N₀ P₂ T₂}
    (h₁₂ : β₁.Embeds β₂) (h₂₁ : β₂.Embeds β₁) : β₁.Isomorphic β₂ := by
  obtain ⟨f, -, -, hf⟩ := h₁₂
  obtain ⟨g, -, -, hg⟩ := h₂₁
  refine ⟨f, g, hom_ext (β₂ := β₁) ?_ rfl, hom_ext (β₂ := β₂) ?_ rfl, hf, hg⟩
  · change (β₁.proj.comp g).comp f = β₁.proj
    rw [hg, hf]
  · change (β₂.proj.comp f).comp g = β₂.proj
    rw [hf, hg]

end BranchingProcess

end Cslib.PetriNet
