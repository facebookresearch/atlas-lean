/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.ClassFunction
public import MathlibExt.RepresentationTheory.VirtualCharacter

/-!
# The character ring of a finite group
-/

@[expose] public noncomputable section

namespace WantedExt.RepresentationTheory.CharacterRingWanted

open BurnsidePaqb MathlibExt.GroupTheory.ClassFunctionWanted
open WantedExt.RepresentationTheory.VirtualRepresentationWanted

/-- **The character ring of a finite group.** In Teleman's description, for a finite group $G$,
$R(G)$ is the subring of functions $G \to \mathbb{C}$ consisting of the virtual complex
characters, all of which are class functions. Addition and multiplication are pointwise.
Characters of finite-dimensional complex representations belong to this ring. Direct sum gives
addition of characters, and the tensor product with the diagonal $G$-action gives their product,
which extends bilinearly over $\mathbb{Z}$ to virtual characters. The unit is the character of the
one-dimensional trivial representation.

Source: C. Teleman, *Representation Theory*, Lent 2005, §8.6, Definition 8.7 and Proposition 8.8,
p. 18; §8.19 and Remark 8.20, pp. 20–21 (not read; unverified).

Source: P. Webb, *A Course in Finite Group Representation Theory*, author's copy of
23 February 2016, §9.5, p. 157 (not read; unverified), for the additive identification in
characteristic zero. -/
public def_wanted characterRing (G : Type) [Group G] [Fintype G] :
    {R : Subring (G → ℂ) //
      (R : Set (G → ℂ)) = Set.range (fun a ↦ (virtualCharacter G a).val) ∧
      (∀ f ∈ R, f ∈ classFunctions G ℂ) ∧
      (1 : R) = ⟨Irr.charFun G (Irr.triv G), (funext (Irr.charFun_triv G)).symm ▸ R.one_mem⟩ ∧
      (∀ U : FDRep ℂ G, U.character ∈ R) ∧
      ∀ U V : FDRep ℂ G,
        (FDRep.of (Representation.prod U.ρ V.ρ)).character = U.character + V.character ∧
        (FDRep.of (Representation.tprod U.ρ V.ρ)).character = U.character * V.character}

end WantedExt.RepresentationTheory.CharacterRingWanted
