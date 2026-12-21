/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality

/-!
# Virtual characters of finite groups

Conjugation fixes each irreducible character, so it fixes every integral linear combination.
-/

@[expose] public noncomputable section

namespace WantedExt.RepresentationTheory.VirtualRepresentationWanted

/-- **Virtual complex representations and their characters.** Let $G$ be a finite group and let
$\mathrm{Irr}(G)$ be the set of isomorphism classes of irreducible complex representations of $G$.
A virtual complex representation of $G$ is a formal sum $\sum_U a_U[U]$ with $a_U \in \mathbb{Z}$,
given by its coefficients $a : \mathrm{Irr}(G) \to \mathbb{Z}$. Its virtual character is the class
function $f : G \to \mathbb{C}$, $f(g) = \sum_c (a_c : \mathbb{C}) \chi_c(g)$, where $\chi_c$ is the
trace character `BurnsidePaqb.Irr.charFun` of $c$ (defined via `FDRep.character`).

Source: P. Webb, *A Course in Finite Group Representation Theory*, author's copy of 23 February
2016, §9.5, pp. 156–157, for virtual characters and the identification with the integer span.
https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf -/
def virtualCharacter
    (G : Type) [Group G] [Fintype G] (a : BurnsidePaqb.Irr G → ℤ) :
    { f : G → ℂ // BurnsidePaqb.IsClassFun G f ∧
      ∀ g : G, f g = ∑ c : BurnsidePaqb.Irr G, (a c : ℂ) * BurnsidePaqb.Irr.charFun G c g } := by
  refine ⟨fun g => ∑ c, (a c : ℂ) * BurnsidePaqb.Irr.charFun G c g, ?_, fun _ => rfl⟩
  intro g h
  simp only [BurnsidePaqb.Irr.charFun_classfun]

end WantedExt.RepresentationTheory.VirtualRepresentationWanted
