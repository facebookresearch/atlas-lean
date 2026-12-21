/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Coinduced
public import MathlibExt.RepresentationTheory.CharacterInnerProduct
import Mathlib.Algebra.Module.ULift


/-!
# Frobenius reciprocity for characters

For finite groups and finite-dimensional complex representations, including the coinduced
representation, the coinduction adjunction identifies the two intertwining-space dimensions.
The character rank formula then identifies both character inner products with this dimension.
Private universe transports allow the group and the two carriers to inhabit different universes.

Sources: P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina,
Introduction to representation theory, version of January 10, 2011,
https://math.mit.edu/~etingof/replect.pdf, Theorem 3.8, p. 37, and Theorem 4.33, p. 56;
V. Serganova, Representation theory, lecture notes, week 4 (September 27, 2005),
https://math.berkeley.edu/~serganov/math252/notes4.pdf, Theorem 2.4, with the symmetric bilinear
form of week 2, https://math.berkeley.edu/~serganov/math252/notes2.pdf, p. 2.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FrobeniusReciprocityCharactersWanted

open Representation

universe u v w t

private def intertwiningCongr {G V V' W W' : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
    {σ : Representation ℂ G W} {σ' : Representation ℂ G W'}
    (e : ρ.Equiv ρ') (f : σ.Equiv σ') :
    IntertwiningMap ρ σ ≃ₗ[ℂ] IntertwiningMap ρ' σ' where
  toFun a := f.toIntertwiningMap.comp (a.comp e.symm.toIntertwiningMap)
  invFun a := f.symm.toIntertwiningMap.comp (a.comp e.toIntertwiningMap)
  left_inv a := by ext x; simp
  right_inv a := by ext x; simp
  map_add' a b := by ext x; simp
  map_smul' c a := by ext x; simp

private def liftRep {G : Type u} {V : Type v} [Monoid G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    Representation ℂ G (ULift.{t} V) :=
  (ULift.moduleEquiv.symm : V ≃ₗ[ℂ] ULift.{t} V).conjRingEquiv.toMonoidHom.comp ρ

private def liftEquiv {G : Type u} {V : Type v} [Monoid G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    ρ.Equiv (liftRep.{u, v, t} ρ) :=
  .mk ULift.moduleEquiv.symm fun g => by ext x; rfl

private def liftCoindEquiv {G : Type u} [Group G] (S : Subgroup G)
    {W : Type w} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ S W) :
    (Representation.coind S.subtype σ).Equiv
      (Representation.coind S.subtype (liftRep.{u, w, t} σ)) :=
  .mk {
    toFun a := ⟨fun g => ULift.up (a.1 g), fun s g => by
      change ULift.up (a.1 (s.1 * g)) = ULift.up (σ s (a.1 g))
      exact congrArg ULift.up (a.2 s g)⟩
    invFun a := ⟨fun g => (a.1 g).down, fun s g => congrArg ULift.down (a.2 s g)⟩
    left_inv a := by ext g; rfl
    right_inv a := by ext g; rfl
    map_add' a b := rfl
    map_smul' c a := rfl
  } fun g => by ext a h; rfl

private noncomputable def reciprocityEquiv {G : Type u} [Group G] (S : Subgroup G)
    {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ S W) :
    IntertwiningMap (ρ.comp S.subtype) σ ≃ₗ[ℂ]
      IntertwiningMap ρ (Representation.coind S.subtype σ) := by
  let ρ' := liftRep.{u, v, max u v w} ρ
  let σ' := liftRep.{u, w, max u v w} σ
  let e : Representation.Equiv (ρ.comp S.subtype) (ρ'.comp S.subtype) :=
    .mk ULift.moduleEquiv.symm fun s => by ext x; rfl
  exact (intertwiningCongr e (liftEquiv σ)).trans
    ((Rep.homLinearEquiv _ _).symm.trans
      ((Rep.resCoindHomEquiv.{max u v w} S.subtype (Rep.of ρ') (Rep.of σ')).trans
        ((Rep.homLinearEquiv _ _).trans
          (intertwiningCongr (liftEquiv ρ) (liftCoindEquiv S σ)).symm)))

/-- **Frobenius reciprocity for characters.** Let $G$ be a finite group, $S$ a subgroup, $\\rho$
a finite-dimensional complex representation of $G$ on $V$ and $\\sigma$ a finite-dimensional
complex representation of $S$ on $W$. Then the inner product over $G$ of the character of the
induced representation $\\mathrm{Ind}_S^G \\sigma$ with the character of $\\rho$ equals the inner
product over $S$ of the character of $\\sigma$ with the character of the restricted
representation $\\mathrm{Res}_S^G \\rho$, where the character of the restriction is the
restriction of $\\chi_\\rho$ to $S$; both sides equal
$\\dim \\mathrm{Hom}_G(V, \\mathrm{Ind}_S^G W) =
\\dim \\mathrm{Hom}_S(\\mathrm{Res}_S^G V, W)$.

The induced representation is `Representation.coind` along `S.subtype`, which agrees with the
induced representation up to the canonical isomorphism `Rep.indToCoind`, since $S$ has finite
index in the finite group $G$. The inner products are `CharacterTheory.charInner`, whose
$\\lvert G\\rvert^{-1} \\sum_g \\chi(g) \\overline{\\psi(g)}$ normalisation matches the page;
on characters over $\\mathbb{C}$ this is the Hermitian product, related to the symmetric form of
the second source by `CharacterTheory.char_inv_eq_conj`. The character arguments are class
functions by `Representation.char_conj` (see `character_isClassFunction`). The hypotheses that
$S$ is a `Fintype` and that the coinduced representation is finite-dimensional hold for every
finite $G$: $S$ is finite as a subset of $G$, and induction preserves finite-dimensionality.

Sources: P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina,
Introduction to representation theory, version of January 10, 2011,
https://math.mit.edu/~etingof/replect.pdf, Theorem 3.8, p. 37, and Theorem 4.33, p. 56;
V. Serganova, Representation theory, lecture notes, week 4 (September 27, 2005),
https://math.berkeley.edu/~serganov/math252/notes4.pdf, Theorem 2.4, with the symmetric bilinear
form of week 2, https://math.berkeley.edu/~serganov/math252/notes2.pdf, p. 2.
-/
public theorem frobeniusReciprocity_characters
    {G : Type*} [Group G] [Fintype G] (S : Subgroup G) [Fintype S]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ S W)
    [FiniteDimensional ℂ (Representation.coindV S.subtype σ)] :
    CharacterTheory.charInner (Representation.coind S.subtype σ).character ρ.character
      = CharacterTheory.charInner σ.character
        (Representation.character (ρ.comp S.subtype))
    ∧ ((CharacterTheory.intertwiningRank ρ (Representation.coind S.subtype σ) : ℂ)
        = CharacterTheory.charInner (Representation.coind S.subtype σ).character ρ.character)
    ∧ ((CharacterTheory.intertwiningRank (ρ.comp S.subtype) σ : ℂ)
        = CharacterTheory.charInner σ.character
          (Representation.character (ρ.comp S.subtype)))
    ∧ CharacterTheory.intertwiningRank ρ (Representation.coind S.subtype σ)
        = CharacterTheory.intertwiningRank (ρ.comp S.subtype) σ
    := by
  have hG := CharacterTheory.intertwiningRank_eq_charInner ρ
    (Representation.coind S.subtype σ)
  have hS := CharacterTheory.intertwiningRank_eq_charInner (ρ.comp S.subtype) σ
  have hRank : CharacterTheory.intertwiningRank ρ (Representation.coind S.subtype σ) =
      CharacterTheory.intertwiningRank (ρ.comp S.subtype) σ :=
    (reciprocityEquiv S ρ σ).finrank_eq.symm
  exact ⟨hG.symm.trans ((congrArg (fun n : ℕ => (n : ℂ)) hRank).trans hS), hG, hS, hRank⟩

end MathlibExt.GroupTheory.FrobeniusReciprocityCharactersWanted
