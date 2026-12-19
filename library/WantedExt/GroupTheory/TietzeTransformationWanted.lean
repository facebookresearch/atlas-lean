/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

namespace WantedExt.GroupTheory.TietzeTransformationWanted

universe u

/-- **Tietze transformations of a group presentation.** For a presentation $\langle X \mid R\rangle$
with generators $X$ and defining relators $R$, the elementary Tietze transformations are the
following single-step moves. (T1) Adjoin a relator $r$ implied by $R$, passing to
$\langle X \mid R \cup \{r\}\rangle$. (T2) Delete a relator $r$ implied by the relators left in the
presentation. (T3) Adjoin a fresh generator $y$, a symbol outside $X$, together with a defining
relation $y = w$ for a word $w$ in the old generators and their inverses, passing to
$\langle X \cup \{y\} \mid R \cup \{yw^{-1}\}\rangle$. (T4) Conversely, given a defining relation
$y = w$ with $w$ independent of $y$, substitute $w$ for $y$ in the other relators and remove $y$
and its defining relation. Here a relator is *implied* by a set of relators when it lies in their
normal closure in the free group on the generators in use, and a relation $v_1 = v_2$ is recorded
by the relator $v_1v_2^{-1}$. Each move adjoins or removes a single relator or a single generator.

Source: S. A. Blanco and C. Buehrle, *Presentations of Coxeter groups of type A, B, and D using
prefix-reversal generators*, Applicable Algebra in Engineering, Communication and Computing 35
(2024), 433–454; arXiv:2010.13274v1, §2, T1–T4, p. 2,
https://arxiv.org/pdf/2010.13274v1.

Source: A. Hulpke, *Notes on Computational Group Theory*, Spring 2010, §III.2, Lemma III.10 and
Note III.12(3), pp. 67–68, https://www.math.colostate.edu/~hulpke/CGT/cgtnotes.pdf. -/
public def_wanted IsTietzeTransformation
    (P Q : Σ α : Type u, Set (FreeGroup α)) :
    { p : Prop //
      p ↔
        (∃ (α : Type u) (rels rels' : Set (FreeGroup α)),
          P = ⟨α, rels⟩ ∧ Q = ⟨α, rels'⟩ ∧
            ((∃ r ∈ Subgroup.normalClosure rels, rels' = insert r rels) ∨
              (∃ r ∈ Subgroup.normalClosure rels', rels = insert r rels'))) ∨
        (∃ (α : Type u) (rels : Set (FreeGroup α))
            (rels' : Set (FreeGroup (Option α))) (w : FreeGroup α),
          P = ⟨α, rels⟩ ∧ Q = ⟨Option α, rels'⟩ ∧
            rels' = insert (FreeGroup.of none * (FreeGroup.map some w)⁻¹)
              (FreeGroup.map some '' rels)) ∨
        (∃ (α : Type u) (rels : Set (FreeGroup α))
            (rels' : Set (FreeGroup (Option α))) (w : FreeGroup α),
          P = ⟨Option α, rels'⟩ ∧ Q = ⟨α, rels⟩ ∧
            ∃ d ∈ rels', d = FreeGroup.of none * (FreeGroup.map some w)⁻¹ ∧
              rels = FreeGroup.lift (fun o : Option α => match o with
                | none => w | some a => FreeGroup.of a) '' (rels' \ {d})) }

end WantedExt.GroupTheory.TietzeTransformationWanted
