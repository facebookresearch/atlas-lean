/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Syntax
import MathlibExt.Logic.StrictEncompassment

/-!
# Propositional Hilbert-type calculi

As in `PropositionalCalculus`, a formula is a term with variables indexed by `ℕ`. A connective
of arity `n` takes a `Fin n` family of arguments, including the empty family for a constant.
Relation symbols play no role. `Term.subst` replaces all variables simultaneously.
-/

@[expose] public section

open FirstOrder
open MathlibExt.Logic.StrictEncompassmentWanted (subst_subst)

namespace Cslib.Logic

/-- An inference rule over a ranked language, with at least one premise. -/
structure HilbertRule (L : Language) where
  /-- The formulas required by the rule. -/
  premises : List (L.Term ℕ)
  /-- An inference always uses one or more premises. -/
  nonempty : premises ≠ []
  /-- The formula inferred from the premises. -/
  conclusion : L.Term ℕ

/-- A Hilbert-type calculus over finitely many connectives. Only membership in the two lists
matters. The finiteness hypothesis restricts the signature to the stated class even though
forming derivations does not require enumerating the connectives.

Source: M. Baaz and R. Zach, "Effective Finite-Valued Approximations of General Propositional
Logics", in A. Avron, N. Dershowitz and A. Rabinovich (eds.), *Pillars of Computer Science*,
Lecture Notes in Computer Science 4800, Springer, 2008, pp. 107–129,
<https://doi.org/10.1007/978-3-540-78127-1_7>, Definitions 2 and 4 of arXiv:1908.01200v1
(not read; unverified). -/
structure HilbertCalculus (L : Language) [_finite : Finite (Σ n, L.Functions n)] where
  /-- The finite axiom collection. -/
  axioms : List (L.Term ℕ)
  /-- The finite collection of inference rules. -/
  rules : List (HilbertRule L)

namespace HilbertCalculus

variable {L K : Language} [Finite (Σ n, L.Functions n)]

/-- Derivability after including the connectives of `L` in `K`. The embedding preserves arities.
Substitutions may use every connective of `K`, with one substitution shared by all the premises
and the conclusion of each rule instance. The finiteness condition keeps the target language
in the same class as the original one, although the inference steps do not use this bound.

Source: M. Baaz and R. Zach, "Effective Finite-Valued Approximations of General Propositional
Logics", in A. Avron, N. Dershowitz and A. Rabinovich (eds.), *Pillars of Computer Science*,
Lecture Notes in Computer Science 4800, Springer, 2008, pp. 107–129,
<https://doi.org/10.1007/978-3-540-78127-1_7>, Definitions 2 and 4 of arXiv:1908.01200v1
(not read; unverified). -/
inductive Derives (C : HilbertCalculus L) [_finite : Finite (Σ n, K.Functions n)]
    (e : {φ : L →ᴸ K // φ.Injective}) : K.Term ℕ → Prop where
  | axiom {A} (h : A ∈ C.axioms) (σ : ℕ → K.Term ℕ) :
      Derives C e ((e.val.onTerm A).subst σ)
  | infer {r} (h : r ∈ C.rules) (σ : ℕ → K.Term ℕ)
      (steps : ∀ A ∈ r.premises, Derives C e ((e.val.onTerm A).subst σ)) :
      Derives C e ((e.val.onTerm r.conclusion).subst σ)

/-- The theorems of a calculus in its original language. -/
def theoremSet (C : HilbertCalculus L) : Set (L.Term ℕ) :=
  {A | C.Derives ⟨Language.LHom.id L, fun h ↦ h, fun h ↦ h⟩ A}

variable [Finite (Σ n, K.Functions n)] {C : HilbertCalculus L}
  {e : {φ : L →ᴸ K // φ.Injective}} {A : K.Term ℕ}

/-- Every set containing all axiom instances and closed under all rule instances in the
extended language contains every formula derivable there. -/
theorem Derives.mem_of_closed (h : C.Derives e A) {S : Set (K.Term ℕ)}
    (ax : ∀ B ∈ C.axioms, ∀ σ : ℕ → K.Term ℕ, (e.val.onTerm B).subst σ ∈ S)
    (rule : ∀ r ∈ C.rules, ∀ σ : ℕ → K.Term ℕ,
      (∀ B ∈ r.premises, (e.val.onTerm B).subst σ ∈ S) →
        (e.val.onTerm r.conclusion).subst σ ∈ S) : A ∈ S := by
  induction h with
  | «axiom» h σ => exact ax _ h σ
  | infer h σ _ ih => exact rule _ h σ ih

/-- In every language extension, substituting simultaneously into a theorem yields a theorem
of the same calculus in that extension. -/
theorem Derives.subst (h : C.Derives e A) (τ : ℕ → K.Term ℕ) : C.Derives e (A.subst τ) := by
  induction h with
  | «axiom» h σ =>
    rw [subst_subst]
    exact .axiom h _
  | infer h σ _ ih =>
    rw [subst_subst]
    apply Derives.infer h
    intro B hB
    rw [← subst_subst]
    exact ih B hB

end HilbertCalculus

end Cslib.Logic
