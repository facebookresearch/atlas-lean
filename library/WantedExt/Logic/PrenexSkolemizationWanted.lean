/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.ModelTheory.Satisfiability
import MathlibExt.Logic.PrenexTransformation

/-!
# Skolemization of prenex sentences

The signature grows by one function symbol per existential quantifier. The language map
records how to read the original sentence in the final signature.
-/

namespace FirstOrder.Language.PrenexFormula

universe u v w

/-- Translate the symbols of a term and replace its bound variables by terms. -/
private def substTerm {L K : Language} (ι : L →ᴸ K) {n m : ℕ}
    (σ : Fin n → K.Term (Empty ⊕ Fin m)) (t : L.Term (Empty ⊕ Fin n)) :
    K.Term (Empty ⊕ Fin m) :=
  (ι.onTerm t).subst (Sum.elim Empty.elim σ)

/-- Substitution on surface formulas. Under each binder the old images are weakened and
its own variable is sent to the new last index. -/
private def substBound {L K : Language} (ι : L →ᴸ K) :
    ∀ {n m : ℕ}, (Fin n → K.Term (Empty ⊕ Fin m)) → PrenexFormula L Empty n →
      PrenexFormula K Empty m
  | _, _, _, .bot => .bot
  | _, _, σ, .equal s t => .equal (substTerm ι σ s) (substTerm ι σ t)
  | _, _, σ, .rel r ts => .rel (ι.onRelation r) (substTerm ι σ ∘ ts)
  | _, _, σ, .neg φ => .neg (substBound ι σ φ)
  | _, _, σ, .conj φ ψ => .conj (substBound ι σ φ) (substBound ι σ ψ)
  | _, _, σ, .disj φ ψ => .disj (substBound ι σ φ) (substBound ι σ ψ)
  | _, _, σ, .imp φ ψ => .imp (substBound ι σ φ) (substBound ι σ ψ)
  | _, _, σ, .iff φ ψ => .iff (substBound ι σ φ) (substBound ι σ ψ)
  | _, m, σ, .quant q φ =>
    .quant q (substBound ι (Fin.snoc (fun i => (σ i).relabel (Sum.map id Fin.castSucc))
      (.var (.inr (Fin.last m)))) φ)

/-- A single function symbol of arity `n`, including a constant when `n = 0`. -/
private def witnessLanguage (n : ℕ) : Language.{0, 0} :=
  ⟨fun k => PLift (k = n), fun _ => Empty⟩

/-- Replace the last variable by the new symbol applied to all `n` preceding variables.
The equivalence allows arbitrary names for the symbols of the extended signature. -/
private def insertWitness {L K : Language.{u, v}} {n : ℕ}
    (e : L.sum (witnessLanguage n) ≃ᴸ K) (φ : PrenexFormula L Empty (n + 1)) :
    PrenexFormula K Empty n :=
  let f : K.Functions n := e.toLHom.onFunction (.inr ⟨rfl⟩)
  let xs : Fin n → K.Term (Empty ⊕ Fin n) := fun i => .var (.inr i)
  substBound (e.toLHom.comp .sumInl) (Fin.snoc xs (.func f xs)) φ

/-- Complete top-level Skolemization under `n` retained universal binders. Only the first
existential can be removed, and the output has a universal prefix and a quantifier-free matrix. -/
private inductive Skolemizes : ∀ {L K : Language.{u, v}} {n : ℕ},
    PrenexFormula L Empty n → (L →ᴸ K) → PrenexFormula K Empty n → Prop
  | matrix {L : Language.{u, v}} {n : ℕ} {φ : PrenexFormula L Empty n} :
      φ.IsQuantifierFree → Skolemizes φ (.id L) φ
  | keep {L K : Language.{u, v}} {n : ℕ} {ι : L →ᴸ K}
      {φ : PrenexFormula L Empty (n + 1)} {ψ : PrenexFormula K Empty (n + 1)} :
      Skolemizes φ ι ψ → Skolemizes (.quant .all φ) ι (.quant .all ψ)
  | eliminate {L L' K : Language.{u, v}} {n : ℕ} (e : L.sum (witnessLanguage n) ≃ᴸ L')
      {ι : L' →ᴸ K} {φ : PrenexFormula L Empty (n + 1)} {ψ : PrenexFormula K Empty n} :
      Skolemizes (insertWitness e φ) ι ψ →
        Skolemizes (.quant .ex φ) (ι.comp (e.toLHom.comp .sumInl)) ψ

/-- **Skolemization preserves satisfiability.** Let `G` be a prenex form reached from a closed
formula `F` by contextual prenex rewrites. Each Skolemization step removes the first existential
quantifier. If it follows `n` universal quantifiers, the term substituted for its variable is a
fresh `n`-ary function applied to those `n` variables in order, a constant when `n = 0`. Let `H`
be the universal prenex sentence left after all such steps, and `ι` the inclusion of the original
language `L` into the language `K` extended by these functions.

Every nonempty `K`-structure satisfying `H` satisfies `G` read along `ι`. Moreover, `G` has a
nonempty model over `L` if and only if `H` has one over `K`. The converse entailment fails in
general: for some such sentences a nonempty `K`-structure satisfies `G` but not `H`. In this
last clause the initial sentence can be `G` itself, with no prenex rewrites.

Source: [U. Waldmann, *Automated Reasoning I* (§3.5, Skolemization and Theorem 3.9(ii) and
(iii), p. 56)][waldmann2019ar1] (not read; unverified). -/
theorem_wanted skolemization_preserves_satisfiability :
    (∀ (L K : Language.{u, v}) (ι : L →ᴸ K) (F G : PrenexFormula L Empty 0)
        (H : PrenexFormula K Empty 0),
      Relation.ReflTransGen Step F G → G.IsPrenex → Skolemizes G ι H →
        (∀ (M : Type w) [Nonempty M] [K.Structure M],
          M ⊨ H.toBoundedFormula → M ⊨ ι.onSentence G.toBoundedFormula) ∧
        (({G.toBoundedFormula} : L.Theory).IsSatisfiable ↔
          ({H.toBoundedFormula} : K.Theory).IsSatisfiable)) ∧
    ∃ (L K : Language.{0, 0}) (ι : L →ᴸ K) (G : PrenexFormula L Empty 0)
      (H : PrenexFormula K Empty 0) (M : Type) (s : K.Structure M),
      G.IsPrenex ∧ Skolemizes G ι H ∧ Nonempty M ∧
        letI := s
        M ⊨ ι.onSentence G.toBoundedFormula ∧ ¬M ⊨ H.toBoundedFormula

end FirstOrder.Language.PrenexFormula
