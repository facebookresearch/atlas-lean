/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Semantics

/-!
# The guarded fragment, its finite-variable fragments and their satisfiability

The guarded fragment is the least family of first-order formulas with named variables that
contains the atoms and is closed under the Boolean connectives and guarded quantification.
Every closure condition only asks that certain formulas belong when others do, so the
intersection of all closed families is closed; that intersection is the fragment.
Finite-variable fragments, admissible models and satisfiability are defined by their clauses.
-/

@[expose] public section

namespace MathlibExt.Logic.GuardedFragmentWanted

open FirstOrder FirstOrder.Language

universe u v w

def bindAll (L : Language.{u, v}) (y : ℕ) (p : L.Formula ℕ) : L.Formula ℕ :=
  (BoundedFormula.relabel (n := 1)
    (fun x => if x = y then Sum.inr 0 else Sum.inl x) p).all

def bindEx (L : Language.{u, v}) (y : ℕ) (p : L.Formula ℕ) : L.Formula ℕ :=
  (BoundedFormula.relabel (n := 1)
    (fun x => if x = y then Sum.inr 0 else Sum.inl x) p).ex

def bindAllBlock (L : Language.{u, v}) (ys : List ℕ) (p : L.Formula ℕ) : L.Formula ℕ :=
  ys.foldr (bindAll L) p

def bindExBlock (L : Language.{u, v}) (ys : List ℕ) (p : L.Formula ℕ) : L.Formula ℕ :=
  ys.foldr (bindEx L) p

def allowedAtom (L : Language.{u, v}) (T : Set (L.Relations 2))
    (guardsOnly : Bool) (p : L.Formula ℕ) : Prop :=
  guardsOnly = true → ∀ r ∈ T, ∀ ts : Fin 2 → L.Term (ℕ ⊕ Fin 0), p ≠ .rel r ts

def guardedClosure (L : Language.{u, v}) (V : Set ℕ) (T : Set (L.Relations 2))
    (guardsOnly singleton : Bool) (S : Set (L.Formula ℕ)) : Prop :=
  (∀ p, p.IsAtomic → (↑p.freeVarFinset : Set ℕ) ⊆ V →
    allowedAtom L T guardsOnly p → p ∈ S) ∧
  (∀ p ∈ S, p.not ∈ S) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ⊔ q ∈ S) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ⊓ q ∈ S) ∧
  (∀ p ∈ S, ∀ q ∈ S, p.imp q ∈ S) ∧
  (∀ (ys : List ℕ) (g p : L.Formula ℕ),
    ys ≠ [] → ys.Nodup → (singleton = true → ys.length = 1) →
    g.IsAtomic → (↑g.freeVarFinset : Set ℕ) ⊆ V →
    p.freeVarFinset ⊆ g.freeVarFinset → (∀ y ∈ ys, y ∈ g.freeVarFinset) →
    p ∈ S → bindAllBlock L ys (g.imp p) ∈ S ∧ bindExBlock L ys (g ⊓ p) ∈ S)

structure GuardedFragmentData (L : Language.{u, v}) where
  fragment : Set ℕ → Set (L.Relations 2) → Bool → Bool → Set (L.Formula ℕ)
  finiteVariableFragment : ℕ → Set (L.Relations 2) → Bool → Set (L.Formula ℕ)
  admissible : Set (L.Relations 2) → Option (L.Relations 2) →
    (M : Type w) → L.Structure M → Prop
  satisfiable : Bool → Set (L.Formula ℕ) → Set (L.Relations 2) →
    Option (L.Relations 2) → L.Formula ℕ → Prop

/-- The guarded fragment over a relational signature with equality is the least family
containing atoms and closed under negation, disjunction, conjunction, implication, and
`∀ ys, G → φ` and `∃ ys, G ∧ φ`, where the atomic guard contains every free variable of
`φ` and every variable being quantified. Blocks are nonempty lists of distinct names.

Names are natural numbers, binding is capture avoiding, and bound names may be reused in
nested scopes. `fragment V T guardsOnly singleton` uses only names in `V`; designated
transitive symbols `T` may occur everywhere when `guardsOnly = false`, and only as guards
when `guardsOnly = true`. `singleton = true` permits only one name per quantifier block.
The ordinary GF is the instance `V = Set.univ`, `T = ∅`, and both flags false.

For `k ≥ 1`, GFᵏ consists of formulas admitting a construction with one finite pool of
at most `k` names, counting bound and free names and permitting capture-avoiding reuse of
bound names. At `k = 2` we use the singleton-quantifier presentation; the pool `{0, 1}`
gives the instance `x = 0`, `y = 1`, and the quantified name must occur free in the guard.
Equality is atomic and may serve as a guard in every instance.

An admissible nonempty model interprets every symbol in `T` transitively and, when the
optional functional symbol is present, interprets it as a partial function: each input
has at most one output. Satisfiability of a sentence in a chosen fragment means that it
has such a model; finite satisfiability additionally requires a finite domain. Model
domains range over `Type w`. Choosing no functional symbol gives the transitive extensions;
choosing `T = ∅` and one functional symbol gives the functional extension.

Sources: Kazakov and de Nivelle, *A resolution decision procedure for the guarded fragment
with transitive guards* (2004), Section 1, doi:10.1007/978-3-540-25984-8_7;
Kieroński and Tendera, *Finite satisfiability of the two-variable guarded fragment with
transitive guards and related variants* (2018), Sections 1–2,
https://arxiv.org/abs/1611.03267v3, doi:10.1145/3174805; and Grädel,
*On the restraining power of guards* (1999), Section 5.2, doi:10.2307/2586808. -/
@[nolint unusedArguments]
def guardedFragment (L : Language.{u, v}) [L.IsRelational] :
    { d : GuardedFragmentData.{u, v, w} L //
      (∀ V T guardsOnly singleton,
        guardedClosure L V T guardsOnly singleton (d.fragment V T guardsOnly singleton) ∧
        ∀ S, guardedClosure L V T guardsOnly singleton S →
          d.fragment V T guardsOnly singleton ⊆ S) ∧
      (∀ k, 1 ≤ k → ∀ T guardsOnly,
        d.finiteVariableFragment k T guardsOnly =
          {p | ∃ V : Finset ℕ, V.card ≤ k ∧
            p ∈ d.fragment (↑V : Set ℕ) T guardsOnly (k == 2)}) ∧
      (∀ T f (M : Type w) (inst : L.Structure M),
        d.admissible T f M inst ↔
          (∀ r ∈ T, @Sentence.Realize L M inst r.transitive) ∧
          (∀ r, f = some r → ∀ x y z : M,
            @Structure.RelMap L M inst 2 r ![x, y] →
            @Structure.RelMap L M inst 2 r ![x, z] → y = z)) ∧
      (∀ finite S T f p,
        d.satisfiable finite S T f p ↔
          p ∈ S ∧ p.freeVarFinset = ∅ ∧
          ∃ (M : Type w) (inst : L.Structure M),
            Nonempty M ∧ (finite = true → Finite M) ∧ d.admissible T f M inst ∧
            ∀ a : ℕ → M, @Formula.Realize L M inst ℕ p a) } :=
  ⟨{ fragment := fun V T guardsOnly singleton =>
       {p | ∀ S, guardedClosure L V T guardsOnly singleton S → p ∈ S}
     finiteVariableFragment := fun k T guardsOnly =>
       {p | ∃ V : Finset ℕ, V.card ≤ k ∧
         ∀ S, guardedClosure L (↑V : Set ℕ) T guardsOnly (k == 2) S → p ∈ S}
     admissible := fun T f M inst =>
       (∀ r ∈ T, @Sentence.Realize L M inst r.transitive) ∧
       (∀ r, f = some r → ∀ x y z : M,
         @Structure.RelMap L M inst 2 r ![x, y] →
         @Structure.RelMap L M inst 2 r ![x, z] → y = z)
     satisfiable := fun finite S T f p =>
       p ∈ S ∧ p.freeVarFinset = ∅ ∧
         ∃ (M : Type w) (inst : L.Structure M),
           Nonempty M ∧ (finite = true → Finite M) ∧
           ((∀ r ∈ T, @Sentence.Realize L M inst r.transitive) ∧
             (∀ r, f = some r → ∀ x y z : M,
               @Structure.RelMap L M inst 2 r ![x, y] →
               @Structure.RelMap L M inst 2 r ![x, z] → y = z)) ∧
           ∀ a : ℕ → M, @Formula.Realize L M inst ℕ p a },
    fun V T guardsOnly singleton => ⟨by
      -- The intersection of all closed families is itself closed.
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp hV hA S hS
        exact hS.1 p hp hV hA
      · intro p hp S hS
        exact hS.2.1 p (hp S hS)
      · intro p hp q hq S hS
        exact hS.2.2.1 p (hp S hS) q (hq S hS)
      · intro p hp q hq S hS
        exact hS.2.2.2.1 p (hp S hS) q (hq S hS)
      · intro p hp q hq S hS
        exact hS.2.2.2.2.1 p (hp S hS) q (hq S hS)
      · intro ys g p h₁ h₂ h₃ h₄ h₅ h₆ h₇ hp
        exact ⟨fun S hS => (hS.2.2.2.2.2 ys g p h₁ h₂ h₃ h₄ h₅ h₆ h₇ (hp S hS)).1,
          fun S hS => (hS.2.2.2.2.2 ys g p h₁ h₂ h₃ h₄ h₅ h₆ h₇ (hp S hS)).2⟩,
      fun _ hS _ hp => hp _ hS⟩,
    fun _ _ _ _ => rfl,
    fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ => Iff.rfl⟩

end MathlibExt.Logic.GuardedFragmentWanted
