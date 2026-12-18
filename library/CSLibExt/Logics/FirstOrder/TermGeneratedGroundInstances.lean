/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics

/-!
# Term-generated models of ground instances

A first-order structure (possibly empty) in which every element is denoted by a ground term models
all ground instances of a set of formulas exactly when it models their universal closures.
This extends the superposition result for clauses with equality to arbitrary first-order formulas.

## References

- Uwe Waldmann, *Automated Reasoning II*, lecture notes, Max Planck Institute for Informatics,
  Summer Term 2024, §3.4, Lemma 3.10, p. 59.
  <https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf>
-/

public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

/-- **Term-generated models of ground instances.** Let $M$ be a structure, possibly empty, for a
first-order language $L$ in which every element is the value of a ground $L$-term. Let $N$ be
any set of formulas, each with a finite context of free variables. Then $M$ models the theory
of all sentences obtained by simultaneously substituting ground terms for the free variables
of formulas in $N$ if and only if $M$ models the theory of their universal closures.
There is no finiteness assumption on $N$. A formula in the zero-variable context has just the
empty assignment of ground terms; the empty clause can be represented by the false sentence
in that context.
This generalizes Waldmann, *Automated Reasoning II*, §3.4, Lemma 3.10, p. 59, from clauses with
equality to arbitrary formulas. -/
theorem model_groundInstances_iff {L : Language} {M : Type*} [L.Structure M]
    (hgen : Function.Surjective (fun t : L.Term Empty ↦ t.realize (Empty.elim : Empty → M)))
    (N : Set (Σ n : ℕ, L.Formula (Fin n))) :
    (M ⊨ {ψ : L.Sentence | ∃ c ∈ N, ∃ σ : Fin c.1 → L.Term Empty, c.2.subst σ = ψ}) ↔
      (M ⊨ (fun c : Σ n : ℕ, L.Formula (Fin n) ↦
        (BoundedFormula.relabel Sum.inr c.2).alls) '' N) := by
  have realize_ground (c : Σ n : ℕ, L.Formula (Fin n)) (σ : Fin c.1 → L.Term Empty) :
      (M ⊨ (c.2.subst σ : L.Sentence)) ↔
        c.2.Realize (fun i ↦ (σ i).realize (Empty.elim : Empty → M)) := by
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
      Subsingleton.elim (default : Empty → M) Empty.elim, Formula.boundedFormula_realize_eq_realize]
  have realize_closure (c : Σ n : ℕ, L.Formula (Fin n)) :
      (M ⊨ ((BoundedFormula.relabel Sum.inr c.2).alls : L.Sentence)) ↔
        ∀ v : Fin c.1 → M, c.2.Realize v :=
    BoundedFormula.realize_alls.trans (forall_congr' fun _ ↦ Formula.realize_relabel_sumInr c.2)
  rw [Theory.model_iff, Theory.model_iff]
  constructor
  · rintro h _ ⟨c, hc, rfl⟩
    refine (realize_closure c).mpr fun v ↦ ?_
    choose σ hσ using fun i ↦ hgen (v i)
    rw [← funext hσ]
    exact (realize_ground c σ).mp (h _ ⟨c, hc, σ, rfl⟩)
  · rintro h _ ⟨c, hc, σ, rfl⟩
    exact (realize_ground c σ).mpr ((realize_closure c).mp (h _ ⟨c, hc, rfl⟩) _)

end Cslib.Logic.FOL
