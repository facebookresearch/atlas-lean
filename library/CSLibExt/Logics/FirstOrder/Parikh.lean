/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.FirstOrder.Arithmetic
public import CSLibExt.Logics.FirstOrder.CompletenessUncountable
public import MathlibExt.ModelTheory.BoundedInduction

/-!
# Bounding existential witnesses in first-order proofs

Soundness and completeness identify provability of the universally closed sentences with
validity in all nonempty models, so the cut argument gives a bound in the proof calculus itself.
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder Language

variable {L : Language} {T : L.Theory} {k : ℕ}

/-- **Provability of a universal closure.** For a theory $T$ and a formula $A$ with $k$ free
variables, this means that there is a first-order derivation of $\forall x_1\ldots\forall x_k A$
from finitely many axioms of $T$. -/
def ProvesClosure (T : L.Theory) (A : L.Formula (Fin k)) : Prop :=
  Provable (Formula.relabel Empty.elim '' T)
    (((BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) A).alls : L.Sentence).relabel
      (Empty.elim : Empty → ℕ))

/-- **Soundness and completeness for universal closures.** The sentence $\forall\bar x\,A$ has a
first-order proof from $T$ exactly when $T\models A$ under every assignment. -/
theorem provesClosure_iff_models {A : L.Formula (Fin k)} : ProvesClosure T A ↔ T ⊨ᵇ A := by
  delta ProvesClosure
  rw [provable_iff_models_general, Theory.models_formula_iff,
    Theory.models_formula_iff]
  constructor
  · intro h M a
    have hc := h M (fun _ ↦ Classical.choice M.nonempty')
    rw [Formula.realize_relabel] at hc
    exact (Formula.realize_relabel_sumInr A).mp ((BoundedFormula.realize_alls.mp hc) a)
  · intro h M v
    rw [Formula.realize_relabel, BoundedFormula.realize_alls]
    exact fun a ↦ (Formula.realize_relabel_sumInr A).mpr (h M a)

/-- **Parikh's bounding theorem.** Let $T$ be a theory of arithmetic with universal closures of
bounded formulas as axioms and term bounds on its operations. If $T\vdash\forall\bar x\,\exists y\,
\varphi(\bar x,y)$ for a bounded formula $\varphi$, there is a term $t(\bar x)$ for which
$T\vdash\forall\bar x\,\exists y\le t(\bar x)\,\varphi(\bar x,y)$.

Source: [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity
Theory* (§5.1, Theorem 5.1.1)][Krajicek1995BoundedArithmetic] (not read; unverified);
[S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*
(§III.2)][CookNguyen2010ProofComplexity] (not read; unverified). -/
theorem parikh_bound [L.IsOrdered] (H : T.HasArithmeticBounds)
    (hT : ∀ σ ∈ T, BoundedFormula.IsUniversallyTermBounded σ)
    {φ : L.BoundedFormula (Fin k) 1} (hφ : φ.IsTermBounded) (h : ProvesClosure T φ.ex) :
    ∃ t : L.Term (Fin k), ProvesClosure T (φ.existsLETerm t) := by
  obtain ⟨t, ht⟩ := Theory.exists_term_bound_of_universallyTermBounded H hT hφ
    (provesClosure_iff_models.mp h)
  exact ⟨t, provesClosure_iff_models.mpr ht⟩

namespace Arithmetic

local notation "Lₐ" => ArithmeticLanguage.sum Language.order

/-- **Ordinary bounded arithmetic.** In the signature $0,S,+,\cdot,\le$, the theory
$I\Delta_0=\mathrm{PA}^{-}\cup\mathrm{LNP}(\Delta_0)$ consists of ordered arithmetic without
induction and the least-number scheme for all term-bounded formulas with parameters. Its function
symbols are those of Peano arithmetic; the sole relation symbol is $\le$. -/
def iDeltaZero : (Lₐ).Theory :=
  ArithmeticOperations.iDeltaZero (L := Lₐ)
    ⟨.inl ArithmeticFunctions.zero, .inl ArithmeticFunctions.succ,
      .inl ArithmeticFunctions.add, .inl ArithmeticFunctions.mul⟩

/-- **Parikh's theorem for ordinary bounded arithmetic.** If
$I\Delta_0\vdash\forall\bar x\,\exists y\,\varphi(\bar x,y)$ for a bounded formula, there is a
term $t$ in $0,S,+,\cdot$ such that $I\Delta_0\vdash\forall\bar x\,\exists y\le t(\bar x)\,
\varphi(\bar x,y)$. -/
theorem parikh_iDeltaZero {φ : (Lₐ).BoundedFormula (Fin k) 1} (hφ : φ.IsTermBounded)
    (h : ProvesClosure iDeltaZero φ.ex) : ∃ t, ProvesClosure iDeltaZero (φ.existsLETerm t) := by
  let A : ArithmeticOperations Lₐ := ⟨.inl ArithmeticFunctions.zero, .inl ArithmeticFunctions.succ,
    .inl ArithmeticFunctions.add, .inl ArithmeticFunctions.mul⟩
  have hA : A.Exhaustive := by
    rintro ⟨r, f | f⟩
    · cases f <;> simp [A]
    · exact isEmptyElim f
  obtain ⟨t, ht⟩ := A.iDeltaZero_term_bound hA hφ (provesClosure_iff_models.mp h)
  exact ⟨t, provesClosure_iff_models.mpr ht⟩

end Arithmetic

end Cslib.Logic.FOL
