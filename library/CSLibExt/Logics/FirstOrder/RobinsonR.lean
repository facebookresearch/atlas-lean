/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Arithmetic

/-!
# Robinson's theory R

Robinson's theory $\mathsf R$ in the first-order language of arithmetic, with the function symbols
$0$, $S$, $+$ and $\cdot$ and equality, axiomatized by five schemas indexed by natural numbers.
The numerals come from `Cslib.Logic.FOL.Arithmetic.numeral`, carried into a context of bound
variables by `FirstOrder.Language.Term.relabel`. The abbreviation $u \leqslant t$, that is
$\exists z\,(z + u = t)$, is `Cslib.Logic.FOL.Arithmetic.leF`, and the finite disjunction
$x = \underline 0 \vee \dots \vee x = \underline n$ of the fourth schema is
`Cslib.Logic.FOL.Arithmetic.eqNumeralDisj`. As everywhere in Mathlib's first-order syntax,
$\varphi \vee \psi$ is the formula $\neg\varphi \to \psi$ and $\exists$ is $\neg\forall\neg$.

The standard model $\mathbb N$ satisfies every axiom (`Cslib.Logic.FOL.Arithmetic.nat_models_R`);
the lemmas before it compute the meaning of $u \leqslant t$ and of the finite disjunction in
$\mathbb N$.
-/

@[expose] public section

namespace Cslib.Logic.FOL.Arithmetic

open FirstOrder FirstOrder.Language

/-- **The abbreviation $u \leqslant t$.** For terms $u$ and $t$ of the language of arithmetic
whose variables are among $k$ bound variables, $u \leqslant t$ is the formula
$\exists z\,(z + u = t)$, with $z$ on the left of the sum, where $z$ is a variable that occurs in
neither $u$ nor $t$. When the $k$ bound variables of $u$ and $t$ are numbered $0, \dots, k - 1$,
the quantified variable $z$ is the new bound variable number $k$, and $u$ and $t$ are carried
unchanged into the context of $k + 1$ bound variables.

Source: [T. Kurahashi and A. Visser, *Certified $\Sigma_1$-sentences* (Section 2, Definition 2.1
and the remarks after it, pp. 289–290)][kurahashi2026certified] (not read; unverified), and
[A. Visser, *Essential hereditary undecidability* (Section 2.2, Remark 1,
p. 532)][visser2024essential] (not read; unverified). -/
def leF {k : ℕ} (u t : ArithmeticLanguage.Term (Empty ⊕ Fin k)) :
    ArithmeticLanguage.BoundedFormula Empty k :=
  (eqF (tAdd (Term.var (Sum.inr (Fin.last k))) (u.relabel (Sum.map id Fin.castSucc)))
    (t.relabel (Sum.map id Fin.castSucc))).ex

/-- **Disjunction of equations with numerals.** For a term $x$ of the language of arithmetic
whose variables are among $k$ bound variables and a natural number $n$, this is the disjunction
$x = \underline 0 \vee x = \underline 1 \vee \dots \vee x = \underline n$ of the $n + 1$
equations $x = \underline j$ for $0 \le j \le n$, grouped from the left, where $\underline j$ is
the numeral of $j$. It has no other disjunct (in particular no $\bot$), so for $n = 0$ it is the
single equation $x = \underline 0$.

Source: derived here. -/
def eqNumeralDisj {k : ℕ} (x : ArithmeticLanguage.Term (Empty ⊕ Fin k)) :
    ℕ → ArithmeticLanguage.BoundedFormula Empty k
  | 0 => eqF x ((numeral 0).relabel Sum.inl)
  | n + 1 => eqNumeralDisj x n ⊔ eqF x ((numeral (n + 1)).relabel Sum.inl)

/-- **Robinson's theory R.** Robinson's theory $\mathsf R$ is the theory in the language of
arithmetic, with the function symbols $0$, $S$, $+$ and $\cdot$ and equality, axiomatized by the
following sentences, one for each choice of the natural numbers $m$ and $n$, where
$\underline n$ is the numeral of $n$ (the term $S(S(\cdots S(0)\cdots))$ with $n$ applications
of $S$), and $u \leqslant t$ abbreviates $\exists z\,(z + u = t)$ for a variable $z$ that occurs
in neither $u$ nor $t$:

1. $\underline m + \underline n = \underline{m + n}$;
2. $\underline m \cdot \underline n = \underline{m n}$;
3. $\underline m \neq \underline n$, for $m \neq n$;
4. $\forall x\,\bigl(x \leqslant \underline n \to (x = \underline 0 \vee x = \underline 1 \vee
   \dots \vee x = \underline n)\bigr)$;
5. $\forall x\,(x \leqslant \underline n \vee \underline n \leqslant x)$.

Here $m + n$ and $m n$ are the sum and the product of $m$ and $n$ in $\mathbb N$. The
disjunction in the fourth schema has exactly the $n + 1$ disjuncts $x = \underline j$ for
$0 \le j \le n$, so for $n = 0$ it is the single equation $x = \underline 0$. The theory is
given by this set of axioms.

Source: [T. Kurahashi and A. Visser, *Certified $\Sigma_1$-sentences* (Section 2, Definition 2.1
and the remarks after it, pp. 289–290)][kurahashi2026certified] (not read; unverified), and
[A. Visser, *Essential hereditary undecidability* (Section 2.2, Remark 1,
p. 532)][visser2024essential] (not read; unverified). -/
def RTheory : ArithmeticLanguage.Theory :=
  {φ | (∃ m n : ℕ, φ = eqF (tAdd ((numeral m).relabel Sum.inl) ((numeral n).relabel Sum.inl))
          ((numeral (m + n)).relabel Sum.inl)) ∨
      (∃ m n : ℕ, φ = eqF (tMul ((numeral m).relabel Sum.inl) ((numeral n).relabel Sum.inl))
          ((numeral (m * n)).relabel Sum.inl)) ∨
      (∃ m n : ℕ, m ≠ n ∧
          φ = (eqF ((numeral m).relabel Sum.inl) ((numeral n).relabel Sum.inl)).not) ∨
      (∃ n : ℕ, φ = ((leF (bvar 0) ((numeral n).relabel Sum.inl)).imp
          (eqNumeralDisj (bvar 0) n)).all) ∨
      (∃ n : ℕ, φ = (leF (bvar 0) ((numeral n).relabel Sum.inl) ⊔
          leF ((numeral n).relabel Sum.inl) (bvar 0)).all)}

/-- **Numerals in a context of bound variables.** In the standard model $\mathbb N$, the numeral
of $n$, viewed as a term in a context of $k$ bound variables, has the value $n$ under every
assignment of the variables.

Source: derived here. The proof applies `FirstOrder.Language.Term.realize_relabel` and
`Cslib.Logic.FOL.Arithmetic.realize_numeral`. -/
theorem realize_relabel_numeral {k : ℕ} (n : ℕ) (v : Empty → ℕ) (xs : Fin k → ℕ) :
    ((numeral n).relabel (Sum.inl : Empty → Empty ⊕ Fin k)).realize (Sum.elim v xs) = n := by
  rw [Term.realize_relabel]
  exact realize_numeral n _

/-- **The abbreviation $u \leqslant t$ in $\mathbb N$.** In the standard model $\mathbb N$, the
formula $u \leqslant t$, that is $\exists z\,(z + u = t)$, holds under an assignment of the
variables exactly when the value of $u$ is at most the value of $t$.

Source: derived here. -/
theorem realize_leF {k : ℕ} (u t : ArithmeticLanguage.Term (Empty ⊕ Fin k)) (v : Empty → ℕ)
    (xs : Fin k → ℕ) :
    (leF u t).Realize v xs ↔ u.realize (Sum.elim v xs) ≤ t.realize (Sum.elim v xs) := by
  have hlift (s : ArithmeticLanguage.Term (Empty ⊕ Fin k)) (a : ℕ) :
      (s.relabel (Sum.map id Fin.castSucc)).realize
          (Sum.elim v (Fin.snoc (α := fun _ => ℕ) xs a)) = s.realize (Sum.elim v xs) := by
    rw [Term.realize_relabel]
    congr 1
    funext i
    rcases i with i | i
    · exact i.elim
    · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, Fin.snoc_castSucc]
  rw [leF, BoundedFormula.realize_ex]
  have hz (a : ℕ) : (Term.var (Sum.inr (Fin.last k)) :
      ArithmeticLanguage.Term (Empty ⊕ Fin (k + 1))).realize
        (Sum.elim v (Fin.snoc (α := fun _ => ℕ) xs a)) = a := by
    simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  constructor
  · rintro ⟨a, ha⟩
    change (tAdd _ _).realize _ = _ at ha
    rw [realize_tAdd, hz, hlift, hlift] at ha
    omega
  · intro h
    refine ⟨t.realize (Sum.elim v xs) - u.realize (Sum.elim v xs), ?_⟩
    change (tAdd _ _).realize _ = _
    rw [realize_tAdd, hz, hlift, hlift]
    omega

/-- **The finite disjunction of equations in $\mathbb N$.** In the standard model $\mathbb N$, the
disjunction $x = \underline 0 \vee \dots \vee x = \underline n$ holds under an assignment of the
variables exactly when the value of $x$ is at most $n$.

Source: derived here. -/
theorem realize_eqNumeralDisj {k : ℕ} (x : ArithmeticLanguage.Term (Empty ⊕ Fin k)) (n : ℕ)
    (v : Empty → ℕ) (xs : Fin k → ℕ) :
    (eqNumeralDisj x n).Realize v xs ↔ x.realize (Sum.elim v xs) ≤ n := by
  induction n with
  | zero =>
    change x.realize (Sum.elim v xs) =
      ((numeral 0).relabel Sum.inl).realize (Sum.elim v xs) ↔ _
    rw [realize_relabel_numeral]
    omega
  | succ n ih =>
    rw [eqNumeralDisj, BoundedFormula.realize_sup, ih]
    change _ ∨ x.realize (Sum.elim v xs) =
      ((numeral (n + 1)).relabel Sum.inl).realize (Sum.elim v xs) ↔ _
    rw [realize_relabel_numeral]
    omega

/-- **$\mathbb N$ is a model of Robinson's R.** Every axiom of Robinson's theory $\mathsf R$ holds
in the standard model $\mathbb N$, where $0$, $S$, $+$ and $\cdot$ have their usual meanings.

Source: derived here. -/
theorem nat_models_R : ∀ ψ ∈ RTheory, (ℕ ⊨ ψ) := by
  intro ψ hψ
  rw [sentence_realize_iff]
  rcases hψ with ⟨m, n, rfl⟩ | ⟨m, n, rfl⟩ | ⟨m, n, hmn, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · change (tAdd _ _).realize (Sum.elim _ _) = _
    rw [realize_tAdd, realize_relabel_numeral, realize_relabel_numeral, realize_relabel_numeral]
  · change (tMul _ _).realize (Sum.elim _ _) = _
    rw [realize_tMul, realize_relabel_numeral, realize_relabel_numeral, realize_relabel_numeral]
  · change ¬ (((numeral m).relabel Sum.inl).realize (Sum.elim _ _) =
      ((numeral n).relabel Sum.inl).realize (Sum.elim _ _))
    rw [realize_relabel_numeral, realize_relabel_numeral]
    exact hmn
  · rw [realize_all_formula]
    intro a
    rw [BoundedFormula.realize_imp, realize_leF, realize_eqNumeralDisj, realize_bvar,
      realize_relabel_numeral]
    exact id
  · rw [realize_all_formula]
    intro a
    rw [BoundedFormula.realize_sup, realize_leF, realize_leF, realize_bvar,
      realize_relabel_numeral]
    exact le_total a n

end Cslib.Logic.FOL.Arithmetic
