/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.MonadicOrder
public import MathlibExt.NumberTheory.CobhamBaseDependence

namespace WantedExt.Logic.MSOPlusPWanted

open Cslib.Logic.MonadicOrder

universe u

/-- **MSO+P formulas.** A formula $\varphi$ of $\mathsf{MSO{+}P}$ over $\Sigma$ with $n$ free
position variables and $m$ free set variables is either an $\mathsf{MSO}$ formula, an implication
$(\varphi \to \psi)$, a universal position quantification $(\forall x.\,\varphi)$, a universal set
quantification $(\forall X.\,\varphi)$, or an ultimately periodic quantification
$(\mathsf{P}X.\,\varphi)$. -/
inductive FormulaP (A : Type u) : ℕ → ℕ → Type u where
  | mso {n m : ℕ} : Formula A n m → FormulaP A n m
  | imp {n m : ℕ} : FormulaP A n m → FormulaP A n m → FormulaP A n m
  | all {n m : ℕ} : FormulaP A (n + 1) m → FormulaP A n m
  | allSet {n m : ℕ} : FormulaP A n (m + 1) → FormulaP A n m
  | allP {n m : ℕ} : FormulaP A n (m + 1) → FormulaP A n m

/-- **Omega-word model.** The $\omega$-word model of $w : \mathbb{N} \to \Sigma$ is
$(\mathbb{N}, <, (P_a)_{a \in \Sigma})$ where $P_a = \{n \mid w(n) = a\}$. -/
def omegaModel {A : Type u} (w : ℕ → A) : Model A where
  Carrier := ℕ
  order := inferInstance
  inhabited := inferInstance
  predicate := fun a => {n | w n = a}

/-- **MSO+P over omega-words.** The interpretation of monadic second-order logic with the ultimately
periodic quantifier over $\omega$-words on a finite alphabet $\Sigma$, extending the monadic
second-order interpretation: evaluation of formulas in $\omega$-words, where first-order quantifiers
range over positions, set quantifiers over arbitrary sets, and $\mathsf{P}X.\,\varphi(X)$ holds iff
$\varphi(X)$ holds for every ultimately periodic $X \subseteq \mathbb{N}$; truth of sentences,
satisfiability over $\omega$-words, and the predicate $\mathsf{U}_1(X)$ holding iff gaps between
consecutive elements of $X$ are unbounded. -/
structure MSOPlusPData (A : Type u) [Finite A] where
  -- Evaluation of MSO+P formulas in omega-words.
  realizeP : ∀ {n m}, FormulaP A n m → (Fin n → ℕ) → (Fin m → Set ℕ) → (ℕ → A) → Prop
  -- MSO formulas are evaluated in the omega-word model with full set quantification.
  realizeP_mso : ∀ {n m} (φ : Formula A n m) (elem : Fin n → ℕ) (sets : Fin m → Set ℕ) (w : ℕ → A),
    realizeP (FormulaP.mso φ) elem sets w ↔ φ.realize (omegaModel w) .full elem sets
  -- Implication.
  realizeP_imp : ∀ {n m} (φ ψ : FormulaP A n m) (elem : Fin n → ℕ) (sets : Fin m → Set ℕ) (w : ℕ →
    A),
    realizeP (FormulaP.imp φ ψ) elem sets w ↔ (realizeP φ elem sets w → realizeP ψ elem sets w)
  -- Universal position quantification ranges over all positions.
  realizeP_all : ∀ {n m} (φ : FormulaP A (n + 1) m) (elem : Fin n → ℕ) (sets : Fin m →
    Set ℕ) (w : ℕ → A),
    realizeP (FormulaP.all φ) elem sets w ↔ ∀ a : ℕ, realizeP φ (Fin.cons a elem) sets w
  -- Universal set quantification ranges over arbitrary sets.
  realizeP_allSet : ∀ {n m} (φ : FormulaP A n (m + 1)) (elem : Fin n → ℕ) (sets : Fin m →
    Set ℕ) (w : ℕ → A),
    realizeP (FormulaP.allSet φ) elem sets w ↔ ∀ s : Set ℕ, realizeP φ elem (Fin.cons s sets) w
  -- The ultimately periodic quantifier ranges over ultimately periodic sets.
  realizeP_allP : ∀ {n m} (φ : FormulaP A n (m + 1)) (elem : Fin n → ℕ) (sets : Fin m →
    Set ℕ) (w : ℕ → A),
    realizeP (FormulaP.allP φ) elem sets w ↔
      ∀ X : Set ℕ, MetaMathlibExt.IsUltimatelyPeriodicSet X → realizeP φ elem (Fin.cons X sets) w
  -- Truth of a closed formula in an omega-word.
  holdsP : FormulaP A 0 0 → (ℕ → A) → Prop
  -- Truth is evaluation with empty assignments.
  holdsP_eq : ∀ (φ : FormulaP A 0 0) (w : ℕ → A),
    holdsP φ w ↔ realizeP φ Fin.elim0 Fin.elim0 w
  -- Satisfiability over omega-words.
  satisfiable : FormulaP A 0 0 → Prop
  -- A sentence is satisfiable iff true in some omega-word.
  satisfiable_eq : ∀ (φ : FormulaP A 0 0),
    satisfiable φ ↔ ∃ w : ℕ → A, holdsP φ w
  -- The unbounded-gap predicate.
  u1 : Set ℕ → Prop
  -- U1 holds iff gaps between consecutive elements are unbounded.
  u1_eq : ∀ (X : Set ℕ),
    u1 X ↔ ∀ k : ℕ, ∃ x y : ℕ, x ∈ X ∧ y ∈ X ∧ x < y ∧
      (∀ z : ℕ, x < z → z < y → z ∉ X) ∧ k ≤ y - x

/-- **Monadic second-order logic with the ultimately periodic quantifier.** $\mathsf{MSO{+}P}$ over
$\omega$-words on a finite alphabet $\Sigma$ is monadic second-order logic, with position and set
quantifiers ranging over positions and arbitrary sets, extended by $\mathsf{P}X.\,\varphi(X)$ true
iff $\varphi(X)$ holds for every ultimately periodic $X \subseteq \mathbb{N}$ (some period $p \geq
1$ and threshold $n_0$ with $x \in X \iff x+p \in X$ for $x \geq n_0$). A sentence is satisfiable
over $\omega$-words iff true in some $(\mathbb{N}, <, (P_a)_{a \in \Sigma})$. The predicate
$\mathsf{U}_1(X)$ holds iff for every $k$ two consecutive elements of $X$ are at distance at least
$k$. Source: M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, "Undecidability
of a weak version of MSO+U", Logical Methods in Computer Science 16(1), 2020, paper 12,
Section 1. -/
def_wanted msoPlusP {A : Type u} [Finite A] : MSOPlusPData A

end WantedExt.Logic.MSOPlusPWanted
