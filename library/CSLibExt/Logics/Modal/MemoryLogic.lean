/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Set.Defs

/-!
# Monomodal memory logic

The language of monomodal memory logic, over a countably infinite supply of propositional letters,
extends basic modal logic with a unary remember operator and a nullary known test. A memory model
is a single-relation Kripke model (`Cslib.Modal.KripkeModel`) together with a set of worlds, its
memory. Remembering a world adds it to the memory without moving the evaluation; the known test
asks whether the current world is in the memory. A formula is satisfiable when it holds at some
world of some memory model whose memory is empty.

## Main definitions

* `Cslib.Modal.MemoryLogic.Formula`: the formulas, with `Cslib.Modal.MemoryLogic.Formula.box`,
  `Cslib.Modal.MemoryLogic.Formula.or` and `Cslib.Modal.MemoryLogic.Formula.imp` as
  abbreviations.
* `Cslib.Modal.MemoryLogic.MemoryModel`: Kripke models with a memory.
* `Cslib.Modal.MemoryLogic.MemoryModel.Satisfies`: satisfaction.
* `Cslib.Modal.MemoryLogic.Satisfiable`: satisfiability with initially empty memory.

## Main statements

* `Cslib.Modal.MemoryLogic.MemoryModel.satisfies_atom`, `…satisfies_known`, `…satisfies_neg`,
  `…satisfies_and`, `…satisfies_dia`, `…satisfies_remember`: the clauses of satisfaction.
* `Cslib.Modal.MemoryLogic.Formula.box_def`, `…or_def`, `…imp_def`: the abbreviations unfolded.
* `Cslib.Modal.MemoryLogic.satisfiable_iff`: satisfiability unfolded.

## Conventions

* The propositional letters form a countably infinite type: every declaration taking formulas
  asks for `[Countable Atom] [Infinite Atom]`.
* The page takes $\vee$, $\to$ and $\Box$ as abbreviations without giving their expansions;
  reading them as $\neg(\neg\varphi \wedge \neg\psi)$, $\neg(\varphi \wedge \neg\psi)$ and
  $\neg\Diamond\neg\varphi$ is a formalisation convention.
* The memory is a set of worlds; the empty memory is `∅`.
* Satisfiability quantifies over memory models whose worlds form a type in a fixed universe.

Related: `Cslib.Modal.KripkeModel.Satisfies`, `Cslib.Modal.StepwiseRemoval.Satisfiable`,
`Cslib.Modal.RelationChanging.Formula.Satisfiable`.
-/

public section

namespace Cslib.Modal.MemoryLogic

universe u v

/-- **Formulas of monomodal memory logic.** For a countably infinite type of propositional
letters, the formulas are generated as follows: every letter $p$ is a formula; the known test
$\mathsf k$ is a formula; if $\varphi$ and $\psi$ are formulas, then so are $\neg\varphi$,
$\varphi \wedge \psi$, the possibility formula $\Diamond\varphi$ and the remember formula
$\mathsf r\varphi$.

Source: as defined on the repository page [Monomodal memory logic](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/monomodal-memory-logic.md),
which credits [C. Areces, R. Fervari, G. Hoffmann and M. Martel, *Undecidability of
Relation-Changing Modal Logics* (§3, Definitions 4–5 and the definition of satisfiability,
pp. 4–5)][areces2018undecidability] (not read; unverified). -/
inductive Formula (Atom : Type u) [Countable Atom] [Infinite Atom] : Type u where
  | atom : Atom → Formula Atom
  | known : Formula Atom
  | neg : Formula Atom → Formula Atom
  | and : Formula Atom → Formula Atom → Formula Atom
  | dia : Formula Atom → Formula Atom
  | remember : Formula Atom → Formula Atom
  deriving DecidableEq, Repr

namespace Formula

variable {Atom : Type u} [Countable Atom] [Infinite Atom]

/-- **Necessity in memory logic.** For a formula $\varphi$ of monomodal memory logic, the
necessity formula $\Box\varphi$ is an abbreviation. The page gives no expansion; reading
$\Box\varphi$ as $\neg\Diamond\neg\varphi$ is a formalisation convention.

Source: as defined on the repository page [Monomodal memory logic](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/monomodal-memory-logic.md),
which credits [C. Areces, R. Fervari, G. Hoffmann and M. Martel, *Undecidability of
Relation-Changing Modal Logics* (§3, Definitions 4–5 and the definition of satisfiability,
pp. 4–5)][areces2018undecidability] (not read; unverified). -/
def box (φ : Formula Atom) : Formula Atom := .neg (.dia (.neg φ))

/-- **Disjunction in memory logic.** For formulas $\varphi$ and $\psi$ of monomodal memory logic,
the disjunction $\varphi \vee \psi$ is an abbreviation. The page gives no expansion; reading
$\varphi \vee \psi$ as $\neg(\neg\varphi \wedge \neg\psi)$ is a formalisation convention.

Source: as defined on the repository page [Monomodal memory logic](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/monomodal-memory-logic.md),
which credits [C. Areces, R. Fervari, G. Hoffmann and M. Martel, *Undecidability of
Relation-Changing Modal Logics* (§3, Definitions 4–5 and the definition of satisfiability,
pp. 4–5)][areces2018undecidability] (not read; unverified). -/
def or (φ ψ : Formula Atom) : Formula Atom := .neg (.and (.neg φ) (.neg ψ))

/-- **Implication in memory logic.** For formulas $\varphi$ and $\psi$ of monomodal memory logic,
the implication $\varphi \to \psi$ is an abbreviation. The page gives no expansion; reading
$\varphi \to \psi$ as $\neg(\varphi \wedge \neg\psi)$ is a formalisation convention.

Source: as defined on the repository page [Monomodal memory logic](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/monomodal-memory-logic.md),
which credits [C. Areces, R. Fervari, G. Hoffmann and M. Martel, *Undecidability of
Relation-Changing Modal Logics* (§3, Definitions 4–5 and the definition of satisfiability,
pp. 4–5)][areces2018undecidability] (not read; unverified). -/
def imp (φ ψ : Formula Atom) : Formula Atom := .neg (.and φ (.neg ψ))

/-- **Necessity unfolded.** For a formula $\varphi$ of monomodal memory logic, over a countably
infinite type of propositional letters, the necessity formula $\Box\varphi$ is
$\neg\Diamond\neg\varphi$.

Source: derived here. -/
theorem box_def (φ : Formula Atom) : φ.box = .neg (.dia (.neg φ)) := by
  unfold box
  rfl

/-- **Disjunction unfolded.** For formulas $\varphi$ and $\psi$ of monomodal memory logic, over a
countably infinite type of propositional letters, the disjunction $\varphi \vee \psi$ is
$\neg(\neg\varphi \wedge \neg\psi)$.

Source: derived here. -/
theorem or_def (φ ψ : Formula Atom) : φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := by
  unfold or
  rfl

/-- **Implication unfolded.** For formulas $\varphi$ and $\psi$ of monomodal memory logic, over a
countably infinite type of propositional letters, the implication $\varphi \to \psi$ is
$\neg(\varphi \wedge \neg\psi)$.

Source: derived here. -/
theorem imp_def (φ ψ : Formula Atom) : φ.imp ψ = .neg (.and φ (.neg ψ)) := by
  unfold imp
  rfl

end Formula

/-- **Memory models.** A memory model $(W, R, V, S)$ is a Kripke model $(W, R, V)$, with a
nonempty set $W$ of worlds, an accessibility relation $R$ on $W$ and a valuation $V$ of the
propositional letters, together with a memory $S \subseteq W$.

Source: as defined on the repository page [Monomodal memory logic](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/monomodal-memory-logic.md),
which credits [C. Areces, R. Fervari, G. Hoffmann and M. Martel, *Undecidability of
Relation-Changing Modal Logics* (§3, Definitions 4–5 and the definition of satisfiability,
pp. 4–5)][areces2018undecidability] (not read; unverified). -/
structure MemoryModel (World : Type u) (Atom : Type v) extends KripkeModel World Atom where
  /-- The remembered worlds. -/
  memory : Set World

namespace MemoryModel

variable {World : Type u} {Atom : Type v} [Countable Atom] [Infinite Atom]

/-- **Satisfaction in monomodal memory logic.** Let $(W, R, V, S)$ be a memory model over a
countably infinite type of propositional letters and $w \in W$. A letter $p$ holds at $w$ when
$w \in V(p)$; $\neg\varphi$ holds when $\varphi$ does not; $\varphi \wedge \psi$ holds when both
hold; $\Diamond\varphi$ holds when $\varphi$ holds at some $v$ with $w \mathrel{R} v$, in the same
memory model. The known test $\mathsf k$ holds at $w$ when $w \in S$, and $\mathsf r\varphi$ holds
at $w$ when $\varphi$ holds at $w$ in the memory model $(W, R, V, S \cup \{w\})$: remembering a
world does not move the evaluation to another world.

Source: as defined on the repository page [Monomodal memory logic](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/monomodal-memory-logic.md),
which credits [C. Areces, R. Fervari, G. Hoffmann and M. Martel, *Undecidability of
Relation-Changing Modal Logics* (§3, Definitions 4–5 and the definition of satisfiability,
pp. 4–5)][areces2018undecidability] (not read; unverified). -/
def Satisfies : MemoryModel World Atom → World → Formula Atom → Prop
  | M, w, .atom p => M.valuation w p
  | M, w, .known => w ∈ M.memory
  | M, w, .neg φ => ¬ Satisfies M w φ
  | M, w, .and φ ψ => Satisfies M w φ ∧ Satisfies M w ψ
  | M, w, .dia φ => ∃ v, M.rel w v ∧ Satisfies M v φ
  | M, w, .remember φ => Satisfies { M with memory := insert w M.memory } w φ

/-- **Satisfaction of a letter.** In a memory model $(W, R, V, S)$ over a countably infinite type
of propositional letters, a letter $p$ holds at a world $w$ exactly when $w \in V(p)$.

Source: derived here. -/
@[simp] theorem satisfies_atom (M : MemoryModel World Atom) (w : World) (p : Atom) :
    Satisfies M w (.atom p) ↔ M.valuation w p := by
  simp only [Satisfies]

/-- **Satisfaction of the known test.** In a memory model $(W, R, V, S)$ over a countably infinite
type of propositional letters, the known test $\mathsf k$ holds at a world $w$ exactly when $w$ is
in the memory $S$.

Source: derived here. -/
@[simp] theorem satisfies_known (M : MemoryModel World Atom) (w : World) :
    Satisfies M w (.known : Formula Atom) ↔ w ∈ M.memory := by
  simp only [Satisfies]

/-- **Satisfaction of a negation.** In a memory model $(W, R, V, S)$ over a countably infinite
type of propositional letters, $\neg\varphi$ holds at a world $w$ exactly when $\varphi$ does not
hold at $w$.

Source: derived here. -/
@[simp] theorem satisfies_neg (M : MemoryModel World Atom) (w : World) (φ : Formula Atom) :
    Satisfies M w (.neg φ) ↔ ¬ Satisfies M w φ := by
  simp only [Satisfies]

/-- **Satisfaction of a conjunction.** In a memory model $(W, R, V, S)$ over a countably infinite
type of propositional letters, $\varphi \wedge \psi$ holds at a world $w$ exactly when both
$\varphi$ and $\psi$ hold at $w$.

Source: derived here. -/
@[simp] theorem satisfies_and (M : MemoryModel World Atom) (w : World) (φ ψ : Formula Atom) :
    Satisfies M w (.and φ ψ) ↔ Satisfies M w φ ∧ Satisfies M w ψ := by
  simp only [Satisfies]

/-- **Satisfaction of a possibility formula.** In a memory model $(W, R, V, S)$ over a countably
infinite type of propositional letters, $\Diamond\varphi$ holds at a world $w$ exactly when
$\varphi$ holds, in the same memory model, at some world $v$ with $w \mathrel{R} v$.

Source: derived here. -/
@[simp] theorem satisfies_dia (M : MemoryModel World Atom) (w : World) (φ : Formula Atom) :
    Satisfies M w (.dia φ) ↔ ∃ v, M.rel w v ∧ Satisfies M v φ := by
  simp only [Satisfies]

/-- **Satisfaction of a remember formula.** In a memory model $(W, R, V, S)$ over a countably
infinite type of propositional letters, $\mathsf r\varphi$ holds at a world $w$ exactly when
$\varphi$ holds at $w$ in the memory model $(W, R, V, S \cup \{w\})$.

Source: derived here. -/
@[simp] theorem satisfies_remember (M : MemoryModel World Atom) (w : World) (φ : Formula Atom) :
    Satisfies M w (.remember φ) ↔ Satisfies { M with memory := insert w M.memory } w φ := by
  simp only [Satisfies]

end MemoryModel

/-- **Satisfiability in monomodal memory logic.** A formula $\varphi$ of monomodal memory logic,
over a countably infinite type of propositional letters, is satisfiable when it holds at some
world $w$ of some memory model $(W, R, V, \emptyset)$ whose memory is empty. The worlds of the
memory models range over the types of a fixed universe.

Source: as defined on the repository page [Monomodal memory logic](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/Logic/modal-logic/epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/monomodal-memory-logic.md),
which credits [C. Areces, R. Fervari, G. Hoffmann and M. Martel, *Undecidability of
Relation-Changing Modal Logics* (§3, Definitions 4–5 and the definition of satisfiability,
pp. 4–5)][areces2018undecidability] (not read; unverified). -/
def Satisfiable {Atom : Type v} [Countable Atom] [Infinite Atom] (φ : Formula Atom) : Prop :=
  ∃ (World : Type u) (M : KripkeModel World Atom) (w : World),
    MemoryModel.Satisfies { toKripkeModel := M, memory := ∅ } w φ

/-- **Satisfiability unfolded.** A formula $\varphi$ of monomodal memory logic, over a countably
infinite type of propositional letters, is satisfiable exactly when there are a type $W$ of worlds
in the fixed universe, a Kripke model $(W, R, V)$ and a world $w \in W$ at which $\varphi$ holds in
the memory model $(W, R, V, \emptyset)$.

Source: derived here. -/
theorem satisfiable_iff {Atom : Type v} [Countable Atom] [Infinite Atom] (φ : Formula Atom) :
    Satisfiable.{u} φ ↔ ∃ (World : Type u) (M : KripkeModel World Atom) (w : World),
      MemoryModel.Satisfies { toKripkeModel := M, memory := ∅ } w φ :=
  Iff.rfl

end Cslib.Modal.MemoryLogic
