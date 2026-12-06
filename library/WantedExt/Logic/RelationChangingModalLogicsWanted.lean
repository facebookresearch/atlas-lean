/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Operations
public import CSLibExt.Logics.Modal.Kripke

@[expose] public section

namespace Cslib.Modal.RelationChangingModalLogicsWanted

universe u

/-- The local and global sabotage, bridge and swap diamonds. -/
inductive Operator where
  | sb
  | br
  | sw
  | gsb
  | gbr
  | gsw
  deriving DecidableEq, Repr

/-- The relation-changing language, with the countably infinite atom set `ℕ`. -/
inductive Formula where
  | bot
  | atom (p : ℕ)
  | neg (φ : Formula)
  | and (φ ψ : Formula)
  | dia (φ : Formula)
  | dynamic (op : Operator) (φ : Formula)
  deriving DecidableEq, Repr

/-- A formula uses only dynamic operators from `allowed`. -/
def Formula.UsesOnly (allowed : Set Operator) : Formula → Prop
  | .bot | .atom _ => True
  | .neg φ | .dia φ => φ.UsesOnly allowed
  | .and φ ψ => φ.UsesOnly allowed ∧ ψ.UsesOnly allowed
  | .dynamic op φ => op ∈ allowed ∧ φ.UsesOnly allowed

/-- Basic modal logic extended with the specified dynamic diamonds. -/
def Fragment (allowed : Set Operator) := {φ : Formula // φ.UsesOnly allowed}

/-- Basic modal logic extended with one dynamic diamond. -/
def ModalLogic (op : Operator) := Fragment {op}

/-- Sabotage logic allows local and global edge deletion. -/
def SabotageLogic := Fragment {Operator.sb, Operator.gsb}

/-- Bridge logic allows local and global edge insertion. -/
def BridgeLogic := Fragment {Operator.br, Operator.gbr}

/-- Swap logic allows local and global edge reversal. -/
def SwapLogic := Fragment {Operator.sw, Operator.gsw}

/-- The accessibility relation as a set of ordered pairs. -/
def edges {World : Type u} (M : KripkeModel World ℕ) : Set (World × World) :=
  {pair | M.rel pair.1 pair.2}

/-- Replace `R` by `R ∖ S`, retaining worlds and valuation.
The source uses this update for `S ⊆ R`. -/
def deleteEdges {World : Type u} (M : KripkeModel World ℕ) (S : Set (World × World)) :
    KripkeModel World ℕ :=
  { M with rel := fun x y => (x, y) ∈ edges M \ S }

/-- Replace `R` by `R ∪ S`, retaining worlds and valuation.
The source uses this update for `S ⊆ (W × W) ∖ R`. -/
def addEdges {World : Type u} (M : KripkeModel World ℕ) (S : Set (World × World)) :
    KripkeModel World ℕ :=
  { M with rel := fun x y => (x, y) ∈ edges M ∪ S }

/-- Replace `R` by `(R ∖ S⁻¹) ∪ S`, retaining worlds and valuation.
The source uses this update for `S ⊆ R⁻¹`; `S` contains the new orientations. -/
def swapEdges {World : Type u} (M : KripkeModel World ℕ) (S : Set (World × World)) :
    KripkeModel World ℕ :=
  { M with rel := fun x y => (x, y) ∈ (edges M \ (Prod.swap ⁻¹' S)) ∪ S }

/-- Embed the prerequisite basic language by Boolean and modal duality. -/
def Formula.ofBasic : Cslib.Modal.Formula ℕ → Formula
  | .bot => .bot
  | .atom p => .atom p
  | .imp φ ψ => .neg (.and (ofBasic φ) (.neg (ofBasic ψ)))
  | .box φ => .neg (.dia (.neg (ofBasic φ)))

/-- Satisfaction obeying every basic and dynamic clause on nonempty Kripke models. -/
structure Semantics where
  satisfies : {World : Type u} → KripkeModel World ℕ → World → Formula → Prop
  satisfies_bot : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World),
    satisfies M w .bot ↔ False
  satisfies_atom : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World) (p : ℕ),
    satisfies M w (.atom p) ↔ M.valuation w p
  satisfies_neg : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World) (φ : Formula),
    satisfies M w (.neg φ) ↔ ¬ satisfies M w φ
  satisfies_and : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World) (φ ψ : Formula),
    satisfies M w (.and φ ψ) ↔ satisfies M w φ ∧ satisfies M w ψ
  satisfies_dia : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World) (φ : Formula),
    satisfies M w (.dia φ) ↔ ∃ v, M.rel w v ∧ satisfies M v φ
  satisfies_sb : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World) (φ : Formula),
    satisfies M w (.dynamic .sb φ) ↔
      ∃ v, M.rel w v ∧ satisfies (deleteEdges M {(w, v)}) v φ
  satisfies_br : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World) (φ : Formula),
    satisfies M w (.dynamic .br φ) ↔
      ∃ v, ¬ M.rel w v ∧ satisfies (addEdges M {(w, v)}) v φ
  satisfies_sw : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World) (φ : Formula),
    satisfies M w (.dynamic .sw φ) ↔
      ∃ v, M.rel w v ∧ satisfies (swapEdges M {(v, w)}) v φ
  satisfies_gsb : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World) (φ : Formula),
    satisfies M w (.dynamic .gsb φ) ↔
      ∃ v t, M.rel v t ∧ satisfies (deleteEdges M {(v, t)}) w φ
  satisfies_gbr : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World) (φ : Formula),
    satisfies M w (.dynamic .gbr φ) ↔
      ∃ v t, ¬ M.rel v t ∧ satisfies (addEdges M {(v, t)}) w φ
  satisfies_gsw : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World) (φ : Formula),
    satisfies M w (.dynamic .gsw φ) ↔
      ∃ v t, M.rel v t ∧ satisfies (swapEdges M {(t, v)}) w φ
  satisfies_ofBasic : ∀ {World : Type u} (M : KripkeModel World ℕ) (w : World)
    (φ : Cslib.Modal.Formula ℕ), satisfies M w (Formula.ofBasic φ) ↔ M.Satisfies w φ

/-- Truth at some point of some nonempty model, in the specified world universe. -/
def Semantics.Satisfiable (semantics : Semantics.{u}) (φ : Formula) : Prop :=
  ∃ (World : Type u) (M : KripkeModel World ℕ) (w : World), semantics.satisfies M w φ

/-- Relation-changing modal logics: satisfaction for the language over `ℕ`, with the
ordinary modal clauses and all six local/global sabotage, bridge and swap clauses.
`Formula.UsesOnly` defines the operator fragments, including sabotage, bridge and swap
logic; `Semantics.Satisfiable` is truth at some point of some model. The edge conditions
in the dynamic clauses enforce the source's eligibility conditions for singleton updates.

Source: C. Areces, R. Fervari, G. Hoffmann and M. Martel,
*Relation-changing logics as fragments of hybrid logics*, GandALF 2016,
EPTCS 226, pp. 16–29, §§1–2, Definitions 1–3,
https://doi.org/10.4204/EPTCS.226.2, https://arxiv.org/abs/1609.04086v1. -/
public def_wanted relationChangingSemantics : Semantics.{u}

end Cslib.Modal.RelationChangingModalLogicsWanted
