/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.AssociativeModalLogic
import Mathlib.Order.PrimeSeparator
import Mathlib.Tactic.Tauto


/-!
# Associative normal modal logic

Syntactic normality and the least associative normal logic in the binary-diamond language, and
the algebraic semantics of the language in Boolean semigroups with its completeness theorem.
Normality uses the powerset operation of an associative frame. Minimality follows by
constructing a Lindenbaum Boolean semigroup and its associative frame of prime filters,
then applying the truth lemma and prime-ideal separation.

The algebraic completeness theorem `mem_iff_varietyValid` uses the same Lindenbaum Boolean
semigroup: it lies in the variety of the logic because the logic is closed under substitution,
and under the valuation of each variable by its class a formula evaluates to its own class, which
is top exactly when the formula is in the logic. The source states the theorem without proof; this
proof is derived here.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256 (not read; unverified); Definition 2.1 (p. 3), the remark
after Definition 2.6 that `AK₂ = Log(A)` (p. 5), and the first item of Proposition 2.3 with the
paragraph before it (p. 4), numbered and paged as in https://arxiv.org/abs/2506.16366v2.
-/

@[expose] public section

namespace AssociativeModalLogic.Wanted

open Cslib.Logic.Modal (Proposition)

/-- **Propositional evaluation.** Evaluate a formula propositionally, treating atoms and whole modal
subformulas as independent atoms. -/
def propositionalEval (v : Formula ℕ → Prop) : Formula ℕ → Prop
  | .atom n => v (.atom n)
  | .false => False
  | .not φ => ¬propositionalEval v φ
  | .or φ ψ => propositionalEval v φ ∨ propositionalEval v ψ
  | .triangle op args => v (.triangle op args)

/-- **Uniform substitution.** Substitute formulas for propositional variables. -/
def substitute (σ : ℕ → Formula ℕ) : Formula ℕ → Formula ℕ
  | .atom n => σ n
  | .false => .false
  | .not φ => .not (substitute σ φ)
  | .or φ ψ => .or (substitute σ φ) (substitute σ ψ)
  | .triangle op args => .triangle op (fun i => substitute σ (args i))

/-- **Normal binary-diamond logics.** A normal binary-diamond logic contains propositional
tautologies and the finite-join and bottom laws, and is closed under modus ponens, substitution, and
monotonicity in each input. -/
def IsNormal (L : Set (Formula ℕ)) : Prop :=
  (∀ φ, (∀ v, propositionalEval v φ) → φ ∈ L) ∧
  (∀ φ ψ χ, Proposition.iff (binaryDiamond (.or φ ψ) χ)
    (.or (binaryDiamond φ χ) (binaryDiamond ψ χ)) ∈ L) ∧
  (∀ φ ψ χ, Proposition.iff (binaryDiamond φ (.or ψ χ))
    (.or (binaryDiamond φ ψ) (binaryDiamond φ χ)) ∈ L) ∧
  (∀ φ, Proposition.iff (binaryDiamond .false φ) .false ∈ L) ∧
  (∀ φ, Proposition.iff (binaryDiamond φ .false) .false ∈ L) ∧
  (∀ φ ψ, φ ∈ L → Proposition.imp φ ψ ∈ L → ψ ∈ L) ∧
  (∀ (σ : ℕ → Formula ℕ) φ, φ ∈ L → substitute σ φ ∈ L) ∧
  (∀ φ ψ χ, Proposition.imp φ ψ ∈ L →
    Proposition.imp (binaryDiamond φ χ) (binaryDiamond ψ χ) ∈ L) ∧
  (∀ φ ψ χ, Proposition.imp φ ψ ∈ L →
    Proposition.imp (binaryDiamond χ φ) (binaryDiamond χ ψ) ∈ L)

/-- **Associativity axiom.** The associativity axiom `(p ∘ q) ∘ r ↔ p ∘ (q ∘ r)` on three distinct
propositional variables. -/
def associativityAxiom : Formula ℕ :=
  Proposition.iff (binaryDiamond (binaryDiamond (.atom 0) (.atom 1)) (.atom 2))
    (binaryDiamond (.atom 0) (binaryDiamond (.atom 1) (.atom 2)))

/-- **Associative normal modal logic.** A set of formulas in the binary-diamond language is an
associative normal modal logic when it is a normal modal logic (`IsNormal`) that contains the
associativity axiom `(p ∘ q) ∘ r ↔ p ∘ (q ∘ r)`.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
def IsAssociativeNormal (L : Set (Formula ℕ)) : Prop :=
  IsNormal L ∧ associativityAxiom ∈ L

open Cslib.Logic.Modal (Model Satisfies)

private theorem propositionalEval_satisfies {X : Type} (M : Model X signature ℕ)
    (x : X) (φ : Formula ℕ) : propositionalEval (Satisfies M x) φ ↔ Satisfies M x φ := by
  induction φ with
  | atom n => rfl
  | false => rfl
  | not φ ih => exact not_congr ih
  | or φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | triangle op args => rfl

private theorem satisfies_substitute {X : Type} (M : Model X signature ℕ)
    (σ : ℕ → Formula ℕ) (φ : Formula ℕ) (x : X) :
    Satisfies M x (substitute σ φ) ↔
      Satisfies (⟨M.toFrame, fun y n => Satisfies M y (σ n)⟩ : Model X signature ℕ) x φ := by
  induction φ generalizing x with
  | atom n => rfl
  | false => rfl
  | not φ ih => exact not_congr (ih x)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ x) (ihψ x)
  | triangle op args ih =>
    simp only [substitute, Satisfies]
    exact exists_congr fun ws => and_congr_right fun _ => forall_congr' fun i => ih i (ws i)

private theorem ak2_normal : IsNormal {φ | AK2.{0, 0} φ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ h X F hF M hM x
    exact (propositionalEval_satisfies M x φ).mp (h (Satisfies M x))
  · intro φ ψ χ X F hF M hM x
    have ha : Frame.IsAssociative M.toFrame := hM ▸ hF
    apply Satisfies.iff_iff_iff.mpr
    change Satisfies M x _ ↔ Satisfies M x _
    rw [satisfies_binaryDiamond]
    change x ∈ Frame.diamond M.toFrame
      ({y | Satisfies M y φ} ∪ {y | Satisfies M y ψ}) {y | Satisfies M y χ} ↔ _
    have hs := (Frame.complexAlgebra M.toFrame ha).sup_left
      {y | Satisfies M y φ} {y | Satisfies M y ψ} {y | Satisfies M y χ}
    change Frame.diamond M.toFrame _ _ =
      Frame.diamond M.toFrame _ _ ∪ Frame.diamond M.toFrame _ _ at hs
    rw [hs]
    rw [Set.mem_union, ← satisfies_binaryDiamond, ← satisfies_binaryDiamond]
    rfl
  · intro φ ψ χ X F hF M hM x
    have ha : Frame.IsAssociative M.toFrame := hM ▸ hF
    apply Satisfies.iff_iff_iff.mpr
    change Satisfies M x _ ↔ Satisfies M x _
    rw [satisfies_binaryDiamond]
    change x ∈ Frame.diamond M.toFrame {y | Satisfies M y φ}
      ({y | Satisfies M y ψ} ∪ {y | Satisfies M y χ}) ↔ _
    have hs := (Frame.complexAlgebra M.toFrame ha).sup_right
      {y | Satisfies M y φ} {y | Satisfies M y ψ} {y | Satisfies M y χ}
    change Frame.diamond M.toFrame _ _ =
      Frame.diamond M.toFrame _ _ ∪ Frame.diamond M.toFrame _ _ at hs
    rw [hs]
    rw [Set.mem_union, ← satisfies_binaryDiamond, ← satisfies_binaryDiamond]
    rfl
  · intro φ X F hF M hM x
    have ha : Frame.IsAssociative M.toFrame := hM ▸ hF
    apply Satisfies.iff_iff_iff.mpr
    change Satisfies M x _ ↔ Satisfies M x _
    rw [satisfies_binaryDiamond]
    change x ∈ Frame.diamond M.toFrame ∅ {y | Satisfies M y φ} ↔ False
    have hs := (Frame.complexAlgebra M.toFrame ha).bot_left {y | Satisfies M y φ}
    change Frame.diamond M.toFrame ∅ _ = ∅ at hs
    rw [hs]
    rfl
  · intro φ X F hF M hM x
    have ha : Frame.IsAssociative M.toFrame := hM ▸ hF
    apply Satisfies.iff_iff_iff.mpr
    change Satisfies M x _ ↔ Satisfies M x _
    rw [satisfies_binaryDiamond]
    change x ∈ Frame.diamond M.toFrame {y | Satisfies M y φ} ∅ ↔ False
    have hs := (Frame.complexAlgebra M.toFrame ha).bot_right {y | Satisfies M y φ}
    change Frame.diamond M.toFrame _ ∅ = ∅ at hs
    rw [hs]
    rfl
  · intro φ ψ hφ himp X F hF M hM x
    exact (Satisfies.imp_iff_imp.mp (himp X F hF M hM x)) (hφ X F hF M hM x)
  · intro σ φ hφ X F hF M hM x
    change Satisfies M x (substitute σ φ)
    rw [satisfies_substitute]
    exact hφ X F hF ⟨M.toFrame, fun y n => Satisfies M y (σ n)⟩ hM x
  · intro φ ψ χ h X F hF M hM x
    apply Satisfies.imp_iff_imp.mpr
    change Satisfies M x _ → Satisfies M x _
    rw [satisfies_binaryDiamond, satisfies_binaryDiamond]
    rintro ⟨y, z, hy, hz, hr⟩
    exact ⟨y, z, (Satisfies.imp_iff_imp.mp (h X F hF M hM y)) hy, hz, hr⟩
  · intro φ ψ χ h X F hF M hM x
    apply Satisfies.imp_iff_imp.mpr
    change Satisfies M x _ → Satisfies M x _
    rw [satisfies_binaryDiamond, satisfies_binaryDiamond]
    rintro ⟨y, z, hy, hz, hr⟩
    exact ⟨y, z, hy, (Satisfies.imp_iff_imp.mp (h X F hF M hM z)) hz, hr⟩

private theorem ak2_associativity : AK2.{0, 0} associativityAxiom := by
  intro X F hF M hM x
  have ha : Frame.IsAssociative M.toFrame := hM ▸ hF
  unfold associativityAxiom
  apply Satisfies.iff_iff_iff.mpr
  change Satisfies M x _ ↔ Satisfies M x _
  rw [satisfies_binaryDiamond, satisfies_binaryDiamond]
  have hl (y : X) := satisfies_binaryDiamond M y (.atom 0) (.atom 1)
  have hr (y : X) := satisfies_binaryDiamond M y (.atom 1) (.atom 2)
  simp only [hl, hr]
  change x ∈ Frame.diamond M.toFrame
    (Frame.diamond M.toFrame {y | Satisfies M y (.atom 0)} {y | Satisfies M y (.atom 1)})
    {y | Satisfies M y (.atom 2)} ↔
    x ∈ Frame.diamond M.toFrame {y | Satisfies M y (.atom 0)}
      (Frame.diamond M.toFrame {y | Satisfies M y (.atom 1)} {y | Satisfies M y (.atom 2)})
  rw [Frame.diamond_assoc M.toFrame ha]

private theorem propositionalEval_imp (v : Formula ℕ → Prop) (φ ψ : Formula ℕ) :
    propositionalEval v (Proposition.imp φ ψ) ↔
      (propositionalEval v φ → propositionalEval v ψ) := by
  classical
  change (¬propositionalEval v φ ∨ propositionalEval v ψ) ↔ _
  tauto

private theorem prop_mp {L : Set (Formula ℕ)} (hN : IsNormal L)
    {φ ψ : Formula ℕ} (hφ : φ ∈ L) (himp : Proposition.imp φ ψ ∈ L) : ψ ∈ L :=
  hN.2.2.2.2.2.1 φ ψ hφ himp

private theorem prop_consequence {L : Set (Formula ℕ)} (hN : IsNormal L)
    {φ ψ : Formula ℕ} (hφ : φ ∈ L)
    (h : ∀ v, propositionalEval v φ → propositionalEval v ψ) : ψ ∈ L := by
  apply prop_mp hN hφ
  apply hN.1
  intro v
  classical
  simp only [propositionalEval_imp]
  exact h v

private theorem prop_consequence₂ {L : Set (Formula ℕ)} (hN : IsNormal L)
    {φ ψ χ : Formula ℕ} (hφ : φ ∈ L) (hψ : ψ ∈ L)
    (h : ∀ v, propositionalEval v φ → propositionalEval v ψ → propositionalEval v χ) :
    χ ∈ L := by
  apply prop_mp hN hψ
  apply prop_consequence hN hφ
  intro v
  classical
  simp only [propositionalEval_imp]
  exact h v

private def syntacticLe (L : Set (Formula ℕ)) (φ ψ : Formula ℕ) : Prop :=
  Proposition.imp φ ψ ∈ L

private theorem syntacticLe_refl {L : Set (Formula ℕ)} (hN : IsNormal L)
    (φ : Formula ℕ) : syntacticLe L φ φ := by
  apply hN.1
  intro v
  classical
  simp [propositionalEval_imp]

private theorem syntacticLe_trans {L : Set (Formula ℕ)} (hN : IsNormal L)
    {φ ψ χ : Formula ℕ} (hφψ : syntacticLe L φ ψ) (hψχ : syntacticLe L ψ χ) :
    syntacticLe L φ χ := by
  apply prop_consequence₂ hN hφψ hψχ
  intro v
  classical
  simp only [propositionalEval_imp]
  tauto

private def syntacticSetoid (L : Set (Formula ℕ)) (hN : IsNormal L) : Setoid (Formula ℕ) where
  r φ ψ := syntacticLe L φ ψ ∧ syntacticLe L ψ φ
  iseqv := ⟨fun φ => ⟨syntacticLe_refl hN φ, syntacticLe_refl hN φ⟩,
    fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨syntacticLe_trans hN h.1 h'.1, syntacticLe_trans hN h'.2 h.2⟩⟩

private def Lindenbaum (L : Set (Formula ℕ)) (hN : IsNormal L) :=
  Quotient (syntacticSetoid L hN)

private def quotientLe {L : Set (Formula ℕ)} {hN : IsNormal L}
    (a b : Lindenbaum L hN) : Prop :=
  Quotient.liftOn₂ a b (syntacticLe L) fun _ _ _ _ ha hb => propext
    ⟨fun h => syntacticLe_trans hN ha.2 (syntacticLe_trans hN h hb.1),
      fun h => syntacticLe_trans hN ha.1 (syntacticLe_trans hN h hb.2)⟩

private def quotientNot {L : Set (Formula ℕ)} {hN : IsNormal L}
    (a : Lindenbaum L hN) : Lindenbaum L hN :=
  Quotient.map Proposition.not (by
    intro a b hab
    constructor
    · apply prop_consequence hN hab.2
      intro v
      classical
      simp only [propositionalEval_imp, propositionalEval]
      tauto
    · apply prop_consequence hN hab.1
      intro v
      classical
      simp only [propositionalEval_imp, propositionalEval]
      tauto) a

private def quotientOr {L : Set (Formula ℕ)} {hN : IsNormal L}
    (a b : Lindenbaum L hN) : Lindenbaum L hN :=
  Quotient.map₂ Proposition.or (by
    intro a a' ha b b' hb
    constructor
    · apply prop_consequence₂ hN ha.1 hb.1
      intro v
      classical
      simp only [propositionalEval_imp, propositionalEval]
      tauto
    · apply prop_consequence₂ hN ha.2 hb.2
      intro v
      classical
      simp only [propositionalEval_imp, propositionalEval]
      tauto) a b

private def quotientAnd {L : Set (Formula ℕ)} {hN : IsNormal L}
    (a b : Lindenbaum L hN) : Lindenbaum L hN :=
  quotientNot (quotientOr (quotientNot a) (quotientNot b))

private instance lindenbaumBooleanAlgebra (L : Set (Formula ℕ)) (hN : IsNormal L) :
    BooleanAlgebra (Lindenbaum L hN) where
  le := quotientLe
  sup := quotientOr
  inf := quotientAnd
  compl := quotientNot
  top := Quotient.mk _ (.not .false)
  bot := Quotient.mk _ .false
  le_refl a := Quotient.inductionOn a (syntacticLe_refl hN)
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ => syntacticLe_trans hN
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h h' => Quotient.sound ⟨h, h'⟩
  le_sup_left a b := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    apply hN.1
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto
  le_sup_right a b := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    apply hN.1
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto
  sup_le a b c := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    induction c using Quotient.inductionOn with | h c =>
    intro h h'
    apply prop_consequence₂ hN h h'
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto
  inf_le_left a b := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    apply hN.1
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto
  inf_le_right a b := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    apply hN.1
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto
  le_inf a b c := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    induction c using Quotient.inductionOn with | h c =>
    intro h h'
    apply prop_consequence₂ hN h h'
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto
  le_sup_inf a b c := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    induction c using Quotient.inductionOn with | h c =>
    apply hN.1
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto
  inf_compl_le_bot a := by
    induction a using Quotient.inductionOn with | h a =>
    apply hN.1
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto
  top_le_sup_compl a := by
    induction a using Quotient.inductionOn with | h a =>
    apply hN.1
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto
  le_top a := by
    induction a using Quotient.inductionOn with | h a =>
    apply hN.1
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto
  bot_le a := by
    induction a using Quotient.inductionOn with | h a =>
    apply hN.1
    intro v
    classical
    simp only [propositionalEval_imp, propositionalEval]
    tauto

private theorem propositionalEval_iff (v : Formula ℕ → Prop) (φ ψ : Formula ℕ) :
    propositionalEval v (Proposition.iff φ ψ) ↔
      (propositionalEval v φ ↔ propositionalEval v ψ) := by
  classical
  change ¬(¬(¬propositionalEval v φ ∨ propositionalEval v ψ) ∨
    ¬(¬propositionalEval v ψ ∨ propositionalEval v φ)) ↔ _
  tauto

private theorem substitute_iff (σ : ℕ → Formula ℕ) (φ ψ : Formula ℕ) :
    substitute σ (Proposition.iff φ ψ) =
      Proposition.iff (substitute σ φ) (substitute σ ψ) := rfl

private theorem substitute_diamond (σ : ℕ → Formula ℕ) (φ ψ : Formula ℕ) :
    substitute σ (binaryDiamond φ ψ) = binaryDiamond (substitute σ φ) (substitute σ ψ) := by
  change Proposition.triangle () (fun i => substitute σ (inputs φ ψ i)) =
    Proposition.triangle () (inputs (substitute σ φ) (substitute σ ψ))
  congr 1
  funext i
  cases i <;> simp [inputs]

private theorem associativity_schema {L : Set (Formula ℕ)} (hA : IsAssociativeNormal L)
    (φ ψ χ : Formula ℕ) :
    Proposition.iff (binaryDiamond (binaryDiamond φ ψ) χ)
      (binaryDiamond φ (binaryDiamond ψ χ)) ∈ L := by
  let σ : ℕ → Formula ℕ := fun n => if n = 0 then φ else if n = 1 then ψ else χ
  have h := hA.1.2.2.2.2.2.2.1 σ associativityAxiom hA.2
  simpa [associativityAxiom, substitute_iff, substitute_diamond, substitute, σ] using h

private theorem quotient_eq_of_iff {L : Set (Formula ℕ)} (hN : IsNormal L)
    {φ ψ : Formula ℕ} (h : Proposition.iff φ ψ ∈ L) :
    (Quotient.mk (syntacticSetoid L hN) φ : Lindenbaum L hN) = Quotient.mk _ ψ := by
  apply Quotient.sound
  constructor
  · apply prop_consequence hN h
    intro v
    simp only [propositionalEval_imp, propositionalEval_iff]
    exact Iff.mp
  · apply prop_consequence hN h
    intro v
    simp only [propositionalEval_imp, propositionalEval_iff]
    exact Iff.mpr

private theorem syntactic_product_mono {L : Set (Formula ℕ)} (hN : IsNormal L)
    {a a' b b' : Formula ℕ} (ha : syntacticLe L a a') (hb : syntacticLe L b b') :
    syntacticLe L (binaryDiamond a b) (binaryDiamond a' b') :=
  syntacticLe_trans hN (hN.2.2.2.2.2.2.2.1 a a' b ha)
    (hN.2.2.2.2.2.2.2.2 b b' a' hb)

private def quotientProduct {L : Set (Formula ℕ)} {hN : IsNormal L}
    (a b : Lindenbaum L hN) : Lindenbaum L hN :=
  Quotient.map₂ binaryDiamond (by
    intro a a' ha b b' hb
    exact ⟨syntactic_product_mono hN ha.1 hb.1, syntactic_product_mono hN ha.2 hb.2⟩) a b

private def lindenbaumSemigroup {L : Set (Formula ℕ)} (hA : IsAssociativeNormal L) :
    BooleanSemigroup (Lindenbaum L hA.1) where
  product := quotientProduct
  sup_left a b c := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    induction c using Quotient.inductionOn with | h c =>
    exact quotient_eq_of_iff hA.1 (hA.1.2.1 a b c)
  sup_right a b c := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    induction c using Quotient.inductionOn with | h c =>
    exact quotient_eq_of_iff hA.1 (hA.1.2.2.1 a b c)
  bot_left a := by
    induction a using Quotient.inductionOn with | h a =>
    exact quotient_eq_of_iff hA.1 (hA.1.2.2.2.1 a)
  bot_right a := by
    induction a using Quotient.inductionOn with | h a =>
    exact quotient_eq_of_iff hA.1 (hA.1.2.2.2.2.1 a)
  assoc a b c := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    induction c using Quotient.inductionOn with | h c =>
    exact quotient_eq_of_iff hA.1 (associativity_schema hA a b c)

private abbrev StoneWorld (A : Type) [BooleanAlgebra A] := Order.Ideal.PrimePair A

private theorem stone_mem {A : Type} [BooleanAlgebra A] (w : StoneWorld A) (a : A) :
    a ∈ w.F ↔ a ∉ w.I := by
  change a ∈ (w.F : Set A) ↔ _
  rw [← w.compl_I_eq_F]
  rfl

private theorem stone_bot {A : Type} [BooleanAlgebra A] (w : StoneWorld A) :
    (⊥ : A) ∉ w.F := fun h => (stone_mem w ⊥).mp h w.I.bot_mem

private theorem stone_sup {A : Type} [BooleanAlgebra A] (w : StoneWorld A) (a b : A) :
    a ⊔ b ∈ w.F ↔ a ∈ w.F ∨ b ∈ w.F := by
  classical
  constructor
  · intro h
    by_contra hn
    have ha : a ∈ w.I := not_not.mp (fun ha => hn (Or.inl ((stone_mem w a).mpr ha)))
    have hb : b ∈ w.I := not_not.mp (fun hb => hn (Or.inr ((stone_mem w b).mpr hb)))
    exact (stone_mem w (a ⊔ b)).mp h (Order.Ideal.sup_mem ha hb)
  · rintro (ha | hb)
    · exact w.F.mem_of_le le_sup_left ha
    · exact w.F.mem_of_le le_sup_right hb

private theorem stone_compl {A : Type} [BooleanAlgebra A] (w : StoneWorld A) (a : A) :
    aᶜ ∈ w.F ↔ a ∉ w.F := by
  classical
  constructor
  · intro hc ha
    have h := w.F.inf_mem ha hc
    rw [inf_compl_eq_bot] at h
    exact stone_bot w h
  · intro ha
    apply (stone_sup w a aᶜ).mp
      (by simpa only [sup_compl_eq_top] using w.F.top_mem) |>.resolve_left ha

private theorem product_mono {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    {a a' b b' : A} (ha : a ≤ a') (hb : b ≤ b') : B.product a b ≤ B.product a' b' := by
  have hl : Monotone (fun x => B.product x b) :=
    Monotone.of_map_sup (fun x y => B.sup_left x y b)
  have hr : Monotone (B.product a') := Monotone.of_map_sup (B.sup_right a')
  exact (hl ha).trans (hr hb)

private def badIdeal {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (w : StoneWorld A) (F : Order.PFilter A) : Order.Ideal A where
  carrier := {b | ∃ a ∈ F, B.product a b ∉ w.F}
  lower' := by
    intro b c hbc hc
    obtain ⟨a, ha, hac⟩ := hc
    exact ⟨a, ha, fun hab => hac (w.F.mem_of_le (product_mono B le_rfl hbc) hab)⟩
  nonempty' := by
    refine ⟨⊥, ⊤, F.top_mem, ?_⟩
    rw [B.bot_right]
    exact stone_bot w
  directed' := by
    intro b hb c hc
    obtain ⟨a, ha, hab⟩ := hb
    obtain ⟨d, hd, hdc⟩ := hc
    refine ⟨b ⊔ c, ⟨a ⊓ d, F.inf_mem ha hd, ?_⟩, le_sup_left, le_sup_right⟩
    rw [B.sup_right, stone_sup]
    rintro (h | h)
    · exact hab (w.F.mem_of_le (product_mono B inf_le_left le_rfl) h)
    · exact hdc (w.F.mem_of_le (product_mono B inf_le_right le_rfl) h)

private theorem extend_right {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (w : StoneWorld A) (F G : Order.PFilter A)
    (h : ∀ a ∈ F, ∀ b ∈ G, B.product a b ∈ w.F) :
    ∃ v : StoneWorld A, G ≤ v.F ∧ ∀ a ∈ F, ∀ b ∈ v.F, B.product a b ∈ w.F := by
  classical
  have hd : Disjoint (G : Set A) (badIdeal B w F : Set A) := by
    refine Set.disjoint_left.mpr ?_
    rintro b hb ⟨a, ha, hab⟩
    exact hab (h a ha b hb)
  obtain ⟨J, hJ, _, hG⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  let v := hJ.toPrimePair
  refine ⟨v, ?_, ?_⟩
  · intro b hb
    apply (stone_mem v b).mpr
    exact fun hbJ => Set.disjoint_left.mp hG hb hbJ
  · intro a ha b hb
    by_contra hab
    have hbJ : b ∈ J := ‹badIdeal B w F ≤ J› ⟨a, ha, hab⟩
    exact (stone_mem v b).mp hb hbJ

private def opposite {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A) :
    BooleanSemigroup A where
  product a b := B.product b a
  sup_left a b c := B.sup_right c a b
  sup_right a b c := B.sup_left b c a
  bot_left a := B.bot_right a
  bot_right a := B.bot_left a
  assoc a b c := (B.assoc c b a).symm

private def stoneRelation {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (w u v : StoneWorld A) : Prop := ∀ a ∈ u.F, ∀ b ∈ v.F, B.product a b ∈ w.F

private theorem stone_product {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (w : StoneWorld A) (a b : A) :
    B.product a b ∈ w.F ↔
      ∃ u v : StoneWorld A, a ∈ u.F ∧ b ∈ v.F ∧ stoneRelation B w u v := by
  constructor
  · intro hab
    have h : ∀ a' ∈ Order.PFilter.principal a, ∀ b' ∈ Order.PFilter.principal b,
        B.product a' b' ∈ w.F := by
      intro a' ha' b' hb'
      exact w.F.mem_of_le (product_mono B ha' hb') hab
    obtain ⟨v, hbv, hv⟩ := extend_right B w _ _ h
    obtain ⟨u, hau, hu⟩ := extend_right (opposite B) w v.F (Order.PFilter.principal a)
      (fun b' hb' a' ha' => hv a' ha' b' hb')
    exact ⟨u, v, hau le_rfl, hbv le_rfl, fun a' ha' b' hb' => hu b' hb' a' ha'⟩
  · rintro ⟨u, v, hau, hbv, h⟩
    exact h a hau b hbv

private def productFilter {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (F G : Order.PFilter A) : Order.PFilter A where
  dual := {
    carrier := {d | ∃ b ∈ F, ∃ c ∈ G, B.product b c ≤ d}
    lower' := by
      intro a b hab hb
      obtain ⟨x, hx, y, hy, hxy⟩ := hb
      exact ⟨x, hx, y, hy, hxy.trans hab⟩
    nonempty' := ⟨(⊤ : A), ⊤, F.top_mem, ⊤, G.top_mem, le_top⟩
    directed' := by
      intro a ha b hb
      obtain ⟨x, hx, y, hy, hxy⟩ := ha
      obtain ⟨z, hz, t, ht, hzt⟩ := hb
      refine ⟨(a ⊓ b : A), ⟨x ⊓ z, F.inf_mem hx hz, y ⊓ t, G.inf_mem hy ht, ?_⟩,
        inf_le_left, inf_le_right⟩
      exact le_inf ((product_mono B inf_le_left inf_le_left).trans hxy)
        ((product_mono B inf_le_right inf_le_right).trans hzt) }

private theorem stone_assoc_forward {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (w a b c : StoneWorld A)
    (h : ∃ y, stoneRelation B w y c ∧ stoneRelation B y a b) :
    ∃ z, stoneRelation B w a z ∧ stoneRelation B z b c := by
  obtain ⟨y, hwyc, hyab⟩ := h
  have hc : ∀ x ∈ a.F, ∀ d ∈ productFilter B b.F c.F, B.product x d ∈ w.F := by
    intro x hx d hd
    change ∃ s ∈ b.F, ∃ t ∈ c.F, B.product s t ≤ d at hd
    obtain ⟨s, hs, t, ht, hst⟩ := hd
    have h := hwyc (B.product x s) (hyab x hx s hs) t ht
    rw [B.assoc] at h
    exact w.F.mem_of_le (product_mono B le_rfl hst) h
  obtain ⟨z, hFz, haz⟩ := extend_right B w a.F (productFilter B b.F c.F) hc
  refine ⟨z, haz, ?_⟩
  intro s hs t ht
  apply hFz
  change ∃ x ∈ b.F, ∃ y ∈ c.F, B.product x y ≤ B.product s t
  exact ⟨s, hs, t, ht, le_rfl⟩

private theorem stone_assoc {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A) :
    Frame.IsAssociative (Frame.ofRelation (stoneRelation B)) := by
  intro w a b c
  change (∃ y, stoneRelation B w y c ∧ stoneRelation B y a b) ↔
    ∃ z, stoneRelation B w a z ∧ stoneRelation B z b c
  constructor
  · exact stone_assoc_forward B w a b c
  · rintro ⟨z, hwaz, hzbc⟩
    obtain ⟨y, h1, h2⟩ := stone_assoc_forward (opposite B) w c b a
      ⟨z, fun x hx t ht => hwaz t ht x hx, fun x hx t ht => hzbc t ht x hx⟩
    exact ⟨y, fun x hx t ht => h1 t ht x hx, fun x hx t ht => h2 t ht x hx⟩

private def formulaClass {L : Set (Formula ℕ)} {hN : IsNormal L} (φ : Formula ℕ) :
    Lindenbaum L hN := Quotient.mk _ φ

private def canonicalModel {L : Set (Formula ℕ)} (hA : IsAssociativeNormal L) :
    Model (StoneWorld (Lindenbaum L hA.1)) signature ℕ where
  toFrame := Frame.ofRelation (stoneRelation (lindenbaumSemigroup hA))
  v w n := formulaClass (.atom n) ∈ w.F

private theorem canonical_truth {L : Set (Formula ℕ)} (hA : IsAssociativeNormal L)
    (φ : Formula ℕ) (w : StoneWorld (Lindenbaum L hA.1)) :
    Satisfies (canonicalModel hA) w φ ↔ formulaClass φ ∈ w.F := by
  induction φ generalizing w with
  | atom n => rfl
  | false =>
    change False ↔ (⊥ : Lindenbaum L hA.1) ∈ w.F
    exact (iff_false_intro (stone_bot w)).symm
  | not φ ih =>
    change (¬Satisfies (canonicalModel hA) w φ) ↔ (formulaClass φ)ᶜ ∈ w.F
    rw [ih, stone_compl]
  | or φ ψ ihφ ihψ =>
    change (Satisfies (canonicalModel hA) w φ ∨ Satisfies (canonicalModel hA) w ψ) ↔
      formulaClass φ ⊔ formulaClass ψ ∈ w.F
    rw [ihφ, ihψ, stone_sup]
  | triangle op args ih =>
    cases op
    have he : (Proposition.triangle () args : Formula ℕ) =
        binaryDiamond (args false) (args true) := by
      unfold binaryDiamond
      congr 1
      funext i
      cases i <;> simp [inputs]
    rw [he, satisfies_binaryDiamond]
    change (∃ u v, Satisfies (canonicalModel hA) u (args false) ∧
      Satisfies (canonicalModel hA) v (args true) ∧
      stoneRelation (lindenbaumSemigroup hA) w u v) ↔
      (lindenbaumSemigroup hA).product (formulaClass (args false))
        (formulaClass (args true)) ∈ w.F
    have hp := stone_product (lindenbaumSemigroup hA) w
      (formulaClass (args false)) (formulaClass (args true))
    constructor
    · rintro ⟨u, v, hu, hv, hr⟩
      exact hp.mpr ⟨u, v, (ih false u).mp hu, (ih true v).mp hv, hr⟩
    · intro h
      obtain ⟨u, v, hu, hv, hr⟩ := hp.mp h
      exact ⟨u, v, (ih false u).mpr hu, (ih true v).mpr hv, hr⟩

private theorem ak2_subset {L : Set (Formula ℕ)} (hA : IsAssociativeNormal L)
    {φ : Formula ℕ} (hφ : AK2.{0, 0} φ) : φ ∈ L := by
  classical
  by_contra hn
  have ht : ¬(⊤ : Lindenbaum L hA.1) ≤ formulaClass φ := by
    intro h
    change Proposition.imp (.not .false) φ ∈ L at h
    apply hn
    apply prop_consequence hA.1 h
    intro v
    simp only [propositionalEval_imp, propositionalEval]
    exact fun hh => hh id
  have hd : Disjoint
      (Order.PFilter.principal (⊤ : Lindenbaum L hA.1) : Set (Lindenbaum L hA.1))
      (Order.Ideal.principal (formulaClass φ : Lindenbaum L hA.1) : Set (Lindenbaum L hA.1)) := by
    refine Set.disjoint_left.mpr ?_
    intro a ha hb
    exact ht (ha.trans hb)
  obtain ⟨J, hJ, hIJ, _⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  let w := hJ.toPrimePair
  have hJφ : formulaClass φ ∈ J := hIJ (by
    change (formulaClass φ : Lindenbaum L hA.1) ≤ formulaClass φ
    exact le_rfl)
  have hs := hφ (StoneWorld (Lindenbaum L hA.1))
    (Frame.ofRelation (stoneRelation (lindenbaumSemigroup hA)))
    (stone_assoc (lindenbaumSemigroup hA)) (canonicalModel hA) rfl w
  exact (stone_mem w (formulaClass φ)).mp ((canonical_truth hA φ w).mp hs) hJφ

/-- **`AK₂` is the least associative normal modal logic.** The formulas valid on every
associative frame (`AK2`, with carriers in universe zero) form an associative normal modal logic,
and every associative normal modal logic contains them; that is,
`AK₂ = K₂ ⊕ (p ∘ q) ∘ r ↔ p ∘ (q ∘ r)` is sound and complete for the class of associative
frames, by canonicity of the Sahlqvist associativity axiom.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1 and the remark after Definition 2.6 that
`AK₂ = Log(A)`, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
public theorem ak2_isLeast :
    IsLeast {L : Set (Formula ℕ) | IsAssociativeNormal L} {φ | AK2.{0, 0} φ} := by
  refine ⟨⟨ak2_normal, ak2_associativity⟩, ?_⟩
  intro L hL φ hφ
  exact ak2_subset hL hφ


/-! ### Algebraic semantics and algebraic completeness -/

/-- **Term evaluation in a Boolean semigroup.** Interpret a formula as a term in an associative
Boolean algebra with a normal operator. -/
def algebraEval {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A) (v : ℕ → A) :
    Formula ℕ → A
  | .atom n => v n
  | .false => ⊥
  | .not φ => (algebraEval B v φ)ᶜ
  | .or φ ψ => algebraEval B v φ ⊔ algebraEval B v ψ
  | .triangle _ args => B.product (algebraEval B v (args false))
      (algebraEval B v (args true))

/-- **Validity in a Boolean semigroup.** An algebra validates a formula when its term interpretation
is top under every valuation. -/
def AlgebraValid {A : Type} [BooleanAlgebra A] (B : BooleanSemigroup A)
    (φ : Formula ℕ) : Prop :=
  ∀ v : ℕ → A, algebraEval B v φ = ⊤

/-- **The variety of a logic.** The variety `V_L`: associative Boolean algebras with operators
validating every formula of `L`. Its carriers, like the carriers in `K2` and `AK2`, range over
universe zero. -/
def InVariety (L : Set (Formula ℕ)) {A : Type} [BooleanAlgebra A]
    (B : BooleanSemigroup A) : Prop :=
  ∀ φ ∈ L, AlgebraValid B φ

/-- **Validity in the variety of a logic.** Validity of a formula throughout the variety of
associative BAOs validating `L`. -/
def VarietyValid (L : Set (Formula ℕ)) (φ : Formula ℕ) : Prop :=
  ∀ (A : Type) [BooleanAlgebra A] (B : BooleanSemigroup A),
    InVariety L B → AlgebraValid B φ

-- In the Lindenbaum semigroup, evaluating a formula under the classes of the formulas `σ n`
-- gives the class of the formula with `σ` substituted.
private theorem algebraEval_lindenbaum {L : Set (Formula ℕ)} (hA : IsAssociativeNormal L)
    (σ : ℕ → Formula ℕ) (φ : Formula ℕ) :
    algebraEval (lindenbaumSemigroup hA) (fun n => formulaClass (σ n)) φ =
      formulaClass (substitute σ φ) := by
  induction φ with
  | atom n => rfl
  | false => rfl
  | not φ ih =>
    change (algebraEval (lindenbaumSemigroup hA) (fun n => formulaClass (σ n)) φ)ᶜ = _
    rw [ih]
    rfl
  | or φ ψ ihφ ihψ =>
    change algebraEval (lindenbaumSemigroup hA) (fun n => formulaClass (σ n)) φ ⊔
      algebraEval (lindenbaumSemigroup hA) (fun n => formulaClass (σ n)) ψ = _
    rw [ihφ, ihψ]
    rfl
  | triangle op args ih =>
    cases op
    change (lindenbaumSemigroup hA).product
      (algebraEval (lindenbaumSemigroup hA) (fun n => formulaClass (σ n)) (args false))
      (algebraEval (lindenbaumSemigroup hA) (fun n => formulaClass (σ n)) (args true)) = _
    rw [ih false, ih true]
    have he : (substitute σ (Proposition.triangle () args) : Formula ℕ) =
        binaryDiamond (substitute σ (args false)) (substitute σ (args true)) := by
      unfold binaryDiamond
      change Proposition.triangle () (fun i => substitute σ (args i)) = _
      congr 1
      funext i
      cases i <;> simp [inputs]
    rw [he]
    rfl

-- Substituting each variable for itself changes nothing.
private theorem substitute_atom (φ : Formula ℕ) : substitute Proposition.atom φ = φ := by
  induction φ with
  | atom n => rfl
  | false => rfl
  | not φ ih => exact congrArg Proposition.not ih
  | or φ ψ ihφ ihψ => exact congrArg₂ Proposition.or ihφ ihψ
  | triangle op args ih => exact congrArg (Proposition.triangle op) (funext ih)

-- A class is the top of the Lindenbaum algebra exactly when its formulas lie in the logic.
private theorem formulaClass_eq_top_iff {L : Set (Formula ℕ)} (hN : IsNormal L)
    (φ : Formula ℕ) : (formulaClass φ : Lindenbaum L hN) = ⊤ ↔ φ ∈ L := by
  rw [eq_top_iff]
  change Proposition.imp (.not .false) φ ∈ L ↔ φ ∈ L
  constructor
  · intro h
    apply prop_consequence hN h
    intro v
    simp only [propositionalEval_imp, propositionalEval]
    exact fun hh => hh id
  · intro h
    apply prop_consequence hN h
    intro v
    simp only [propositionalEval_imp, propositionalEval]
    exact fun hφ _ => hφ

/-- **Algebraic completeness of associative normal modal logics.** Every associative normal
modal logic `L` is sound and complete for the variety `V_L` of associative Boolean algebras with
operators validating it: `φ ∈ L` exactly when every such algebra (with carrier in universe zero)
interprets `φ` as top under every valuation. No nontriviality condition is imposed on the
algebras, so inconsistent logics are included.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; the paragraph before Proposition 2.3 and the first item of
Proposition 2.3, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
public theorem mem_iff_varietyValid (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L)
    (φ : Formula ℕ) : φ ∈ L ↔ VarietyValid L φ := by
  refine ⟨fun hφ _ _ _ hB => hB φ hφ, fun h => ?_⟩
  -- The Lindenbaum semigroup lies in the variety: the logic is closed under substitution.
  have hV : InVariety L (lindenbaumSemigroup hL) := by
    intro ψ hψ v
    have hv : v = fun n => formulaClass (Quotient.out (v n)) :=
      funext fun n => (Quotient.out_eq (v n)).symm
    rw [hv, algebraEval_lindenbaum, formulaClass_eq_top_iff]
    exact hL.1.2.2.2.2.2.2.1 _ ψ hψ
  -- Under the valuation of each variable by its class, `φ` evaluates to its own class.
  have hφ := h _ (lindenbaumSemigroup hL) hV fun n => formulaClass (Proposition.atom n)
  rwa [algebraEval_lindenbaum, substitute_atom, formulaClass_eq_top_iff] at hφ

end AssociativeModalLogic.Wanted
