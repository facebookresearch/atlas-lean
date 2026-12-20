/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.EnergyTest.PolyTimeKit
public import CSLibExt.Computability.Complexity.QMA.EnergyTest.PatternNot
public import CSLibExt.Computability.Complexity.QMA.KFoldPolyTime

/-!
# Polynomial-time generation of pattern-controlled NOT gates

The gate lists of the exact gate set are produced by raw polynomial-time maps from their qubit
indices: the embedded and controlled single-qubit gates, the five-gate Toffoli list, the
multiply-controlled NOT ladder with clean ancillas and the pattern-controlled NOT. The ladder is
defined by recursion on the controls; it is rewritten here as a fixed expression in zips,
prefixes, suffixes and a reversal of the control and ancilla lists, which is equal to it on every
input and is built from list operations that are raw polynomial-time.

## Main declarations

* `polyRaw_toffoliGates`: the Toffoli list, from the embedded and controlled gates of
  `CSLibExt/Computability/Complexity/QMA/KFoldPolyTime.lean`.
* `mcnotList`, `mcnotGates_eq_mcnotList`: the ladder as a list expression.
* `polyRaw_mcnotGates`, `polyRaw_zeroFlips`, `polyRaw_pcnotGates`: the multiply- and
  pattern-controlled NOT gate lists.

All results are derived here.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest

set_option autoImplicit false

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

variable {α : Type} [BitstringEncoding α]

/-! ### The Toffoli list -/

-- The five-gate Toffoli list.
theorem polyRaw_toffoliGates {x y z : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y)
    (hz : PolyRaw z) : PolyRaw (fun a => toffoliGates (x a) (y a) (z a)) :=
  (PolyRaw.cons (polyRaw_controlledGate vGate hy hz)
    (PolyRaw.cons (polyRaw_controlledGate xGate hx hy)
      (PolyRaw.cons (polyRaw_controlledGate vDagGate hy hz)
        (PolyRaw.cons (polyRaw_controlledGate xGate hx hy)
          (PolyRaw.singleton (polyRaw_controlledGate vGate hx hz)))))).congr fun _ => rfl

/-! ### The multiply-controlled NOT ladder as a list expression -/

/-- **Ladder pairs.** For controls $c_0, c_1, \dots$ and ancillas $w_0, w_1, \dots$, the pairs
$(h_i, c_{i+1})$ where $h_0 = c_0$ and $h_{i+1} = w_i$: the qubit holding the conjunction so far
and the next control. -/
def ladderPairs (ctrls ws : List ℕ) : List (ℕ × ℕ) := (ctrls.take 1 ++ ws).zip (ctrls.drop 1)

/-- **Ladder triples.** The ladder pairs that write into an ancilla, each with that ancilla. -/
def ladderTriples (ctrls ws : List ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (ladderPairs ctrls ws).zip (ws.zip (ctrls.drop 2))

/-- **Ladder block.** The Toffoli list of a ladder triple. -/
def ladderBlock (x : (ℕ × ℕ) × (ℕ × ℕ)) : List QGate := toffoliGates x.1.1 x.1.2 x.2.1

/-- **Multiply-controlled NOT as a list expression.** A CNOT for a single control; otherwise
the Toffoli lists that compute the conjunctions into the ancillas, the final Toffoli list into the
target when there are enough ancillas, and the computing Toffoli lists again in reverse order. -/
def mcnotList (ctrls : List ℕ) (t : ℕ) (ws : List ℕ) : List QGate :=
  (if ctrls.length = 1 then ctrls.map (fun a => controlledGate xGate a t) else []) ++
    ((ladderTriples ctrls ws).flatMap ladderBlock ++
      ((((ladderPairs ctrls ws).drop (ctrls.length - 2)).take 1).flatMap
          (fun x => toffoliGates x.1 x.2 t) ++
        (ladderTriples ctrls ws).reverse.flatMap ladderBlock))

private theorem mcnotLadder_eq (t : ℕ) : ∀ (cs : List ℕ) (a c : ℕ) (ws : List ℕ),
    mcnotLadder a c cs t ws =
      (((a :: ws).zip (c :: cs)).zip (ws.zip cs)).flatMap ladderBlock ++
        (((((a :: ws).zip (c :: cs)).drop cs.length).take 1).flatMap
            (fun x => toffoliGates x.1 x.2 t) ++
          (((a :: ws).zip (c :: cs)).zip (ws.zip cs)).reverse.flatMap ladderBlock) := by
  intro cs
  induction cs with
  | nil => intro a c ws; simp [mcnotLadder]
  | cons c' cs ih =>
    intro a c ws
    cases ws with
    | nil => simp [mcnotLadder]
    | cons w ws =>
      rw [mcnotLadder, ih]
      simp [ladderBlock, List.append_assoc]

/-- **The ladder is the list expression.** For all controls, targets and ancilla lists, the
multiply-controlled NOT gate list equals its list expression.

Source: derived here. -/
theorem mcnotGates_eq_mcnotList (ctrls : List ℕ) (t : ℕ) (ws : List ℕ) :
    mcnotGates ctrls t ws = mcnotList ctrls t ws := by
  match ctrls with
  | [] => simp [mcnotGates, mcnotList, ladderTriples, ladderPairs]
  | [a] => simp [mcnotGates, mcnotList, ladderTriples, ladderPairs]
  | a :: c :: cs =>
    rw [mcnotGates, mcnotLadder_eq]
    simp [mcnotList, ladderTriples, ladderPairs]

private theorem polyRaw_ladderBlock : PolyRaw ladderBlock := by
  have h₁ : PolyRaw (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have h₂ : PolyRaw (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2) := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have h₃ : PolyRaw (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  exact polyRaw_toffoliGates h₁ h₂ h₃

/-- **Multiply-controlled NOT gate lists are raw polynomial-time.** If the controls
$c : \alpha \to \mathrm{List}\,\mathbb{N}$, the target $t : \alpha \to \mathbb{N}$ and the
ancillas $w : \alpha \to \mathrm{List}\,\mathbb{N}$ are raw polynomial-time, then so is the map
sending $a$ to the multiply-controlled NOT gate list with controls $c(a)$, target $t(a)$ and
ancillas $w(a)$.

Source: derived here. -/
theorem polyRaw_mcnotGates {cs : α → List ℕ} {t : α → ℕ} {ws : α → List ℕ} (hcs : PolyRaw cs)
    (ht : PolyRaw t) (hws : PolyRaw ws) : PolyRaw (fun a => mcnotGates (cs a) (t a) (ws a)) := by
  have hP : PolyRaw (fun a => ladderPairs (cs a) (ws a)) :=
    PolyTime.zip (PolyRaw.append (PolyTime.take hcs (PolyRaw.const (1 : ℕ))) hws)
      (PolyTime.drop hcs (PolyRaw.const (1 : ℕ)))
  have hT : PolyRaw (fun a => ladderTriples (cs a) (ws a)) :=
    PolyTime.zip hP (PolyTime.zip hws (PolyTime.drop hcs (PolyRaw.const (2 : ℕ))))
  have hB : PolyRaw (fun x : α × ((ℕ × ℕ) × (ℕ × ℕ)) => ladderBlock x.2) :=
    PolyRaw.comp PolyRaw.snd polyRaw_ladderBlock
  have hc₁ : PolyRaw (fun x : α × ℕ => controlledGate xGate x.2 (t x.1)) :=
    polyRaw_controlledGate xGate PolyRaw.snd (PolyRaw.comp PolyRaw.fst ht)
  have h₁ : PolyRaw (fun a => if decide ((cs a).length = 1) then
      (cs a).map (fun c => controlledGate xGate c (t a)) else []) :=
    PolyRaw.ite (PolyTime.eq (PolyTime.length hcs) (PolyRaw.const (1 : ℕ)))
      (PolyRaw.listMap (f := fun a c => controlledGate xGate c (t a)) hcs hc₁) PolyRaw.nil
  have h₂ : PolyRaw (fun a => (ladderTriples (cs a) (ws a)).flatMap ladderBlock) :=
    PolyRaw.listFlatMap (f := fun _ x => ladderBlock x) hT hB
  have hx₁ : PolyRaw (fun x : α × (ℕ × ℕ) => x.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hx₂ : PolyRaw (fun x : α × (ℕ × ℕ) => x.2.2) := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hM : PolyRaw (fun a => ((ladderPairs (cs a) (ws a)).drop ((cs a).length - 2)).take 1) :=
    PolyTime.take (PolyTime.drop hP (PolyTime.sub (PolyTime.length hcs)
      (PolyRaw.const (2 : ℕ)))) (PolyRaw.const (1 : ℕ))
  have h₃ : PolyRaw (fun a =>
      (((ladderPairs (cs a) (ws a)).drop ((cs a).length - 2)).take 1).flatMap
        (fun x => toffoliGates x.1 x.2 (t a))) :=
    PolyRaw.listFlatMap (f := fun a x => toffoliGates x.1 x.2 (t a)) hM
      (polyRaw_toffoliGates hx₁ hx₂ (PolyRaw.comp PolyRaw.fst ht))
  have h₄ : PolyRaw (fun a => (ladderTriples (cs a) (ws a)).reverse.flatMap ladderBlock) :=
    PolyRaw.listFlatMap (f := fun _ x => ladderBlock x) (PolyTime.reverse hT) hB
  refine (PolyRaw.append h₁ (PolyRaw.append h₂ (PolyRaw.append h₃ h₄))).congr fun a => ?_
  rw [mcnotGates_eq_mcnotList]
  simp only [mcnotList, decide_eq_true_eq]

/-! ### Pattern-controlled NOT -/

-- The `X` gates on the qubits constrained to read `0`.
theorem polyRaw_zeroFlips {cs : α → List (ℕ × Bool)} {f : α → ℕ} (hcs : PolyRaw cs)
    (hf : PolyRaw f) : PolyRaw (fun a => zeroFlips (cs a) (f a)) := by
  have hnot : PolyRaw (fun b : Bool => !b) :=
    PolyRaw.boolOp (fun x _ => !x) PolyRaw.id PolyRaw.id
  have hp : PolyRaw (fun x : α × (ℕ × Bool) => !x.2.2) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) hnot
  have hz : PolyRaw (fun a => (cs a).filter (fun c => !c.2)) :=
    PolyTime.filter (p := fun _ c => !c.2) hcs hp
  have hq : PolyRaw (fun x : α × (ℕ × Bool) => x.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hm : PolyRaw (fun a => ((cs a).filter (fun c => !c.2)).map Prod.fst) :=
    PolyRaw.listMap (f := fun _ c => c.1) hz hq
  have he : PolyRaw (fun x : α × ℕ => embeddedGate xGate x.2 (f x.1)) :=
    polyRaw_embeddedGate xGate PolyRaw.snd (PolyRaw.comp PolyRaw.fst hf)
  exact (PolyRaw.listMap (f := fun a q => embeddedGate xGate q (f a)) hm he).congr fun _ => rfl

/-- **Pattern-controlled NOT gate lists are raw polynomial-time.** If the pattern
$c : \alpha \to \mathrm{List}\,(\mathbb{N} \times \mathrm{Bool})$, the target and spectator
$f, s : \alpha \to \mathbb{N}$ and the ancillas $w : \alpha \to \mathrm{List}\,\mathbb{N}$ are
raw polynomial-time, then so is the map sending $a$ to the pattern-controlled NOT gate list of
$c(a)$, $f(a)$, $s(a)$ and $w(a)$.

Source: derived here. -/
theorem polyRaw_pcnotGates {cs : α → List (ℕ × Bool)} {f spec : α → ℕ} {ws : α → List ℕ}
    (hcs : PolyRaw cs) (hf : PolyRaw f) (hspec : PolyRaw spec) (hws : PolyRaw ws) :
    PolyRaw (fun a => pcnotGates (cs a) (f a) (spec a) (ws a)) := by
  have hq : PolyRaw (fun x : α × (ℕ × Bool) => x.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hm : PolyRaw (fun a =>
      mcnotGates ((cs a).map Prod.fst) (f a) ((ws a).take ((cs a).length - 2))) :=
    polyRaw_mcnotGates (PolyRaw.listMap (f := fun _ c => c.1) hcs hq) hf
      (PolyTime.take hws (PolyTime.sub (PolyTime.length hcs) (PolyRaw.const (2 : ℕ))))
  have h := PolyRaw.ite (PolyTime.isEmpty hcs)
    (PolyRaw.singleton (polyRaw_embeddedGate xGate hf hspec))
    (PolyRaw.append (PolyRaw.append (polyRaw_zeroFlips hcs hf) hm) (polyRaw_zeroFlips hcs hf))
  refine h.congr fun a => ?_
  by_cases hc : cs a = [] <;> simp [pcnotGates, hc]

end Cslib.Complexity.Classes.QMA.EnergyTest
