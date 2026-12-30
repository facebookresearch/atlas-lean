/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.EnergyTest.PolyTimeGates
public import CSLibExt.Computability.Complexity.QMA.EnergyTest.Acceptance
import CSLibExt.Computability.Complexity.MapFirst
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polynomial-time generation of the energy test circuit

The label-controlled energy test circuit on $m + (K + (R + 1))$ qubits, for a list $L$ of Pauli
tests, has at least $K + R + 1$ and at most $O(K + R + |L| (R + 1)(K + R))$ gates. Its size is
polynomial in the values of $K$ and $R$, not in their bit lengths, so the circuit is produced in
polynomial time from a description in which $K$ and $R$ are given in unary (or are polynomially
bounded in the input length), and not from one in which they are given in binary.

The circuit is built from list maps over the label indices, the weight levels and the index and
weight registers, binary arithmetic on qubit indices, binary digits of label indices and weights,
and the pattern-controlled NOT gate lists of
`CSLibExt/Computability/Complexity/QMA/EnergyTest/PolyTimeGates.lean`. Each builder is shown raw
polynomial-time in a shared context, given raw polynomial-time maps for its arguments and for the
ranges $0, \dots, K - 1$ and $0, \dots, R - 1$; the gate lists over the finitely many positions of
a two-qubit Pauli label are written out explicitly.

## Main declarations

* `polyRaw_energyTestCircuit`: the circuit is raw polynomial-time in a shared context whenever its
  parameters are, and the ranges of $K$ and $R$ are.
* `polyRaw_energyTestCircuit_of_le`: the same with $K$ and $R$ in binary, bounded by polynomials
  in the input length.
* `isPolyTime_energyTestCircuit_unary`: the circuit is polynomial-time computable from
  $(m, 1^K, 1^R, \mathit{anc}, \mathit{flag}, \mathit{pool}, L)$.
* `not_isPolyTime_energyTestCircuit_binary`: it is not polynomial-time computable from
  $(m, K, R, \mathit{anc}, \mathit{flag}, \mathit{pool}, L)$ with $K$ in binary.

All results are derived here.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest

set_option autoImplicit false

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

variable {α : Type} [BitstringEncoding α]

/-! ### Selection gates -/

-- The label-index constraints and shifted constraints.
theorem polyRaw_indexCtrls {m K i : α → ℕ} (hm : PolyRaw m)
    (hrK : PolyRaw (fun a => List.range (K a))) (hi : PolyRaw i) :
    PolyRaw (fun a => indexCtrls (m a) (K a) (i a)) := by
  have hf : PolyRaw (fun x : α × ℕ => (m x.1 + x.2, (i x.1).testBit x.2)) :=
    PolyRaw.pair (PolyTime.add (PolyRaw.comp PolyRaw.fst hm) PolyRaw.snd)
      (PolyTime.testBit (PolyRaw.comp PolyRaw.fst hi) PolyRaw.snd)
  exact (PolyRaw.listMap (f := fun a k => (m a + k, (i a).testBit k)) hrK hf).congr fun _ => rfl

theorem polyRaw_shiftCtrls {o : α → ℕ} {cs : α → List (ℕ × Bool)} (ho : PolyRaw o)
    (hcs : PolyRaw cs) : PolyRaw (fun a => shiftCtrls (o a) (cs a)) := by
  have hf : PolyRaw (fun x : α × (ℕ × Bool) => (o x.1 + x.2.1, x.2.2)) :=
    PolyRaw.pair (PolyTime.add (PolyRaw.comp PolyRaw.fst ho)
      (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
  exact (PolyRaw.listMap (f := fun a c => (o a + c.1, c.2)) hcs hf).congr fun _ => rfl

-- The comparison pattern and comparison levels of a weight.
theorem polyRaw_cmpPattern {R w j : α → ℕ} (hR : PolyRaw R)
    (hrR : PolyRaw (fun a => List.range (R a))) (hw : PolyRaw w) (hj : PolyRaw j) :
    PolyRaw (fun a => cmpPattern (R a) (w a) (j a)) := by
  have h₁ : PolyRaw (fun a => if decide (j a < R a) then [(j a, false)] else []) :=
    PolyRaw.ite (PolyTime.lt hj hR) (PolyRaw.singleton (PolyRaw.pair hj (PolyRaw.const false)))
      PolyRaw.nil
  have hp : PolyRaw (fun x : α × ℕ => decide (j x.1 < x.2)) :=
    PolyTime.lt (PolyRaw.comp PolyRaw.fst hj) PolyRaw.snd
  have hfl : PolyRaw (fun a => (List.range (R a)).filter (fun k => decide (j a < k))) :=
    PolyTime.filter (p := fun a k => decide (j a < k)) hrR hp
  have hf : PolyRaw (fun x : α × ℕ => (x.2, (w x.1).testBit x.2)) :=
    PolyRaw.pair PolyRaw.snd (PolyTime.testBit (PolyRaw.comp PolyRaw.fst hw) PolyRaw.snd)
  have h₂ := PolyRaw.listMap (f := fun a k => (k, (w a).testBit k)) hfl hf
  exact (PolyRaw.append h₁ h₂).congr fun a => by simp only [cmpPattern, decide_eq_true_eq]

theorem polyRaw_cmpLevels {R w : α → ℕ} (hrR₁ : PolyRaw (fun a => List.range (R a + 1)))
    (hw : PolyRaw w) : PolyRaw (fun a => cmpLevels (R a) (w a)) := by
  have hp : PolyRaw (fun x : α × ℕ => (w x.1).testBit x.2) :=
    PolyTime.testBit (PolyRaw.comp PolyRaw.fst hw) PolyRaw.snd
  exact (PolyTime.filter (p := fun a j => (w a).testBit j) hrR₁ hp).congr fun _ => rfl

/-- **Selection gates are raw polynomial-time.** If the parameters $m, K, R, i, w, f, s$ and the
ancillas of the selection gates are raw polynomial-time maps on $\alpha$, and so are
$a \mapsto (0, \dots, K(a) - 1)$ and $a \mapsto (0, \dots, R(a) - 1)$, then the selection gates
of label index $i(a)$ and weight $w(a)$ are raw polynomial-time in $a$.

Source: derived here. -/
theorem polyRaw_selectGates {m K R i w f spec : α → ℕ} {ws : α → List ℕ} (hm : PolyRaw m)
    (hK : PolyRaw K) (hR : PolyRaw R) (hi : PolyRaw i) (hw : PolyRaw w) (hf : PolyRaw f)
    (hspec : PolyRaw spec) (hws : PolyRaw ws) (hrK : PolyRaw (fun a => List.range (K a)))
    (hrR : PolyRaw (fun a => List.range (R a))) :
    PolyRaw (fun a => selectGates (m a) (K a) (R a) (i a) (w a) (f a) (spec a) (ws a)) := by
  have hrR₁ : PolyRaw (fun a => List.range (R a + 1)) :=
    (PolyRaw.append hrR (PolyRaw.singleton hR)).congr fun a => List.range_succ.symm
  have F {β : Type} [BitstringEncoding β] {g : α → β} (hg : PolyRaw g) :
      PolyRaw (fun x : α × ℕ => g x.1) := PolyRaw.comp PolyRaw.fst hg
  have hc : PolyRaw (fun x : α × ℕ => indexCtrls (m x.1) (K x.1) (i x.1) ++
      shiftCtrls (m x.1 + K x.1) (cmpPattern (R x.1) (w x.1) x.2)) :=
    PolyRaw.append (polyRaw_indexCtrls (F hm) (F hrK) (F hi))
      (polyRaw_shiftCtrls (PolyTime.add (F hm) (F hK))
        (polyRaw_cmpPattern (F hR) (F hrR) (F hw) PolyRaw.snd))
  have hs : PolyRaw (fun a => selectCtrls (m a) (K a) (R a) (i a) (w a)) :=
    (PolyRaw.listMap (f := fun a j => indexCtrls (m a) (K a) (i a) ++
      shiftCtrls (m a + K a) (cmpPattern (R a) (w a) j)) (polyRaw_cmpLevels hrR₁ hw) hc).congr
      fun _ => rfl
  have G {β : Type} [BitstringEncoding β] {g : α → β} (hg : PolyRaw g) :
      PolyRaw (fun x : α × List (ℕ × Bool) => g x.1) := PolyRaw.comp PolyRaw.fst hg
  have hp : PolyRaw (fun x : α × List (ℕ × Bool) => pcnotGates x.2 (f x.1) (spec x.1) (ws x.1)) :=
    polyRaw_pcnotGates PolyRaw.snd (G hf) (G hspec) (G hws)
  exact (PolyRaw.listFlatMap (f := fun a cs => pcnotGates cs (f a) (spec a) (ws a)) hs hp).congr
    fun _ => rfl

/-! ### The flag-controlled Pauli test -/

/-- **Controlled letter.** The flag-controlled basis change and parity gates of one Pauli letter
with $X$ bit $x$ and $Z$ bit $z$ on qubit $q$, with flag $f$ and answer qubit $\mathit{anc}$. -/
def ctrlLetter (x z : Bool) (f q anc : ℕ) : List QGate :=
  (if x then (if z then [controlledGate sDagGate f q, controlledGate omegaH f q]
    else [controlledGate omegaH f q]) else []) ++
  (if x || z then toffoliGates f q anc else [])

/-- **Controlled test as a list expression.** The flag-controlled core of a Pauli test, written
out over its two qubits. -/
def ctrlCoreList (T : PauliTest) (f anc : ℕ) : List QGate :=
  ctrlLetter T.2.1.1.1 T.2.1.2.1 f T.1.1 anc ++ ctrlLetter T.2.1.1.2 T.2.1.2.2 f T.1.2 anc ++
    (if T.2.2.1 then [controlledGate xGate f anc] else [])

private theorem ctrlLetter_eq (x z : Bool) (f q anc : ℕ) :
    ctrlBasisChangeGates (zbit x) (zbit z) f q ++ ctrlParityGates (zbit x) (zbit z) f q anc =
      ctrlLetter x z f q anc := by
  have h₁ : ∀ v : Bool, (zbit v = 1) = (v = true) := by decide
  have h₀ : ∀ v : Bool, (zbit v = 0) = (v = false) := by decide
  simp only [ctrlBasisChangeGates, ctrlParityGates, ctrlLetter, h₁, h₀]
  cases x <;> cases z <;> rfl

/-- **The controlled test is the list expression.** For every Pauli test, the flag-controlled
core of its label equals its list expression.

Source: derived here. -/
theorem ctrlCore_eq_ctrlCoreList (T : PauliTest) (f anc : ℕ) :
    ctrlCore (PauliTest.addr T) (PauliTest.xBits T) (PauliTest.zBits T) (PauliTest.neg T) f anc =
      ctrlCoreList T f anc := by
  simp only [ctrlCore, ctrlCoreList, List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, PauliTest.addr,
    PauliTest.xBits, PauliTest.zBits, PauliTest.neg]
  simp only [Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, ctrlLetter_eq,
    List.append_assoc]
  rfl

-- The controlled letter and the controlled test.
theorem polyRaw_ctrlLetter {x z : α → Bool} {f q anc : α → ℕ} (hx : PolyRaw x) (hz : PolyRaw z)
    (hf : PolyRaw f) (hq : PolyRaw q) (hanc : PolyRaw anc) :
    PolyRaw (fun a => ctrlLetter (x a) (z a) (f a) (q a) (anc a)) := by
  have h₁ := PolyRaw.ite hx (PolyRaw.ite hz
      (PolyRaw.cons (polyRaw_controlledGate sDagGate hf hq)
        (PolyRaw.singleton (polyRaw_controlledGate omegaH hf hq)))
      (PolyRaw.singleton (polyRaw_controlledGate omegaH hf hq))) PolyRaw.nil
  have h₂ := PolyRaw.ite (PolyRaw.boolOp Bool.or hx hz) (polyRaw_toffoliGates hf hq hanc)
    PolyRaw.nil
  exact (PolyRaw.append h₁ h₂).congr fun _ => rfl

theorem polyRaw_ctrlCore {T : α → PauliTest} {f anc : α → ℕ} (hT : PolyRaw T) (hf : PolyRaw f)
    (hanc : PolyRaw anc) :
    PolyRaw (fun a => ctrlCore (PauliTest.addr (T a)) (PauliTest.xBits (T a))
      (PauliTest.zBits (T a)) (PauliTest.neg (T a)) (f a) (anc a)) := by
  have p₁ : PolyRaw (fun a => (T a).1) := PolyRaw.comp hT PolyRaw.fst
  have p₂ : PolyRaw (fun a => (T a).2) := PolyRaw.comp hT PolyRaw.snd
  have q₁ : PolyRaw (fun a => (T a).1.1) := PolyRaw.comp p₁ PolyRaw.fst
  have q₂ : PolyRaw (fun a => (T a).1.2) := PolyRaw.comp p₁ PolyRaw.snd
  have b : PolyRaw (fun a => (T a).2.1) := PolyRaw.comp p₂ PolyRaw.fst
  have bx : PolyRaw (fun a => (T a).2.1.1) := PolyRaw.comp b PolyRaw.fst
  have bz : PolyRaw (fun a => (T a).2.1.2) := PolyRaw.comp b PolyRaw.snd
  have x₁ : PolyRaw (fun a => (T a).2.1.1.1) := PolyRaw.comp bx PolyRaw.fst
  have x₂ : PolyRaw (fun a => (T a).2.1.1.2) := PolyRaw.comp bx PolyRaw.snd
  have z₁ : PolyRaw (fun a => (T a).2.1.2.1) := PolyRaw.comp bz PolyRaw.fst
  have z₂ : PolyRaw (fun a => (T a).2.1.2.2) := PolyRaw.comp bz PolyRaw.snd
  have ng : PolyRaw (fun a => (T a).2.2.1) :=
    PolyRaw.comp (PolyRaw.comp p₂ PolyRaw.snd) PolyRaw.fst
  have h := PolyRaw.append (PolyRaw.append (polyRaw_ctrlLetter x₁ z₁ hf q₁ hanc)
      (polyRaw_ctrlLetter x₂ z₂ hf q₂ hanc))
    (PolyRaw.ite ng (PolyRaw.singleton (polyRaw_controlledGate xGate hf hanc)) PolyRaw.nil)
  exact h.congr fun a => (ctrlCore_eq_ctrlCoreList (T a) (f a) (anc a)).symm

/-! ### The circuit -/

private theorem labelBlocks_eq (m K R anc flag : ℕ) (pool : List ℕ) :
    ∀ (L : List PauliTest) (i : ℕ), labelBlocks m K R anc flag pool i L =
      (L.zipIdx i).flatMap (fun p => labelBlock m K R anc flag pool p.2 p.1)
  | [], _ => rfl
  | T :: Ts, i => by
    rw [labelBlocks, labelBlocks_eq m K R anc flag pool Ts (i + 1), List.zipIdx_cons,
      List.flatMap_cons]

-- The block of one test.
theorem polyRaw_labelBlock {m K R anc flag i : α → ℕ} {pool : α → List ℕ} {T : α → PauliTest}
    (hm : PolyRaw m) (hK : PolyRaw K) (hR : PolyRaw R) (hanc : PolyRaw anc)
    (hflag : PolyRaw flag) (hpool : PolyRaw pool) (hi : PolyRaw i) (hT : PolyRaw T)
    (hrK : PolyRaw (fun a => List.range (K a))) (hrR : PolyRaw (fun a => List.range (R a))) :
    PolyRaw (fun a => labelBlock (m a) (K a) (R a) (anc a) (flag a) (pool a) (i a) (T a)) := by
  have hw : PolyRaw (fun a => PauliTest.weight (T a)) :=
    (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp hT PolyRaw.snd) PolyRaw.snd) PolyRaw.snd).congr
      fun _ => rfl
  have hsel := polyRaw_selectGates hm hK hR hi hw hflag hanc hpool hrK hrR
  have hcoin : PolyRaw (fun a => coinQ (m a) (K a) (R a)) := PolyTime.add hm (PolyTime.add hK hR)
  have hpc := polyRaw_pcnotGates (PolyRaw.cons (PolyRaw.pair hflag (PolyRaw.const true))
      (PolyRaw.singleton (PolyRaw.pair hcoin (PolyRaw.const true)))) hanc hflag hpool
  exact (PolyRaw.append (PolyRaw.append (PolyRaw.append hsel hpc) (polyRaw_ctrlCore hT hflag hanc))
    hsel).congr fun _ => rfl

/-- **The energy test circuit is raw polynomial-time in its parameters.** Let $m, K, R,
\mathit{anc}, \mathit{flag} : \alpha \to \mathbb{N}$, $\mathit{pool} : \alpha \to
\mathrm{List}\,\mathbb{N}$ and $L : \alpha \to \mathrm{List}$ of Pauli tests be raw
polynomial-time, and let the ranges $a \mapsto (0, \dots, K(a) - 1)$ and
$a \mapsto (0, \dots, R(a) - 1)$ be raw polynomial-time as well. Then the map sending $a$ to the
label-controlled energy test circuit with these parameters is raw polynomial-time. The hypothesis
on the ranges is where the size of the circuit enters: it holds when $K$ and $R$ are bounded by a
polynomial in the input length, and fails when they may be exponential in it.

Source: derived here. -/
theorem polyRaw_energyTestCircuit {m K R anc flag : α → ℕ} {pool : α → List ℕ}
    {L : α → List PauliTest} (hm : PolyRaw m) (hK : PolyRaw K) (hR : PolyRaw R)
    (hanc : PolyRaw anc) (hflag : PolyRaw flag) (hpool : PolyRaw pool) (hL : PolyRaw L)
    (hrK : PolyRaw (fun a => List.range (K a))) (hrR : PolyRaw (fun a => List.range (R a))) :
    PolyRaw (fun a => energyTestCircuit (m a) (K a) (R a) (anc a) (flag a) (pool a) (L a)) := by
  have hrR₁ : PolyRaw (fun a => List.range (R a + 1)) :=
    (PolyRaw.append hrR (PolyRaw.singleton hR)).congr fun a => List.range_succ.symm
  have hsh : PolyRaw (fun x : α × ℕ => K x.1 + x.2) :=
    PolyTime.add (PolyRaw.comp PolyRaw.fst hK) PolyRaw.snd
  have hrKR : PolyRaw (fun a => List.range (K a + (R a + 1))) :=
    (PolyRaw.append hrK (PolyRaw.listMap (f := fun a k => K a + k) hrR₁ hsh)).congr
      fun a => List.range_add.symm
  have he : PolyRaw (fun x : α × ℕ => embeddedGate omegaH (m x.1 + x.2) (anc x.1)) :=
    polyRaw_embeddedGate omegaH (PolyTime.add (PolyRaw.comp PolyRaw.fst hm) PolyRaw.snd)
      (PolyRaw.comp PolyRaw.fst hanc)
  have hprep : PolyRaw (fun a => prepGates (m a) (K a + (R a + 1)) (anc a)) :=
    (PolyRaw.listMap (f := fun a k => embeddedGate omegaH (m a + k) (anc a)) hrKR he).congr
      fun _ => rfl
  have hcoin : PolyRaw (fun a => coinQ (m a) (K a) (R a)) := PolyTime.add hm (PolyTime.add hK hR)
  have hpc := polyRaw_pcnotGates (PolyRaw.singleton (PolyRaw.pair hcoin (PolyRaw.const true)))
    hanc hflag hpool
  have F {β : Type} [BitstringEncoding β] {g : α → β} (hg : PolyRaw g) :
      PolyRaw (fun x : α × (PauliTest × ℕ) => g x.1) := PolyRaw.comp PolyRaw.fst hg
  have hb : PolyRaw (fun x : α × (PauliTest × ℕ) => labelBlock (m x.1) (K x.1) (R x.1)
      (anc x.1) (flag x.1) (pool x.1) x.2.2 x.2.1) :=
    polyRaw_labelBlock (F hm) (F hK) (F hR) (F hanc) (F hflag) (F hpool)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd) (PolyRaw.comp PolyRaw.snd PolyRaw.fst) (F hrK)
      (F hrR)
  have hbl : PolyRaw (fun a => labelBlocks (m a) (K a) (R a) (anc a) (flag a) (pool a) 0 (L a)) :=
    (PolyRaw.listFlatMapIdx (f := fun a p => labelBlock (m a) (K a) (R a) (anc a) (flag a)
      (pool a) p.2 p.1) hL hb).congr fun a => (labelBlocks_eq _ _ _ _ _ _ (L a) 0).symm
  have hsw : PolyRaw (fun a => outputSwap (anc a)) :=
    PolyRaw.pair (PolyRaw.const (0 : ℕ)) (PolyRaw.pair hanc (PolyRaw.const swapEntries))
  exact (PolyRaw.append (PolyRaw.append (PolyRaw.append hprep hpc) hbl)
    (PolyRaw.singleton hsw)).congr fun _ => rfl

/-- **The energy test circuit with polynomially bounded register sizes.** In the setting of the
previous theorem, suppose that $K(a) \le r_K(|e(a)|)$ and $R(a) \le r_R(|e(a)|)$ for polynomials
$r_K, r_R$ with natural-number coefficients, where $e$ is the canonical bitstring encoding. Then
the map sending $a$ to the energy test circuit with parameters $m(a), K(a), R(a),
\mathit{anc}(a), \mathit{flag}(a), \mathit{pool}(a), L(a)$ is raw polynomial-time, with $K$ and
$R$ computed in binary.

Source: derived here. -/
theorem polyRaw_energyTestCircuit_of_le {m K R anc flag : α → ℕ} {pool : α → List ℕ}
    {L : α → List PauliTest} (hm : PolyRaw m) (hK : PolyRaw K) (hR : PolyRaw R)
    (hanc : PolyRaw anc) (hflag : PolyRaw flag) (hpool : PolyRaw pool) (hL : PolyRaw L)
    (rK rR : Polynomial ℕ) (hKle : ∀ a, K a ≤ rK.eval (bitEncode a).length)
    (hRle : ∀ a, R a ≤ rR.eval (bitEncode a).length) :
    PolyRaw (fun a => energyTestCircuit (m a) (K a) (R a) (anc a) (flag a) (pool a) (L a)) :=
  polyRaw_energyTestCircuit hm hK hR hanc hflag hpool hL (PolyRaw.range hK rK hKle)
    (PolyRaw.range hR rR hRle)

/-- **The energy test circuit is polynomial-time from unary register sizes.** For a type
$\upsilon$ with a canonical bitstring encoding, the map sending
$(m, u, v, \mathit{anc}, \mathit{flag}, \mathit{pool}, L)$, with $u, v$ lists over $\upsilon$, to
the label-controlled energy test circuit with $K = |u|$ and $R = |v|$ and the other parameters as
given is polynomial-time computable.

Source: derived here. -/
theorem isPolyTime_energyTestCircuit_unary {υ : Type} [BitstringEncoding υ] :
    IsPolyTime (fun p : ℕ × List υ × List υ × ℕ × ℕ × List ℕ × List PauliTest =>
      energyTestCircuit p.1 p.2.1.length p.2.2.1.length p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2) := by
  have s₁ : PolyRaw (fun p : ℕ × List υ × List υ × ℕ × ℕ × List ℕ × List PauliTest => p.2) :=
    PolyRaw.snd
  have s₂ := PolyRaw.comp s₁ PolyRaw.snd
  have s₃ := PolyRaw.comp s₂ PolyRaw.snd
  have s₄ := PolyRaw.comp s₃ PolyRaw.snd
  have s₅ := PolyRaw.comp s₄ PolyRaw.snd
  have u := PolyRaw.comp s₁ PolyRaw.fst
  have v := PolyRaw.comp s₂ PolyRaw.fst
  have ru := PolyRaw.comp u (PolyRaw.rangeLength (α := υ))
  have rv := PolyRaw.comp v (PolyRaw.rangeLength (α := υ))
  exact (polyRaw_energyTestCircuit PolyRaw.fst (PolyTime.length u) (PolyTime.length v)
    (PolyRaw.comp s₃ PolyRaw.fst) (PolyRaw.comp s₄ PolyRaw.fst) (PolyRaw.comp s₅ PolyRaw.fst)
    (PolyRaw.comp s₅ PolyRaw.snd) ru rv).isPolyTime

/-! ### Binary register sizes -/

open Filter Asymptotics in
private theorem eventually_eval_lt_pow (p : Polynomial ℕ) :
    ∀ᶠ n in atTop, p.eval n < 2 ^ n := by
  have h : (fun n : ℕ => ((p.eval n : ℕ) : ℝ)) =o[atTop] (fun n : ℕ => (2 : ℝ) ^ n) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Pi.add_apply, Polynomial.eval_add, Nat.cast_add] using hp.add hq
    | monomial d a =>
      simpa only [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow] using
        (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (show (1 : ℝ) < 2 by norm_num)
          ).const_mul_left (a : ℝ)
  filter_upwards [h.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
  norm_num [Real.norm_eq_abs, abs_of_nonneg ((Nat.cast_nonneg (α := ℝ) (p.eval n))),
    abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ n by positivity)] at hn
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  exact_mod_cast (show ((p.eval n : ℕ) : ℝ) < (2 : ℝ) ^ n by linarith)

-- The circuit has at least `K + R + 1` gates.
private theorem le_length_energyTestCircuit (m K R anc flag : ℕ) (pool : List ℕ)
    (L : List PauliTest) : K + (R + 1) ≤ (energyTestCircuit m K R anc flag pool L).length := by
  have h := prepGates_length m (K + (R + 1)) anc
  simp only [energyTestCircuit, List.length_append]
  omega

/-- **The energy test circuit is not polynomial-time from binary register sizes.** The map
sending $(m, K, R, \mathit{anc}, \mathit{flag}, \mathit{pool}, L)$, with $K$ and $R$ in binary,
to the label-controlled energy test circuit is not polynomial-time computable: the circuit has
at least $K$ gates, which is exponential in the bit length of $K$.

Source: derived here. -/
theorem not_isPolyTime_energyTestCircuit_binary :
    ¬ IsPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List PauliTest =>
      energyTestCircuit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  rintro ⟨h⟩
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℕ, ∀ p : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List PauliTest,
      (bitEncode (energyTestCircuit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2)).length ≤ P.eval (bitEncode p).length :=
    ⟨_, fun p => Cslib.Complexity.Preimage.output_length_le h p⟩
  obtain ⟨n, hn⟩ := (eventually_eval_lt_pow
    (P.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 8))).exists
  have h₁ := hP (0, 2 ^ n, 0, 0, 0, [], [])
  dsimp only at h₁
  have h₂ := le_length_energyTestCircuit 0 (2 ^ n) 0 0 0 [] []
  have h₃ := PolyRaw.length_le_encode_list (energyTestCircuit 0 (2 ^ n) 0 0 0 [] [])
  have h₄ : (bitEncode ((0, 2 ^ n, 0, 0, 0, [], []) :
      ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List PauliTest)).length = 2 * n + 8 := by
    simp only [PolyRaw.encode_pair, PolyRaw.encode_nat, PolyRaw.encode_nil, List.length_append,
      length_delimit, BinaryNatEncoding.length_encodeNat, Nat.size_pow, Nat.size_zero,
      List.length_nil]
    omega
  rw [h₄] at h₁
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hn
  omega

end Cslib.Complexity.Classes.QMA.EnergyTest
