/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
import CSLibExt.Computability.Complexity.CookLevin.ToffoliTableau
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.FixedLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.QMA.BasisWitness
import CSLibExt.Computability.Complexity.QuantumGates.CoinAcceptance
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Quantum circuits for a polynomial-time predicate with fair coins

For a polynomial-time predicate $R$ on triples of bitstrings, there are polynomially many 2-local
gates with rational entries, generated in polynomial time from $x$, that accept the input $x$ with
a classical witness $w$ with probability the fraction of the coin strings $r$ for which
$R(x, w, r)$ is true (`exists_gates_of_isPolyTime`).

Source: derived here.
-/

namespace Cslib.Complexity.Classes.QMA

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.CookLevin.Situation Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

/-- **Polynomial-time machines for a predicate on raw bitstrings**: the input is the bitstring
itself, and the output is the one-bit string of the answer. -/
private abbrev BitMachine (V : List Bool → Bool) : Type 1 :=
  _root_.Turing.TM2ComputableInPolyTime (fun y : List Bool => y) (fun y : List Bool => y)
    fun y => [V y]

namespace BitMachine

variable {V : List Bool → Bool} (h : BitMachine V)

/-! ### Sizes and wires -/

/-- The encoding of the machine used by its tableau. -/
private noncomputable def code : Enc h.tm := Enc.ofFinTM2 h.tm

/-- **Length of the word** $\delta(x)\,w\,r$ for $|x| = n$, $|w| = m$ and $|r| = p$. -/
private def wordLen (n m p : ℕ) : ℕ := 2 * n + 1 + (m + p)

/-- **Number of steps of the tableau**: the time bound of the machine at the length of the word. -/
private def steps (n m p : ℕ) : ℕ := h.time.eval (wordLen n m p)

/-- **Height of the tableau**: a bound on every stack height during the run, plus the window
depth. -/
private def height (n m p : ℕ) : ℕ := wordLen n m p + h.steps n m p * depth h.tm + depth h.tm

/-- **First of the two wires that hold $1$**, right after the input, the witness and the coins. -/
private def oneWire (n m p : ℕ) : ℕ := n + m + p

/-- **First wire of the tableau**, after the two constant wires and the $2n + 1$ wires that hold
the self-delimiting form of the input. -/
private def firstWire (n m p : ℕ) : ℕ := oneWire n m p + 2 + (2 * n + 1)

/-- **Wire of bit $j$ of the word** $\delta(x)\,w\,r$. -/
private def wordWire (n m p j : ℕ) : ℕ :=
  if j < 2 * n + 1 then oneWire n m p + 2 + j else n + (j - (2 * n + 1))

/-- **Number of ancilla qubits**: the coins, the two constant wires, the wires of $\delta(x)$ and
the tableau. -/
private noncomputable def ancillas (n m p : ℕ) : ℕ :=
  p + 2 + (2 * n + 1) + (h.code.rowWidth (h.height n m p) +
    h.steps n m p * h.code.stepWidth (h.height n m p))

open Classical in
/-- **Code of the accepting output symbol**, the symbol of the bit true on the output stack; it is
$0$ when the machine never writes that symbol. -/
private noncomputable def answerCode : ℕ :=
  if ∃ n, h.code.dec h.tm.k₁ n = h.outputAlphabet.invFun true then
    h.code.enc h.tm.k₁ (h.outputAlphabet.invFun true) else 0

/-- **Wire of the answer**: the top cell of the output stack after the last step, at the code of
the accepting symbol. -/
private noncomputable def answerWire (n m p : ℕ) : ℕ :=
  h.code.cellWire (h.height n m p) (firstWire n m p) (h.steps n m p) (h.code.kc h.tm.k₁) 0
    h.answerCode

/-! ### The circuit -/

/-- **Definitions that write $\delta(x)$** on its wires. -/
private def inputDefs (x : List Bool) (m p : ℕ) : List WireDef :=
  (delimit x).zipIdx.map fun b => (oneWire x.length m p + 2 + b.2,
    if b.1 then [(oneWire x.length m p, oneWire x.length m p + 1)] else [])

/-- **The Toffoli program of the verifier**: write $\delta(x)$, then run the tableau. -/
private noncomputable def program (x : List Bool) (m p : ℕ) : List WireDef :=
  inputDefs x m p ++ h.code.tableau (h.height x.length m p) (firstWire x.length m p)
    (oneWire x.length m p) (wordLen x.length m p) (wordWire x.length m p)
    (h.code.lc (some h.tm.main, h.tm.initialState)) (h.code.kc h.tm.k₀)
    (h.code.enc h.tm.k₀ (h.inputAlphabet.invFun true))
    (h.code.enc h.tm.k₀ (h.inputAlphabet.invFun false)) (h.steps x.length m p)

/-- **The reversible part of the circuit**: set the two constant wires, then run the program. -/
private noncomputable def reversibleGates (x : List Bool) (m p : ℕ) : List QGate :=
  ([embeddedGate xGate (oneWire x.length m p) (oneWire x.length m p + 1)] ++
    [embeddedGate xGate (oneWire x.length m p + 1) (oneWire x.length m p)]) ++
  programGates (h.program x m p)

/-- **The verifier circuit**: toss the coins, run the reversible part, and swap the wire of the
answer with qubit $0$. -/
private noncomputable def verifierGates (x : List Bool) (m p : ℕ) : List QGate :=
  coinGates (List.range' (x.length + m) p) ++
    (h.reversibleGates x m p ++ [outputSwap (h.answerWire x.length m p)])

/-! ### Validity -/

private theorem program_targets (x : List Bool) (m p : ℕ) :
    (h.program x m p).map Prod.fst = List.range' (oneWire x.length m p + 2)
      (2 * x.length + 1 + (h.code.rowWidth (h.height x.length m p) +
        h.steps x.length m p * h.code.stepWidth (h.height x.length m p))) := by
  have h1 : (inputDefs x m p).map Prod.fst =
      List.range' (oneWire x.length m p + 2) (2 * x.length + 1) := by
    rw [inputDefs, List.map_map, ← length_delimit, List.range'_eq_map_range,
      List.range_eq_range', ← List.zipIdx_map_snd 0 (delimit x), List.map_map]
    rfl
  rw [program, List.map_append, h1, Enc.tableau_targets, firstWire, List.range'_append_1]

private theorem target_mem {x : List Bool} {m p : ℕ} {d : WireDef} (hd : d ∈ h.program x m p) :
    oneWire x.length m p + 2 ≤ d.1 ∧ d.1 < x.length + m + h.ancillas x.length m p := by
  have h1 := List.mem_map_of_mem (f := Prod.fst) hd
  rw [program_targets, List.mem_range'_1] at h1
  refine ⟨h1.1, h1.2.trans_eq ?_⟩
  rw [ancillas, oneWire]
  omega

private theorem depth_le_height (n m p : ℕ) : depth h.tm ≤ h.height n m p := by
  rw [height]
  omega

private theorem wordWire_lt {n m p j : ℕ} (hj : j < wordLen n m p) :
    wordWire n m p j < firstWire n m p ∧ wordWire n m p j ≠ oneWire n m p := by
  unfold wordLen at hj
  unfold wordWire firstWire oneWire
  split_ifs <;> omega

private theorem program_sources (x : List Bool) (m p : ℕ) :
    ∀ d ∈ h.program x m p, ∀ q ∈ d.2, q.1 ≠ q.2 ∧ q.1 < d.1 ∧ q.2 < d.1 := by
  intro d hd q hq
  rw [program, List.mem_append] at hd
  rcases hd with hd | hd
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hd
    dsimp only at hq ⊢
    split_ifs at hq
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨by simp, by dsimp only; omega, by dsimp only; omega⟩
    · simp at hq
  · exact h.code.tableau_sources (h.depth_le_height _ _ _) (by rw [firstWire]; omega)
      (fun j hj => wordWire_lt hj) d hd q hq

private theorem program_valid (x : List Bool) (m p : ℕ) :
    ∀ d ∈ h.program x m p, d.Valid (x.length + m + h.ancillas x.length m p) :=
  fun d hd => ⟨(h.target_mem hd).2, h.program_sources x m p d hd⟩

private theorem answerCode_lt : h.answerCode < h.code.g := by
  unfold answerCode
  split_ifs with h1
  · obtain ⟨n, hn⟩ := h1
    rw [← hn, h.code.enc_dec]
    exact Nat.lt_of_le_of_lt n.2 (h.code.sz_lt_g _)
  · exact h.code.g_pos

private theorem answerWire_bounds (n m p : ℕ) :
    0 < h.answerWire n m p ∧ h.answerWire n m p < n + m + h.ancillas n m p := by
  have h1 : 0 < h.height n m p := by rw [height, wordLen]; omega
  have h2 := h.code.cellWire_lt_end (B := firstWire n m p) (T := h.steps n m p)
    (h.code.kc_lt h.tm.k₁) h1 h.answerCode_lt
  constructor
  · rw [answerWire, Enc.cellWire, firstWire]
    omega
  · refine h2.trans_eq ?_
    rw [firstWire, ancillas, oneWire]
    omega

/-- **The gates of the verifier circuit are well formed** on $|x| + m + a$ qubits, where $a$ is the
number of ancilla qubits.

Source: derived here. -/
private theorem verifierGates_wellFormed (x : List Bool) (m p : ℕ) :
    ∀ g ∈ h.verifierGates x m p,
      QGateWellFormed (x.length + m + h.ancillas x.length m p) g := by
  have hN : x.length + m + p + 1 < x.length + m + h.ancillas x.length m p := by
    rw [ancillas]
    omega
  have h1 : ∀ g ∈ coinGates (List.range' (x.length + m) p),
      QGateWellFormed (x.length + m + h.ancillas x.length m p) g :=
    coinGates_wellFormed fun q hq => by
      rw [List.mem_range'_1] at hq
      omega
  intro g hg
  simp only [verifierGates, reversibleGates, List.mem_append, List.mem_singleton] at hg
  rcases hg with hg | ((hg | hg) | hg) | hg
  · exact h1 g hg
  · rw [hg]
    exact embeddedGate_wellFormed xGate xGate_unitary (by omega) (by rw [oneWire]; omega)
      (by rw [oneWire]; omega)
  · rw [hg]
    exact embeddedGate_wellFormed xGate xGate_unitary (by omega) (by rw [oneWire]; omega)
      (by rw [oneWire]; omega)
  · exact programGates_wellFormed (h.program_valid x m p) g hg
  · rw [hg]
    exact qGateWellFormed_swap (h.answerWire_bounds _ _ _).1 (h.answerWire_bounds _ _ _).2

/-! ### Correctness -/

-- The answer cell after the last step.
private theorem answer_cell (y : List Bool) {T : ℕ} (hT : h.time.eval y.length ≤ T) :
    (h.code.cell (runI h.tm (_root_.Turing.initList h.tm (y.map h.inputAlphabet.invFun)) T)
      (h.code.kc h.tm.k₁) 0 = h.answerCode) ↔ V y = true := by
  have hrun := runI_haltList h.tm _ _ (h.outputsFun y) hT
  have hgood := h.code.run_good (y.map h.inputAlphabet.invFun) T
  rw [hrun] at hgood ⊢
  have hstk : (_root_.Turing.haltList h.tm ([V y].map h.outputAlphabet.invFun)).stk h.tm.k₁ =
      [h.outputAlphabet.invFun (V y)] := by simp [_root_.Turing.haltList]
  obtain ⟨n, hn⟩ := hgood h.tm.k₁ (h.outputAlphabet.invFun (V y)) (by rw [hstk]; simp)
  have hcell : h.code.cell (_root_.Turing.haltList h.tm ([V y].map h.outputAlphabet.invFun))
      (h.code.kc h.tm.k₁) 0 = h.code.enc h.tm.k₁ (h.outputAlphabet.invFun (V y)) := by
    rw [h.code.cell_kc, hstk]
    rfl
  rw [hcell]
  cases hV : V y with
  | true =>
    rw [hV] at hn
    simp only [answerCode, iff_true]
    rw [ite_eq_left ⟨n, hn⟩]
  | false =>
    rw [hV] at hn
    simp only [Bool.false_eq_true, iff_false, answerCode]
    split_ifs with h1
    · obtain ⟨n', hn'⟩ := h1
      rw [← hn, ← hn', h.code.enc_dec, h.code.enc_dec]
      intro he
      have h2 : h.outputAlphabet.invFun false = h.outputAlphabet.invFun true := by
        rw [← hn, ← hn', Fin.ext (Nat.succ_injective he)]
      exact absurd (h.outputAlphabet.symm.injective h2) (by simp)
    · rw [← hn, h.code.enc_dec]
      exact Nat.succ_ne_zero _

-- The program, started on the bits of `x`, `w`, `r` and the two constant wires, answers `V`.
private theorem program_answer (x w r : List Bool) {f : ℕ → ZMod 2}
    (hf1 : f (oneWire x.length w.length r.length) = 1)
    (hf1' : f (oneWire x.length w.length r.length + 1) = 1)
    (hfz : ∀ (i : ℕ) (hi : i < (w ++ r).length),
      f (x.length + i) = if (w ++ r)[i] then 1 else 0)
    (hf0 : ∀ q, oneWire x.length w.length r.length + 2 ≤ q → f q = 0) :
    runDefs (h.program x w.length r.length) f
        (h.answerWire x.length w.length r.length) =
      if V (delimit x ++ (w ++ r)) then 1 else 0 := by
  set D := h.program x w.length r.length with hD
  have hsrc : ∀ d ∈ D, ∀ q ∈ d.2, q.1 < d.1 ∧ q.2 < d.1 := fun d hd q hq =>
    (h.program_sources x w.length r.length d hd q hq).2
  have hinc : (D.map Prod.fst).Pairwise (· < ·) := by
    rw [hD, program_targets]
    exact List.pairwise_lt_range'
  have heq : ∀ d ∈ D, runDefs D f d.1 =
      (d.2.map fun q => runDefs D f q.1 * runDefs D f q.2).sum := fun d hd => by
    rw [runDefs_of_mem hsrc hinc f hd, hf0 _ (h.target_mem hd).1, zero_add]
  have hlow : ∀ q < oneWire x.length w.length r.length + 2, runDefs D f q = f q :=
    fun q hq => runDefs_of_forall_ne (fun d hd => (hq.trans_le (h.target_mem hd).1).ne') f
  have hone := (hlow _ (by omega)).trans hf1
  have hone' := (hlow _ (by omega)).trans hf1'
  set y := delimit x ++ (w ++ r) with hy
  have hylen : y.length = wordLen x.length w.length r.length := by
    rw [hy, List.length_append, length_delimit, List.length_append, wordLen]
  have hword : ∀ (j : ℕ) (hj : j < y.length),
      runDefs D f (wordWire x.length w.length r.length j) = if y[j] then 1 else 0 := by
    intro j hj
    by_cases hjx : j < 2 * x.length + 1
    · have hjx' : j < (delimit x).length := by rwa [length_delimit]
      have hmem : (oneWire x.length w.length r.length + 2 + j,
          if (delimit x)[j] then [(oneWire x.length w.length r.length,
            oneWire x.length w.length r.length + 1)] else []) ∈ D := by
        refine List.mem_append_left _ (List.mem_map.mpr ⟨((delimit x)[j], j), ?_, rfl⟩)
        rw [List.mem_zipIdx_iff_getElem?]
        exact List.getElem?_eq_getElem hjx'
      rw [wordWire, ite_eq_left hjx, heq _ hmem]
      have hyj : y[j] = (delimit x)[j] := List.getElem_append_left hjx'
      rw [hyj]
      split_ifs <;> simp [hone, hone']
    · have hi : j - (2 * x.length + 1) < (w ++ r).length := by
        rw [hylen, wordLen] at hj
        rw [List.length_append]
        omega
      rw [wordWire, ite_eq_right hjx, hlow _ (by
        rw [List.length_append] at hi
        rw [oneWire]
        omega), hfz _ hi]
      have hyj : y[j] = (w ++ r)[j - (2 * x.length + 1)] := by
        simp only [hy]
        rw [List.getElem_append_right (by rw [length_delimit]; omega)]
        simp only [length_delimit]
      rw [hyj]
  have htab := (h.code.tableau_correct (T := h.steps x.length w.length r.length)
    (H := h.height x.length w.length r.length) (B := firstWire x.length w.length r.length)
    (o := oneWire x.length w.length r.length) (w := wordWire x.length w.length r.length)
    (F := runDefs D f) h.inputAlphabet.invFun
    (fun he => absurd (h.inputAlphabet.symm.injective he) (by simp)) y
    (fun d hd => heq d (List.mem_append_right _ (by rw [hylen] at hd; exact hd)))
    hone hone' hword (by rw [hylen, height]) _ le_rfl).2 _ (h.code.kc_lt h.tm.k₁) 0
    (by rw [height, wordLen]; omega) _ h.answerCode_lt
  rw [answerWire, htab]
  simp only [h.answer_cell y (show h.time.eval y.length ≤ h.steps x.length w.length r.length by
    rw [hylen, steps])]

-- Basis indices on `p` qubits as coin strings.
private def coinEquiv (p : ℕ) : Fin (2 ^ p) ≃ (Fin p → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)

private theorem coinEquiv_apply {p : ℕ} (z : Fin (2 ^ p)) (i : Fin p) :
    (if coinEquiv p z i then (1 : ZMod 2) else 0) = wireBits z.val i := by
  change (if finTwoEquiv (qBit i.val z.val) then (1 : ZMod 2) else 0) = _
  unfold wireBits
  generalize qBit i.val z.val = b
  revert b
  decide

/-- **Acceptance probability of the verifier circuit.** On input $x$ and a classical witness $w$,
with $p$ coins, the circuit applied to the tensor product of the basis states of $x$ and $w$ and
of the all-zero state on the ancilla qubits measures $1$ on qubit $0$ with probability
$|\{r \in \{0,1\}^p : V(\delta(x)\,w\,r)\}| / 2^p$, where $\delta(x)$ is the self-delimiting form
of $x$.

Source: derived here. -/
private theorem acceptProb_verifierGates (x w : List Bool) (p : ℕ) :
    acceptProb (applyCircuit (x.length + w.length + h.ancillas x.length w.length p)
      (h.verifierGates x w.length p)
      (initState x w.length (h.ancillas x.length w.length p) (basisState w))) =
      (Set.ncard {r : Fin p → Bool | V (delimit x ++ (w ++ List.ofFn r)) = true} : ℝ) /
        2 ^ p := by
  obtain ⟨s₀, hs₀, hsw, hs0⟩ :=
    exists_initState_basisState x w (h.ancillas x.length w.length p)
  have hN : x.length + w.length + p + 1 <
      x.length + w.length + h.ancillas x.length w.length p := by
    rw [ancillas]
    omega
  obtain ⟨hans0, hans⟩ := h.answerWire_bounds x.length w.length p
  have hvalid := h.program_valid x w.length p
  set o := oneWire x.length w.length p with ho
  have hoN : o + 1 < x.length + w.length + h.ancillas x.length w.length p := by
    rw [ho, oneWire]
    omega
  obtain ⟨σ₁, ha1, hb1⟩ := exists_perm_xGate (q := o) (p := o + 1) (by omega)
    (Nat.lt_of_succ_lt hoN) hoN
  obtain ⟨σ₂, ha2, hb2⟩ := exists_perm_xGate (q := o + 1) (p := o) (by omega) hoN
    (Nat.lt_of_succ_lt hoN)
  obtain ⟨σ₃, ha3, hb3⟩ := exists_perm_programGates hvalid
  have hG : ActsAsPerm _ (h.reversibleGates x w.length p) (σ₃ * (σ₂ * σ₁)) :=
    (ha1.append ha2).append ha3
  rw [hs₀, verifierGates, acceptProb_coinGates_perm (by omega) hans0 hans hG s₀
    fun q _ => hs0 _ (by omega)]
  congr 1
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  refine congrArg _ (Nat.card_congr (Equiv.subtypeEquiv (coinEquiv p) fun z => ?_))
  set t := relabelInsert p (x.length + w.length + ·) z s₀ with ht
  have hcoin : ∀ i < p, wireBits t.val (x.length + w.length + i) = wireBits z.val i :=
    fun i hi => by
      unfold wireBits
      rw [ht, qBit_relabelInsert_self (by omega) (by omega) _ _ hi]
  have hrest : ∀ q, (∀ i < p, x.length + w.length + i ≠ q) →
      wireBits t.val q = wireBits s₀.val q := fun q hq => by
    unfold wireBits
    rw [ht, qBit_relabelInsert_of_forall_ne _ _ hq]
  have hzero : ∀ q, o ≤ q → wireBits t.val q = 0 := fun q hq => by
    rw [hrest q fun i hi => by rw [ho, oneWire] at hq; omega]
    unfold wireBits
    rw [hs0 q (by rw [ho, oneWire] at hq; omega)]
    rfl
  have hr : (List.ofFn (coinEquiv p z)).length = p := List.length_ofFn
  have key := h.program_answer x w (List.ofFn (coinEquiv p z))
    (f := Function.update (Function.update (wireBits t.val) o 1) (o + 1) 1)
  rw [hr] at key
  rw [← wireBits_eq_one_iff, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb3, hb2, hb1,
    hzero o le_rfl, Function.update_of_ne (Nat.succ_ne_self o), hzero (o + 1) (Nat.le_succ o),
    zero_add, key]
  · by_cases hV : V (delimit x ++ (w ++ List.ofFn (coinEquiv p z))) = true <;> simp [hV]
  · rw [Function.update_of_ne (Nat.succ_ne_self o).symm, Function.update_self]
  · rw [Function.update_self]
  · intro i hi
    rw [List.length_append, hr] at hi
    rw [Function.update_of_ne (by rw [ho, oneWire]; omega),
      Function.update_of_ne (by rw [ho, oneWire]; omega)]
    by_cases hiw : i < w.length
    · rw [hrest _ fun j _ => by omega, List.getElem_append_left hiw]
      unfold wireBits
      rw [hsw i hiw]
      split_ifs <;> rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hiw)
      have hj : j < p := by omega
      rw [← Nat.add_assoc, hcoin j hj, ← coinEquiv_apply z ⟨j, hj⟩,
        List.getElem_append_right (by omega)]
      simp
  · intro q hq
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hzero q (by omega)]

/-! ### Generation in polynomial time -/

section Generation

variable (m p : Polynomial ℕ)

-- The sizes are fixed polynomials in the length of the input.
private noncomputable def wordLenPoly : Polynomial ℕ := 2 * Polynomial.X + 1 + (m + p)

private noncomputable def stepsPoly : Polynomial ℕ := h.time.comp (wordLenPoly m p)

private noncomputable def heightPoly : Polynomial ℕ :=
  wordLenPoly m p + h.stepsPoly m p * Polynomial.C (depth h.tm) + Polynomial.C (depth h.tm)

private theorem eval_wordLenPoly (n : ℕ) :
    (wordLenPoly m p).eval n = wordLen n (m.eval n) (p.eval n) := by
  simp [wordLenPoly, wordLen]

private theorem eval_stepsPoly (n : ℕ) :
    (h.stepsPoly m p).eval n = h.steps n (m.eval n) (p.eval n) := by
  rw [stepsPoly, Polynomial.eval_comp, eval_wordLenPoly, steps]

private theorem eval_heightPoly (n : ℕ) :
    (h.heightPoly m p).eval n = h.height n (m.eval n) (p.eval n) := by
  simp only [heightPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_wordLenPoly, eval_stepsPoly, height]

/-- **The number of ancilla qubits is polynomial.** For polynomials $m$ and $p$ with
natural-number coefficients, some such polynomial $a$ gives, at every $n$, the number of ancilla
qubits of the verifier circuit for input length $n$, witness length $m(n)$ and $p(n)$ coins. -/
private theorem exists_polynomial_ancillas :
    ∃ a : Polynomial ℕ, ∀ n, a.eval n = h.ancillas n (m.eval n) (p.eval n) := by
  let W : Polynomial ℕ := Polynomial.C h.code.A0 +
    Polynomial.C h.code.KK * h.heightPoly m p * Polynomial.C h.code.g
  refine ⟨p + 2 + (2 * Polynomial.X + 1) + (W + h.stepsPoly m p *
    (W + Polynomial.C (h.code.N * (h.code.winLen + 1)))), fun n => ?_⟩
  simp only [W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, eval_heightPoly, eval_stepsPoly, ancillas,
    Enc.stepWidth, Enc.rowWidth]

private theorem polyRaw_eval (q : Polynomial ℕ) : PolyRaw fun x : List Bool => q.eval x.length :=
  PolyRaw.polyEval q PolyRaw.length

private theorem eval_length_le (q : Polynomial ℕ) (x : List Bool) :
    q.eval x.length ≤ q.eval (bitEncode x).length :=
  MetaMathlibExt.TM2Composition.eval_mono q (PolyRaw.length_le_encode_list x)

/-- **The verifier circuit is generated in polynomial time.** For polynomials $m$ and $p$ with
natural-number coefficients, the map sending a bitstring $x$ to the gate list of the verifier
circuit on $x$ with witness length $m(|x|)$ and $p(|x|)$ coins is raw polynomial-time.

Source: derived here. -/
private theorem polyRaw_verifierGates : PolyRaw fun x : List Bool =>
    h.verifierGates x (m.eval x.length) (p.eval x.length) := by
  have hL := (polyRaw_eval (wordLenPoly m p)).congr fun x => eval_wordLenPoly m p x.length
  have hS := (polyRaw_eval (h.stepsPoly m p)).congr fun x => h.eval_stepsPoly m p x.length
  have hK := (polyRaw_eval (h.heightPoly m p)).congr fun x => h.eval_heightPoly m p x.length
  have hO : PolyRaw fun x : List Bool => oneWire x.length (m.eval x.length) (p.eval x.length) :=
    PolyRaw.natAdd (PolyRaw.natAdd PolyRaw.length (polyRaw_eval m)) (polyRaw_eval p)
  have hO1 := PolyRaw.natAdd hO (PolyRaw.const 1)
  have hX : PolyRaw fun x : List Bool => 2 * x.length + 1 :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) PolyRaw.length) (PolyRaw.const 1)
  have hB : PolyRaw fun x : List Bool => firstWire x.length (m.eval x.length) (p.eval x.length) :=
    PolyRaw.natAdd (PolyRaw.natAdd hO (PolyRaw.const 2)) hX
  have hc : PolyRaw fun x : List Bool => x.length + m.eval x.length :=
    PolyRaw.natAdd PolyRaw.length (polyRaw_eval m)
  have hcoins : PolyRaw fun x : List Bool =>
      coinGates (List.range' (x.length + m.eval x.length) (p.eval x.length)) := by
    have hi := PolyRaw.natAdd (hc.comp_fst (γ := ℕ)) PolyRaw.snd
    refine (PolyRaw.listMap (f := fun (x : List Bool) i => (x.length + m.eval x.length + i,
      x.length + m.eval x.length + i + 1, entriesOf (onLow vGate)))
      (PolyRaw.range (polyRaw_eval p) p (eval_length_le p))
      (PolyRaw.pair hi (PolyRaw.pair (PolyRaw.natAdd hi (PolyRaw.const 1))
        (PolyRaw.const _)))).congr fun x => ?_
    rw [coinGates, List.range'_eq_map_range, List.map_map]
    exact List.map_congr_left fun i _ => by simp [embeddedGate]
  have hinput : PolyRaw fun x : List Bool =>
      inputDefs x (m.eval x.length) (p.eval x.length) := by
    have ho := hO.comp_fst (γ := Bool × ℕ)
    have ho1 := hO1.comp_fst (γ := Bool × ℕ)
    exact PolyRaw.listMapIdx (h := fun x : List Bool => delimit x)
      (f := fun x b => (oneWire x.length (m.eval x.length) (p.eval x.length) + 2 + b.2,
        if b.1 then [(oneWire x.length (m.eval x.length) (p.eval x.length),
          oneWire x.length (m.eval x.length) (p.eval x.length) + 1)] else []))
      (PolyRaw.of_bits StreamScan.polyDelimit)
      (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natAdd ho (PolyRaw.const 2)) PolyRaw.snd_snd)
        (PolyRaw.ite PolyRaw.snd_fst (PolyRaw.singleton (PolyRaw.pair ho ho1)) PolyRaw.nil))
  have hword : PolyRaw fun q : List Bool × ℕ =>
      wordWire q.1.length (m.eval q.1.length) (p.eval q.1.length) q.2 :=
    PolyRaw.ifProp (P := fun q : List Bool × ℕ => q.2 < 2 * q.1.length + 1)
      (PolyRaw.comp (PolyRaw.pair PolyRaw.snd hX.comp_fst) PolyRaw.natLt)
      (PolyRaw.natAdd (PolyRaw.natAdd hO.comp_fst (PolyRaw.const 2)) PolyRaw.snd)
      (PolyRaw.natAdd PolyRaw.length.comp_fst (PolyRaw.natSub PolyRaw.snd hX.comp_fst))
  have hprog : PolyRaw fun x : List Bool => h.program x (m.eval x.length) (p.eval x.length) :=
    PolyRaw.append hinput (h.code.polyRaw_tableau hK hB hO hL hS hword _ _ _ _
      (h.heightPoly m p + h.stepsPoly m p)
      (fun x => by
        have := eval_length_le (h.heightPoly m p) x
        rw [Polynomial.eval_add, ← eval_heightPoly]
        omega)
      (fun x => by
        have := eval_length_le (h.stepsPoly m p) x
        rw [Polynomial.eval_add, ← eval_stepsPoly]
        omega))
  have hans : PolyRaw fun x : List Bool =>
      h.answerWire x.length (m.eval x.length) (p.eval x.length) :=
    h.code.polyRaw_cellWire hK hB hS _ _ (PolyRaw.const 0)
  have hx1 : PolyRaw fun x : List Bool => embeddedGate xGate
      (oneWire x.length (m.eval x.length) (p.eval x.length))
      (oneWire x.length (m.eval x.length) (p.eval x.length) + 1) :=
    (PolyRaw.pair hO (PolyRaw.pair hO1 (PolyRaw.const (entriesOf (onLow xGate))))).congr
      fun x => by simp [embeddedGate]
  have hx2 : PolyRaw fun x : List Bool => embeddedGate xGate
      (oneWire x.length (m.eval x.length) (p.eval x.length) + 1)
      (oneWire x.length (m.eval x.length) (p.eval x.length)) :=
    (PolyRaw.pair hO (PolyRaw.pair hO1 (PolyRaw.const (entriesOf (onHigh xGate))))).congr
      fun x => by simp [embeddedGate]
  exact PolyRaw.append hcoins (PolyRaw.append
    (PolyRaw.append (PolyRaw.append (PolyRaw.singleton hx1) (PolyRaw.singleton hx2))
      (PolyRaw.comp hprog polyRaw_programGates))
    (PolyRaw.singleton (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair hans (PolyRaw.const _)))))

/-- **The number of gates of the verifier circuit is polynomial** in the length of the input, for
witness length $m(|x|)$ and $p(|x|)$ coins with $m$ and $p$ polynomials. -/
private theorem exists_polynomial_length_le : ∃ s : Polynomial ℕ, ∀ x : List Bool,
    (h.verifierGates x (m.eval x.length) (p.eval x.length)).length ≤ s.eval x.length := by
  obtain ⟨F, hF, hFe⟩ := h.polyRaw_verifierGates m p
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hF
  refine ⟨q.comp (Polynomial.C 3 * Polynomial.X), fun x => ?_⟩
  have h1 := PolyRaw.length_le_encode_list
    (h.verifierGates x (m.eval x.length) (p.eval x.length))
  have h2 := hq (bitEncode x)
  rw [hFe, FrameLoop.length_bitEncode_bits] at h2
  simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    using h1.trans h2

end Generation

end BitMachine

/-! ### Predicates on triples of bitstrings -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame afterFrame)

-- The predicate on one bitstring: the input in self-delimiting form, then `m` witness bits, then
-- the coins.
private def rawPredicate (m : Polynomial ℕ) (R : List Bool × List Bool × List Bool → Bool)
    (y : List Bool) : Bool :=
  R (firstFrame y, (afterFrame y).take (m.eval (firstFrame y).length),
    (afterFrame y).drop (m.eval (firstFrame y).length))

private theorem isPolyTime_rawPredicate (m : Polynomial ℕ)
    {R : List Bool × List Bool × List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (rawPredicate m R) := by
  have hx := FrameLoop.polyFirstFrame
  have hz := FrameLoop.polyAfterFrame
  have hm : IsPolyTime fun y => List.replicate (m.eval (firstFrame y).length) true :=
    hx.comp (polyReplicate m)
  have ht := (PolyTime.pair hm hz).comp PolyTime.takeU
  have hd := (PolyTime.pair hm hz).comp PolyTime.dropU
  exact PolyTime.of_eq ((PolyTime.pair hx (PolyTime.pair ht hd)).comp hR) fun y => by
    simp [rawPredicate]

private theorem rawPredicate_append {m : Polynomial ℕ}
    (R : List Bool × List Bool × List Bool → Bool) {x w : List Bool}
    (hw : w.length = m.eval x.length) (r : List Bool) :
    rawPredicate m R (delimit x ++ (w ++ r)) = R (x, w, r) := by
  simp only [rawPredicate, FrameLoop.firstFrame_delimit, FrameLoop.afterFrame_delimit, ← hw,
    List.take_left, List.drop_left]

/-- **Quantum circuits for a polynomial-time predicate with a classical witness and fair coins.**
Let $R$ be a polynomial-time predicate on triples of bitstrings, and let $m$ and $p$ be polynomials
with natural-number coefficients. Then there are such polynomials $a$ and $s$ and a
polynomial-time map $G$ from bitstrings to lists of 2-local gates with rational entries such that,
for every bitstring $x$, with $n = |x|$:

* the list $G(x)$ has at most $s(n)$ gates, each well formed on $n + m(n) + a(n)$ qubits;
* for every bitstring $w$ of length $m(n)$, applying $G(x)$ to the tensor product of the basis
  states of $x$ and $w$ and the all-zero state on $a(n)$ ancilla qubits gives a state in which
  qubit $0$ measures $1$ with probability $|\{r \in \{0,1\}^{p(n)} : R(x, w, r)\}| / 2^{p(n)}$.

Source: derived here. -/
public theorem exists_gates_of_isPolyTime {R : List Bool × List Bool × List Bool → Bool}
    (hR : IsPolyTime R) (m p : Polynomial ℕ) :
    ∃ (a s : Polynomial ℕ) (gates : List Bool → List QGate), IsPolyTime gates ∧
      (∀ x, (gates x).length ≤ s.eval x.length) ∧
      (∀ x, ∀ g ∈ gates x, QGateWellFormed (x.length + m.eval x.length + a.eval x.length) g) ∧
      ∀ x w : List Bool, w.length = m.eval x.length →
        acceptProb (applyCircuit (x.length + w.length + a.eval x.length) (gates x)
          (initState x w.length (a.eval x.length) (basisState w))) =
        (Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, w, List.ofFn r) = true} : ℝ) /
          2 ^ p.eval x.length := by
  obtain ⟨h⟩ : Nonempty (BitMachine (rawPredicate m R)) :=
    Cslib.Complexity.Preimage.raw_computable (FrameLoop.polyBit (isPolyTime_rawPredicate m hR))
  obtain ⟨a, ha⟩ := h.exists_polynomial_ancillas m p
  obtain ⟨s, hs⟩ := h.exists_polynomial_length_le m p
  refine ⟨a, s, fun x => h.verifierGates x (m.eval x.length) (p.eval x.length),
    (h.polyRaw_verifierGates m p).isPolyTime, hs, fun x g hg => ?_, fun x w hw => ?_⟩
  · rw [ha]
    exact h.verifierGates_wellFormed x _ _ g hg
  · beta_reduce
    rw [ha, ← hw, h.acceptProb_verifierGates]
    simp only [rawPredicate_append R hw]

end Cslib.Complexity.Classes.QMA
