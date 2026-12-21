/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.Arithmetic.RippleCarry
public import Cslib.Computability.Circuit.Simulation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounded integer thresholds over a pure NAND basis

Accumulate the bias minus the selected weights as a two's-complement word. The bits of each
coefficient determine static wiring, while each data bit controls whether that coefficient is
added. The sign of the resulting word gives a strict comparison, including for negative biases.
-/

namespace Cslib.Circuits.WeightedThreshold

local notation "Basis" => Signature.mk Unit (fun _ => 2)
local notation "NAND" => (fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1))
variable {m w g : ℕ}

private def pair (u v : Wire m g) : Line Basis m g := ⟨(), ![u, v]⟩

-- Replace arithmetic-basis gates used by the upstream ripple adder by actual NAND programs.
private def primitive : (op : ArithGate) → Circuit Basis 2 1
  | .xor =>
    let p : Program Basis 2 1 := .gate .empty (pair (.input 0) (.input 1))
    let q := p.gate (pair (.input 0) (.gate 0))
    let r := q.gate (pair (.input 1) (.gate 0))
    ⟨r.gate (pair (.gate 1) (.gate 2)), fun _ => .gate 3⟩
  | .and =>
    let p : Program Basis 2 1 := .gate .empty (pair (.input 0) (.input 1))
    ⟨p.gate (pair (.gate 0) (.gate 0)), fun _ => .gate 1⟩
  | .or =>
    let p : Program Basis 2 1 := .gate .empty (pair (.input 0) (.input 0))
    let q := p.gate (pair (.input 1) (.input 1))
    ⟨q.gate (pair (.gate 0) (.gate 1)), fun _ => .gate 2⟩

private theorem primitive_ok (op : ArithGate) :
    (primitive op).Computes NAND (single (arithInterpretation op)) := by
  have tab : ∀ a b : Bool, (primitive op).eval NAND ![a, b] 0 = arithInterpretation op ![a, b] := by
    cases op <;> decide
  intro x; funext j
  have hx : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
  have : j = 0 := Subsingleton.elim _ _
  subst j
  change (primitive op).eval NAND x 0 = arithInterpretation op x
  simpa only [hx] using tab (x 0) (x 1)

-- Materialize the wire renaming after each source gate. Looking up old wires in this vector
-- avoids repeatedly evaluating a nested chain of finite-index case splits during execution.
private def bank {n g} (p : Program arithSignature n g) :
    Program Basis n (p.cost fun s => (primitive s).size) ×
      Vector (Wire n (p.cost fun s => (primitive s).size)) g :=
  match p with
  | .empty => (.empty, #v[])
  | .gate q l =>
    let (pre, labels) := bank q
    let block := primitive l.op
    let pins := Wire.elim Wire.input labels.get ∘ l.wires
    (pre.append pins block.program, (labels.map (Wire.castAdd block.size)).push
      (Program.appendedWire pins (block.outputs 0)))

private theorem bank_eq {n g} (p : Program arithSignature n g) :
    (bank p).1 = p.simulateProgram primitive ∧
      ∀ j, (bank p).2.get j = (p.simulateRenaming primitive).gates j := by
  induction p with
  | empty => exact ⟨rfl, fun j => j.elim0⟩
  | @gate g p l ih =>
    have route : Wire.elim Wire.input (bank p).2.get = (p.simulateRenaming primitive).apply := by
      funext w; cases w with
      | input => rfl
      | gate j => exact ih.2 j
    constructor
    · change (bank p).1.append (Wire.elim Wire.input (bank p).2.get ∘ l.wires) _ = _
      rw [ih.1, route]; rfl
    · intro j; refine Fin.lastCases ?_ (fun i => ?_) j
      · change ((Vector.map _ (bank p).2).push _)[g] = _
        erw [Vector.getElem_push_eq, route]
        exact (Wire.Renaming.skipLast_gates_last _ _).symm
      · change ((Vector.map _ (bank p).2).push _)[i.val] = _
        erw [Vector.getElem_push_lt i.isLt, Vector.getElem_map]
        change ((bank p).2.get i).castAdd _ = _
        rw [ih.2]; simp [Program.simulateRenaming, Program.simulate, Wire.Renaming.skipLast]

private def adder (w : ℕ) : Circuit Basis (2 * w + 1) w :=
  let c := rippleCarryAdder w
  let (program, labels) := bank c.program
  ⟨program, fun i => Wire.elim Wire.input labels.get (c.outputs i.castSucc)⟩

private theorem adder_budget (w) : (adder w).size ≤ 20 * w := by
  have h : ∀ op, (primitive op).size ≤ 4 := by intro op; cases op <;> decide
  calc
    _ ≤ (rippleCarryAdder w).program.cost (fun _ => 4) := Program.cost_mono _ h
    _ = _ := by rw [Program.cost_const, rippleCarryAdder_size]; omega

private theorem adder_eval (a b : BitVec w) (i : Fin w) :
    (adder w).eval NAND (rcaInput a b false) i = (a + b).getLsbD i := by
  let c := rippleCarryAdder w
  have ht := congrFun (c.program.trace_simulate primitive primitive_ok (rcaInput a b false))
    (c.outputs i.castSucc)
  have route : Wire.elim Wire.input (bank c.program).2.get =
      (c.program.simulateRenaming primitive).apply := by
    funext v; cases v with
    | input => rfl
    | gate j => exact (bank_eq c.program).2 j
  change (bank c.program).1.trace NAND (rcaInput a b false)
    (Wire.elim Wire.input (bank c.program).2.get (c.outputs i.castSucc)) = _
  rw [(bank_eq c.program).1, route]
  apply ht.trans
  change (rippleCarryAdder w).eval arithInterpretation (rcaInput a b false) ⟨i.val, by omega⟩ = _
  simpa [BitVec.adc_spec] using rippleCarryAdder_sum a b false i.val i.isLt

private def rails : Circuit Basis 1 2 :=
  let p : Program Basis 1 1 := .gate .empty (pair (.input 0) (.input 0))
  let q := p.gate (pair (.input 0) (.gate 0))
  ⟨q.gate (pair (.gate 1) (.gate 1)), ![.gate 2, .gate 1]⟩

private theorem rails_eval (x : Fin 1 → Bool) : rails.eval NAND x = ![false, true] := by
  have h : ∀ a : Bool, rails.eval NAND ![a] = ![false, true] := by decide
  have hx : ![x 0] = x := by funext i; fin_cases i; rfl
  simpa only [hx] using h (x 0)

private def bits (v : BitVec w) : Fin w → Bool := fun i => v.getLsbD i

-- State pins: first the accumulator, then the runtime pins (including the constructed zero).
private def plugs (z d : Fin m) (v : BitVec w) (j : Fin (2 * w + 1)) : Fin (w + m) :=
  if h : j.val < w then Fin.castAdd m ⟨j.val, h⟩ else if j.val < 2 * w then
    Fin.natAdd w (if v.getLsbD (j.val - w) then d else z) else Fin.natAdd w z

private theorem plugs_eval (z d : Fin m) (x : Fin m → Bool) (hz : x z = false) (a v : BitVec w) :
    Fin.append (bits a) x ∘ plugs z d v = rcaInput a (if x d then v else 0) false := by
  funext j
  by_cases h : j.val < w
  · simp only [Function.comp_apply, plugs, h, ↓reduceDIte, rcaInput, ↓reduceIte, Fin.append_left,
      bits]
  · by_cases h' : j.val < 2 * w
    · cases hd : x d <;> cases hv : v.getLsbD (j.val - w) <;> simp [plugs, rcaInput, *]
    · simp [plugs, rcaInput, h, h', hz]

private def addMasked (C : Circuit Basis m w) (z d : Fin m) (v : BitVec w) :=
  ((adder w).mapInputs (plugs z d v)).comp (C.append (.id Basis m))

private theorem addMasked_eval (C : Circuit Basis m w) (z d : Fin m) (v a : BitVec w)
    (x : Fin m → Bool) (hz : x z = false) (hC : C.eval NAND x = bits a) :
    (addMasked C z d v).eval NAND x = bits (a + if x d then v else 0) := by
  funext i
  simp only [addMasked, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
    Function.comp_id, Circuit.eval_mapInputs, hC, plugs_eval z d x hz, bits, adder_eval]

private def sumWord (w : ℕ) (bias : ℤ) (z o : Fin m) :
    (k : ℕ) → (Fin k → ℤ) → (Fin k → Fin m) → Circuit Basis m w
  | 0, _, _ => .wiring _ fun i => if (BitVec.ofInt w bias).getLsbD i then o else z
  | k + 1, a, d => addMasked (sumWord w bias z o k (a ∘ Fin.succ) (d ∘ Fin.succ)) z (d 0)
      (BitVec.ofInt w (-a 0))

private theorem sumWord_budget (w) (bias : ℤ) (z o : Fin m) (k) (a : Fin k → ℤ)
    (d : Fin k → Fin m) :
    (sumWord w bias z o k a d).size ≤ k * (20 * w) := by
  induction k with
  | zero => simp [sumWord]
  | succ k ih =>
    simp only [sumWord, addMasked, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
      Circuit.mapInputs_size, Nat.add_zero]
    rw [Nat.succ_mul k]
    exact Nat.add_le_add (ih _ _) (adder_budget w)

private theorem sumWord_eval (w) (bias : ℤ) (z o : Fin m) (x : Fin m → Bool)
    (hz : x z = false) (ho : x o = true) (k) (a : Fin k → ℤ) (d : Fin k → Fin m) :
    (sumWord w bias z o k a d).eval NAND x =
      bits (BitVec.ofInt w (bias - ∑ i, a i * ((x (d i)).toNat : ℤ))) := by
  induction k with
  | zero =>
    funext i; simp only [sumWord, Circuit.eval_wiring, Function.comp_apply, bits,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    split <;> simp_all
  | succ k ih =>
    rw [sumWord, addMasked_eval _ _ _ _ _ _ hz (ih _ _), Fin.sum_univ_succ]
    congr 1
    cases h : x (d 0)
    · simp
    · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one, mul_one, Function.comp_def,
        ← BitVec.ofInt_add]; congr 1; omega

private def bus {n : ℕ} (hn : 1 < n) : Circuit Basis n (n + 2) :=
  (Circuit.id _ n).append (rails.mapInputs fun _ => ⟨0, by omega⟩)

/-- **A signed threshold circuit with one Boolean output.**
For $n>1$ input bits and integer parameters $a_0,\ldots,a_{n-1},b$, use a $2n+2$-bit
two's-complement accumulator. Start at $b$
and subtract $a_i$ when input $i$ is one. Designate the sign bit. The parameters determine
wiring, not runtime inputs. Only binary NAND (negated conjunction) occurs; three gates derive
both constant values from a data pin. Outside the representable signed range the word wraps.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The signed accumulator and pure NAND
realization of the fixed-parameter threshold are defined here. -/
public def threshold {n : ℕ} (hn : 1 < n) (a : Fin n → ℤ) (b : ℤ) : Circuit Basis n 1 :=
  let w := 2 * n + 2
  let C := sumWord w b (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n (1 : Fin 2)) n a (Fin.castAdd 2)
  (C.comapOutputs (fun _ : Fin 1 => Fin.last (2 * n + 1))).comp (bus hn)

private theorem representable {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (x : Fin n → Bool)
    (ha : ∀ i, -(2 ^ n) ≤ a i ∧ a i ≤ 2 ^ n) (hb : -(2 ^ n) ≤ b ∧ b ≤ 2 ^ n) :
    let D := b - ∑ i, a i * ((x i).toNat : ℤ);
    -(2 ^ (2 * n + 1)) ≤ D ∧ D < 2 ^ (2 * n + 1) := by
  let M : ℤ := 2 ^ n
  have hi (i : Fin n) : -M ≤ a i * ((x i).toNat : ℤ) ∧ a i * ((x i).toNat : ℤ) ≤ M := by
    cases h : x i with
    | false => simp [M]
    | true => simpa using ha i
  have lo := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hi i).1)
  have up := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hi i).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo up
  have hm : (n : ℤ) + 1 ≤ M := by
    dsimp [M]; exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))
  have H := mul_le_mul_of_nonneg_right hm (show 0 ≤ M by dsimp [M]; positivity)
  have pos : 0 < M := by dsimp [M]; positivity
  have sq : (2 : ℤ) ^ (2 * n + 1) = M * M * 2 := by
    rw [show 2 * n + 1 = (n + n) + 1 by omega, pow_succ, pow_add]
  change -M ≤ b ∧ b ≤ M at hb
  dsimp only; rw [sq]; constructor <;> nlinarith [mul_pos pos pos]

/-- **A quadratic gate bound for signed weighted thresholds.**
Let $n>1$ and fix integer weights $a_i$ and an integer bias $b$, each in the inclusive interval
$[-2^n,2^n]$. For every Boolean input $x$, the output is one exactly when
$\sum_{i=0}^{n-1}a_i x_i>b$, reading false and true as $0$ and $1$. Equality returns zero.
The circuit has at most $61n^2$ binary NAND gates, including the gates producing its constant
signals. Input positions and wires do not count. Parameters are fixed when the circuit is built.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Correctness and the quadratic NAND budget
under the displayed bounds on the weights and bias are proved here. -/
public theorem threshold_spec {n : ℕ} (hn : 1 < n) (a : Fin n → ℤ) (b : ℤ)
    (ha : ∀ i, -(2 ^ n) ≤ a i ∧ a i ≤ 2 ^ n) (hb : -(2 ^ n) ≤ b ∧ b ≤ 2 ^ n) :
    (threshold hn a b).size ≤ 61 * n ^ 2 ∧
    (threshold hn a b).Computes NAND
      (single fun x => decide ((∑ i, a i * ((x i).toNat : ℤ)) > b)) := by
  let z := Fin.natAdd n (0 : Fin 2)
  let o := Fin.natAdd n (1 : Fin 2)
  let w := 2 * n + 2
  constructor
  · have h := sumWord_budget w b z o n a (Fin.castAdd 2)
    change 3 + (sumWord w b z o n a (Fin.castAdd 2)).size ≤ _
    have mul := Nat.mul_le_mul_left n (show 20 * w ≤ 60 * n by dsimp [w]; omega)
    nlinarith [show 4 ≤ n * n from Nat.mul_le_mul (by omega : 2 ≤ n) (by omega : 2 ≤ n)]
  · intro x; funext i
    let X := Fin.append x ![false, true]
    have stepBus : (bus hn).eval NAND x = X := by
      simp only [bus, Circuit.eval_append, Circuit.eval_mapInputs, Circuit.eval_wiring,
        Function.comp_id, rails_eval, X]
    have acc := sumWord_eval w b z o X (by simp [X, z]) (by simp [X, o]) n a (Fin.castAdd 2)
    let D := b - ∑ i, a i * ((x i).toNat : ℤ)
    change ((threshold hn a b).eval NAND x i) = decide ((∑ j, a j * ((x j).toNat : ℤ)) > b)
    rw [threshold, Circuit.eval_comp, stepBus, Circuit.eval_comapOutputs]
    change (sumWord w b z o n a (Fin.castAdd 2)).eval NAND X (Fin.last (2 * n + 1)) = _
    rw [acc]
    simp only [X, Fin.append_left, bits, Fin.val_last]
    change (BitVec.ofInt w D).getLsbD (2 * n + 1) = _
    rw [show 2 * n + 1 = w - 1 by rfl, ← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_toInt]
    obtain ⟨hl, hu⟩ := representable a b x ha hb
    rw [BitVec.toInt_ofInt_eq_self (w := w) (by dsimp [w]; omega) hl hu]
    simp [sub_neg]

end Cslib.Circuits.WeightedThreshold
