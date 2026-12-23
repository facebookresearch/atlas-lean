/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.VerifierCircuit

/-!
# The generated quantum circuit and its resource bounds

Prepare the coins, emit the reversible NAND program, then swap its output into qubit zero.
Both the register and gate counts are bounded by explicit polynomials in the raw input length.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP

section

open MetaMathlibExt MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding Turing
open Nand Simulation Cslib.Complexity.Classes QuantumGates Cslib.Complexity.CookLevin.Situation
namespace Compiler
variable {R : List Bool × List Bool → Bool} (V : Ver R) (E : Enc V.tm) (p : Polynomial ℕ)

/-- Numeric register bounds and the time horizon are polynomials in the raw input length. -/
def D : Polynomial ℕ := Polynomial.X + 1 + p
/-- Time bound with one extra step, ensuring a fresh final row even for empty inputs. -/
def Tpoly : Polynomial ℕ := V.time.comp (D p) + 1
/-- Polynomial stack cap for the entire run. -/
def Hpoly : Polynomial ℕ := D p + (Tpoly V p + 1) * Polynomial.C (depth V.tm) + 1
/-- Number of Boolean output fields in one row. -/
def Wpoly : Polynomial ℕ := Hpoly V p * Polynomial.C (stride E)
/-- A sufficient polynomial number of clean qubits, including the coins and workspace. -/
def ancillas : Polynomial ℕ := 2 * D p + Tpoly V p * (Wpoly V E p * Polynomial.C
    (rowFormula E).size)
/-- The input-width polynomial evaluates to the length of the separated input and coin string. -/
theorem D_eq (n : ℕ) : (D p).eval n = raw n (p.eval n) := by simp [D, raw]
/-- The height polynomial evaluates to the stack cap used by the machine simulator. -/
theorem H_eq (n : ℕ) : (Hpoly V p).eval n = high V (raw n (p.eval n)) ((Tpoly V p).eval n) := by
  simp [Hpoly, D_eq, high, capH]
/-- The row-width polynomial counts one block of fields for every allowed stack depth. -/
theorem W_eq (n : ℕ) : (Wpoly V E p).eval n = (Hpoly V p).eval n * stride E := by simp [Wpoly]

/-- Gate generator for a verifier with a fixed polynomial coin budget. -/
def gates (x : List Bool) : List QGate :=
  let n := x.length
  let m := p.eval n
  let t := (Tpoly V p).eval n
  prepare (n + 1) 0 m ++ (emit (raw n m) (tape V E n m t) ++ readout (lastAddr V E n m t))

/-- A list enumerating positions below a fixed polynomial in the raw input length is generated in
polynomial time. -/
theorem range_eval (q : Polynomial ℕ) : PolyRaw (fun x : List Bool =>
    List.range (q.eval x.length)) :=
  PolyRaw.range (PolyRaw.polyEval q PolyRaw.length) q
    (fun x => TM2Composition.eval_mono _ (PolyRaw.length_le_encode_list x))

/-- The source-address pairs for the entire NAND computation are generated in polynomial time in
the input length. -/
theorem tape_raw : PolyRaw (fun x : List Bool => tape V E x.length (p.eval x.length)
    ((Tpoly V p).eval x.length)) := by
  let n := List.length (α := Bool)
  have hn : PolyRaw n := PolyRaw.length
  have hm := PolyRaw.polyEval p hn
  have hd := (hn.natAdd (PolyRaw.const 1)).natAdd hm
  have hB := (PolyRaw.const 2).natMul hd
  have hT := PolyRaw.polyEval (Tpoly V p) hn
  have hH := (PolyRaw.polyEval (Hpoly V p) hn).congr (fun x => H_eq V p (n x))
  have hcomp : PolyRaw (fun x => complements (raw (n x) (p.eval (n x)))) := by
    have h := (range_eval (D p)).congr (fun x => congrArg List.range (D_eq p x.length))
    exact PolyRaw.listMap (f := fun _ j => (j, j)) h (PolyRaw.snd.pair PolyRaw.snd)
  apply hcomp.append
  exact gridCode_raw E _ _ _ hH (PolyRaw.polyEval (Wpoly V E p) hn) hT (Wpoly V E p) (Tpoly V p)
    (fun x => TM2Composition.eval_mono _ (PolyRaw.length_le_encode_list x))
    (fun x => TM2Composition.eval_mono _ (PolyRaw.length_le_encode_list x))
    (fun x => (W_eq V E p _).trans (congrArg (· * stride E) (H_eq V p _)))
    (fun _ => deep V _ _) _ hB _ _
    (fun hu hz => initial_raw V E (hu.comp hn) (hu.comp hm) hz)
    (fun hu hb => const_raw (hu.comp hn) (hu.comp hm) hb)

end Compiler

end

section

open Nand Simulation Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open MetaMathlibExt Cslib.Complexity.PolynomialEncoding
namespace Compiler
variable {R : List Bool × List Bool → Bool} (V : Ver R) (E :
    Cslib.Complexity.CookLevin.Situation.Enc V.tm) (p : Polynomial ℕ)

/-- The circuit runs the verifier for its polynomial time bound plus one idle step. -/
theorem time_eq (n : ℕ) : (Tpoly V p).eval n = V.time.eval (raw n (p.eval n)) + 1 := by
  simp [Tpoly, D_eq]

/-- The ancilla budget equals the number of input, separator and coin wires plus the number of
NAND instructions. -/
theorem anc_eq (n : ℕ) : (ancillas V E p).eval n = raw n (p.eval n) +
    (tape V E n (p.eval n) ((Tpoly V p).eval n)).length := by
  rw [tape_length]
  simp [ancillas, D_eq, W_eq, H_eq]; omega

/-- After at least one time step, the output field lies in the last time layer. -/
theorem last_formula (n m t : ℕ) : lastAddr V E n m (t + 1) = 2 * raw n m +
    t * ((high V (raw n m) (t + 1) * stride E) * (rowFormula E).size) +
      (acceptCol V E + 1) * (rowFormula E).size - 1 := rfl

/-- There is a polynomial-time TM2 generator for the serialized list of preparation, simulation
and readout gates. -/
theorem gates_poly : MetaMathlibExt.ComplexityTheory.IsPolyTime (gates V E p) := by
  apply PolyRaw.isPolyTime
  let n := List.length (α := Bool)
  have hn : PolyRaw n := PolyRaw.length
  have hm := PolyRaw.polyEval p hn
  have hd := (hn.natAdd (PolyRaw.const 1)).natAdd hm
  have ht := PolyRaw.polyEval V.time hd
  have hW := PolyRaw.polyEval (Wpoly V E p) hn
  have rowSize := hW.natMul (PolyRaw.const (rowFormula E).size)
  have lastBase := ((PolyRaw.const 2).natMul hd).natAdd (ht.natMul rowSize)
  have endOffset := PolyRaw.const (α := List Bool) ((acceptCol V E + 1) * (rowFormula E).size)
  have addr := (lastBase.natAdd endOffset).natSub (PolyRaw.const 1)
  have haddr : PolyRaw (fun x : List Bool => lastAddr V E x.length (p.eval x.length)
      ((Tpoly V p).eval x.length)) := by
    refine addr.congr (fun x => ?_)
    simp only [n, time_eq, last_formula, W_eq, H_eq, raw]
  have hp : PolyRaw (fun x : List Bool => prepare (x.length + 1) 0 (p.eval x.length)) :=
    PolyRaw.listMap (f := fun (x : List Bool) (i : ℕ) => embeddedGate vGate (x.length + 1 + i) 0)
        (range_eval p)
      (embedded_raw _ (((PolyRaw.fst.comp hn).natAdd (PolyRaw.const 1)).natAdd PolyRaw.snd)
          (PolyRaw.const 0))
  have zero := PolyRaw.const (α := List Bool) (0 : ℕ)
  have forward := controlled_raw xGate haddr zero
  have backward := controlled_raw xGate zero haddr
  have swap := forward.cons (backward.cons forward.singleton)
  exact hp.append ((emit_raw hd (tape_raw V E p)).append swap)

end Compiler

end

section

open Simulation Nand Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open Turing Cslib.Complexity.CookLevin.Situation
namespace Compiler
variable {R : List Bool × List Bool → Bool} (V : Ver R) (E : Enc V.tm) (p : Polynomial ℕ)

/-- The final verdict wire is distinct from zero and lies inside the allocated register. -/
theorem last_bounds (n : ℕ) (he : EncAccept V E) :
    let m := p.eval n
    let T := (Tpoly V p).eval n
    let q := lastAddr V E n m T
    0 < q ∧ q < n + (ancillas V E p).eval n := by
  dsimp only
  let m := p.eval n
  let T := (Tpoly V p).eval n
  let d := raw n m
  let G := machineGrid V E n m T
  have hh := G.addr_lt (fun j _ => initial_lt V E n m j) T (acceptCol V E) (acceptCol_lt V E he n
      m T)
  change lastAddr V E n m T < 2 * d + T * ((high V d T * stride E) * (rowFormula E).size) at hh
  have hd : 0 < d := by unfold d raw; omega
  constructor
  · rw [time_eq, last_formula]; change 0 < 2 * d + _ + _ - 1; omega
  · rw [anc_eq, tape_length]
    change lastAddr V E n m T < n + (d + (d + T * ((high V d T * stride E) * (rowFormula E).size)))
    omega

/-- Every generated gate is well-formed and the number of gates is polynomial in the input length.
-/
theorem gate_checks (he : EncAccept V E) (x : List Bool) :
    (∀ g ∈ gates V E p x, QGateWellFormed (x.length + (ancillas V E p).eval x.length) g) ∧
    (gates V E p x).length ≤ (p + 6 * ancillas V E p + 3).eval x.length := by
  let n := x.length
  let m := p.eval n
  let t := (Tpoly V p).eval n
  let d := raw n m
  let N := n + (ancillas V E p).eval n
  let l := tape V E n m t
  have heq : (ancillas V E p).eval n = d + l.length := anc_eq ..
  have hw : d + l.length ≤ N := by unfold N; omega
  have hd : n + 1 + m ≤ N := by change d ≤ N; omega
  have ⟨len, wf, _⟩ := emit_correct d N l (tape_valid V E n m t) hw
  obtain ⟨hq, hqN⟩ := last_bounds V E p n he
  constructor
  · intro g hg
    change g ∈ prepare (n + 1) 0 m ++ (emit d l ++ readout (lastAddr V E n m t)) at hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have hj' := List.mem_range.mp hj
      change j < m at hj'
      apply embeddedGate_wellFormed _ vGate_unitary
      · omega
      · change n + 1 + j < N; omega
      · change 0 < N; omega
    · exact (List.mem_append.mp h).elim (wf g) (readout_valid hq hqN g)
  · simp only [gates, List.length_append, prepare, List.length_map, List.length_range, readout,
      List.length_cons, List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat]
    change m + ((emit d l).length + 3) ≤ m + 6 * (ancillas V E p).eval n + 3
    omega

end Compiler

end

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP
