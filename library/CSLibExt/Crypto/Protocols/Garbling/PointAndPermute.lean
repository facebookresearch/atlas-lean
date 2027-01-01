/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.ProjectiveGarbling

/-!
# Point-and-permute garbling with a pseudorandom pad

`pointAndPermute` instantiates the four-row point-and-permute tables of
`Cslib.Crypto.ProjectiveGarbling` (`garbleGate`, `evalGate`) with labels in `{0,1}^k`, one colour
bit per label, and a row pad computed from a function `F`. `padCipher F t` is the `RowCipher`
for one tweak `t = (g, α, β)`: it masks a label and its colour with `F(A, t) ⊕ F(B, t)`.
`RowCipher` takes no tweak, so each of the four rows of a gate uses the cipher for its own tweak,
and the public gate stores its index `g`, which the evaluator reads to recompute the pad of the
selected row. Gates are numbered from `0` in the circuit's topological order.

## References

* [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*
  (§5, Garble1 and the dual-key cipher from a PRF)][bellare2012foundations-ccs]
* [D. Evans, V. Kolesnikov and M. Rosulek, *A Pragmatic Introduction to Secure Multi-Party
  Computation* (§3.1.1)][evans2018pragmatic]
-/

@[expose] public section

namespace Cslib.Crypto.ProjectiveGarbling

open Cslib.Circuits

namespace PointAndPermute

variable {k n m : ℕ}

-- The `k + 1` bits of a label `W` followed by its colour.
@[nolint docBlame]
def tokenBits (z : (Fin k → Bool) × Bool) : Fin (k + 1) → Bool := Fin.snoc z.1 z.2

-- The label and colour of `k + 1` bits, the colour being the last bit.
@[nolint docBlame]
def ofTokenBits (s : Fin (k + 1) → Bool) : (Fin k → Bool) × Bool := (Fin.init s, s (Fin.last k))

theorem ofTokenBits_tokenBits (z : (Fin k → Bool) × Bool) : ofTokenBits (tokenBits z) = z := by
  simp [ofTokenBits, tokenBits]

-- The row cipher for one tweak: a label and its colour are masked by the exclusive or of
-- `F(A, t)` and `F(B, t)`, and unmasked the same way.
@[nolint docBlame]
def padCipher (F : (Fin k → Bool) → ℕ × Bool × Bool → Fin (k + 1) → Bool) (t : ℕ × Bool × Bool) :
    RowCipher (Fin k → Bool) (Fin (k + 1) → Bool) where
  enc A B z := fun i => F A t i ^^ F B t i ^^ tokenBits z i
  dec A B c := ofTokenBits fun i => F A t i ^^ F B t i ^^ c i
  dec_enc A B z := by
    rw [← ofTokenBits_tokenBits z]
    congr 1
    funext i
    simp only [ofTokenBits_tokenBits]
    cases F A t i <;> cases F B t i <;> simp

variable (F : (Fin k → Bool) → ℕ × Bool × Bool → Fin (k + 1) → Bool)

-- Gate `g`: row `(α, β)` is the row `(α, β)` of `garbleGate` under the cipher for the tweak
-- `(g, α, β)`.
@[nolint docBlame]
def garbleGate (g : ℕ) (f : Bool → Bool → Bool) (u v w : WireCoins (Fin k → Bool)) :
    ℕ × Table (Fin (k + 1) → Bool) :=
  (g, ⟨(ProjectiveGarbling.garbleGate (padCipher F (g, false, false)) f u v w).row00,
    (ProjectiveGarbling.garbleGate (padCipher F (g, false, true)) f u v w).row01,
    (ProjectiveGarbling.garbleGate (padCipher F (g, true, false)) f u v w).row10,
    (ProjectiveGarbling.garbleGate (padCipher F (g, true, true)) f u v w).row11⟩)

-- Evaluate gate `g` with `evalGate` under the cipher for the tweak made of `g` and the colours
-- of the two active labels.
@[nolint docBlame]
def evalGate :
    Interpretation (binaryBasis (ℕ × Table (Fin (k + 1) → Bool))) ((Fin k → Bool) × Bool) :=
  fun gt x => ProjectiveGarbling.evalGate (padCipher F (gt.1, (x 0).2, (x 1).2)).dec gt.2 x

theorem evalGate_garbleGate (g : ℕ) (f : Bool → Bool → Bool) (u v w : WireCoins (Fin k → Bool))
    (x : Fin 2 → (Fin k → Bool) × Bool) (a b : Bool) (ha : x 0 = u.label a)
    (hb : x 1 = v.label b) :
    evalGate F (garbleGate F g f u v w) x = w.label (f a b) := by
  simp only [evalGate, garbleGate, ProjectiveGarbling.evalGate, ProjectiveGarbling.garbleGate,
    ha, hb, WireCoins.label]
  obtain ⟨ku, ru⟩ := u
  obtain ⟨kv, rv⟩ := v
  cases ru <;> cases rv <;> cases a <;> cases b <;> exact (padCipher F _).dec_enc ..

-- Garble each line of a binary straight-line program with its own index as the gate number,
-- keeping its predecessor wires.
@[nolint docBlame]
def garbleProgram (si : Fin n → WireCoins (Fin k → Bool)) : {g : ℕ} →
    Program (binaryBasis (Bool → Bool → Bool)) n g → (Fin g → WireCoins (Fin k → Bool)) →
    Program (binaryBasis (ℕ × Table (Fin (k + 1) → Bool))) n g
  | _, .empty, _ => .empty
  | g + 1, .gate p line, sg =>
    let prior := fun i : Fin g => sg i.castSucc
    let wires := Wire.elim si prior
    (garbleProgram si p prior).gate
      ⟨garbleGate F g line.op (wires (line.wires 0)) (wires (line.wires 1)) (sg (Fin.last g)),
       line.wires⟩

theorem trace_garbleProgram {g : ℕ} (p : Program (binaryBasis (Bool → Bool → Bool)) n g)
    (si : Fin n → WireCoins (Fin k → Bool)) (sg : Fin g → WireCoins (Fin k → Bool))
    (x : Fin n → Bool) (w : Wire n g) :
    (garbleProgram F si p sg).trace (evalGate F) (select (fun i => (si i).label) x) w =
      (Wire.elim si sg w).label (p.trace clearEval x w) := by
  induction p with
  | empty => cases w with
    | input i => rfl
    | gate i => exact Fin.elim0 i
  | @gate g p line ih =>
    cases w with
    | input i => rfl
    | gate i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [garbleProgram, Program.trace, Wire.elim, Program.eval_gate_last]
        apply evalGate_garbleGate
        · exact ih _ (line.wires 0)
        · exact ih _ (line.wires 1)
      · simp only [garbleProgram, Program.trace, Wire.elim, Program.eval_gate_castSucc]
        exact ih _ (.gate j)

-- The garbling for fixed coins: the garbled program with the clear circuit's output wires, the
-- two labels of each input wire, and the permute bit of each designated output wire.
@[nolint docBlame]
def fromCoins (c : Circuit (binaryBasis (Bool → Bool → Bool)) n m)
    (coins : (Fin n → WireCoins (Fin k → Bool)) × (Fin c.size → WireCoins (Fin k → Bool))) :
    Garbling n (Circuit (binaryBasis (ℕ × Table (Fin (k + 1) → Bool))) n m)
      ((Fin k → Bool) × Bool) (Fin m → Bool) where
  circuit := ⟨garbleProgram F coins.1 c.program coins.2, c.outputs⟩
  labels i := (coins.1 i).label
  decoder j := (Wire.elim coins.1 coins.2 (c.outputs j)).2

end PointAndPermute

/-- **Point-and-permute garbling.** Let `F` map a label `W ∈ {0,1}^k` and a tweak `(g, α, β)`,
a gate number and two bits, to `k + 1` bits. To garble a circuit of binary Boolean gates, give
each wire `i` two uniformly random labels `W_i^0, W_i^1 ∈ {0,1}^k` and a uniformly random permute
bit `π_i`, all independent; the label `W_i^v` carries the colour `v ⊕ π_i`. Number the gates
`0, 1, …` in the circuit's topological order. For gate `g` with function `G`, input wires `a`, `b`
and output wire `c`, the garbled table has four rows indexed by colours `(α, β)`: with
`v_a = α ⊕ π_a` and `v_b = β ⊕ π_b`, row `(α, β)` is
`F(W_a^{v_a}, (g, α, β)) ⊕ F(W_b^{v_b}, (g, α, β)) ⊕ (W_c^{G(v_a, v_b)} ‖ (G(v_a, v_b) ⊕ π_c))`.
The garbled circuit is the tables, each with its gate number, and the wiring. Encoding an input
selects, on each input wire, the label of its bit with that label's colour. The evaluator holding
one label and colour per wire decrypts, at each gate in order, the row given by the colours of
its two input labels, by the exclusive or of the same two values of `F`, and reads the output
label and its colour. The decoding information is the permute bits of the output wires, and the
decoded output bit is the colour of the output label exclusive-or the permute bit.

Source: [M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*
(§5, Fig. 5, p. 791, and the dual-key cipher from a PRF, p. 792)][bellare2012foundations-ccs]:
Garble1 with the dual-key cipher `E^T_{A,B}(P) = F_{A[1:k−1]}(T) ⊕ F_{B[1:k−1]}(T) ⊕ P` and the
tweak `T = g ‖ a ‖ b` has these rows; there a token has `k` bits, a label of `k − 1` bits followed
by its colour, so `F` is keyed by the label. There gate `g` is numbered by its output wire, the
output wires' permute bits are `0` and the decoding information is empty; the numbering from `0`
and the decoding by the permute bits are introduced here.
[D. Evans, V. Kolesnikov and M. Rosulek, *A Pragmatic Introduction to Secure Multi-Party
Computation* (§3.1.1)][evans2018pragmatic] credit the colour pointers, point-and-permute, to
Beaver, Micali and Rogaway (STOC 1990). -/
noncomputable def pointAndPermute (k : ℕ)
    (F : (Fin k → Bool) → ℕ × Bool × Bool → Fin (k + 1) → Bool) (n m : ℕ) :
    Scheme n m (Circuit (binaryBasis (Bool → Bool → Bool)) n m)
      (Circuit (binaryBasis (ℕ × Table (Fin (k + 1) → Bool))) n m) ((Fin k → Bool) × Bool)
      (Fin m → (Fin k → Bool) × Bool) (Fin m → Bool) where
  garble c := (Cslib.Probability.PMF.uniformOfFintype _).map (PointAndPermute.fromCoins F c)
  eval c := c.eval (PointAndPermute.evalGate F)
  decode d y j := (y j).2 ^^ d j

end Cslib.Crypto.ProjectiveGarbling
