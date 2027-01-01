/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.TagSystem
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import MathlibExt.Computability.TuringMachine.HalfTapeValue

/-!
# Emulating single-tape Turing machines by tag systems

The target concerns machines with a positive finite number of states and a positive finite
alphabet, with zero as blank and only finitely many nonblank cells. It asks for deletion number
equal to the alphabet size and, for binary machines, ten tag symbols per state.
-/

open Turing StateTransition

namespace Cslib.TagSystem

/-- **Tag systems emulate Turing machines.** Let `m` and `p` be positive. For every deterministic
single-tape machine `M` with `m` states and digits `0` through `p - 1` (blank `0`), there is a
finite tag system with deletion number `p`. For each state `i` it has two tally symbols $L_i$
and $R_i$ (indices `0` and `1`) and `k` auxiliary symbols. For `p = 2` there are exactly ten
symbols per state, with auxiliaries $L_{i0},L_{i1},R_{i0},R_{i1},R_{i*},H_i,H_{i0},H_{i1}$.

On a tape with only finitely many nonzero cells, let `L` and `R` be the base-`p` values strictly
to the left and right of the head, with the nearest digit least significant. For `p = 1` both
values are zero. The tag word is computed from the state `q`, scanned digit and these two values,
and distinguishes all configurations. For fixed positive integers `a` and `b` it contains `a * L`
copies of $L_q$ and `b * R` copies of $R_q$, and no such tallies for other states.

Each `TM0` step takes a positive finite number of tag steps between the corresponding words.
A write changes neither half-tape. A move pops the incoming digit by division with remainder
by `p` and pushes the old digit onto the opposite half by multiplying by `p` and adding that
digit. Starting from any configuration, the machine halts if and only if the tag run from its
word eventually has fewer than `p` symbols.

Source: ATLAS, *Tag systems emulate Turing machines*, opening statement, crediting M. Cook,
*Universality in elementary cellular automata*, Complex Systems 15(1):1–40, 2004, §2.1,
footnotes 3 and 4 and note 12 (not read; unverified). -/
public theorem_wanted exists_emulation_tm0 {m p : ℕ} [hm : NeZero m] [hp : NeZero p]
    (M : TM0.Machine (Fin p) (Fin m)) :
    ∃ (k : ℕ) (T : TagSystem (Fin m × Fin (k + 2)))
      (encode : Fin m × Fin p × ℕ × ℕ → List (Fin m × Fin (k + 2))) (a b : ℕ),
      (p = 2 → k = 8) ∧ T.deletion = p ∧ Computable encode ∧ 0 < a ∧ 0 < b ∧
      let word := fun c : TM0.Cfg (Fin p) (Fin m) ↦
        encode (c.q, c.Tape.head, c.Tape.left.radixValue, c.Tape.right.radixValue)
      Function.Injective word ∧
      (∀ c i, (word c).count (i, 0) = (if i = c.q then a * c.Tape.left.radixValue else 0) ∧
        (word c).count (i, 1) = (if i = c.q then b * c.Tape.right.radixValue else 0)) ∧
      (∀ c c', TM0.step M c = some c' → Reaches₁ T.step (word c) (word c')) ∧
      ∀ c, (eval (TM0.step M) c).Dom ↔ (eval T.step (word c)).Dom

end Cslib.TagSystem
