/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.GlobalLocalDecoderAmplification
import CSLibExt.Coding.HadamardLocalDecoder
import Mathlib.Data.Fin.VecNotation

/-!
# Simultaneous Hadamard recovery and a nonbinary plurality

On a Hadamard word within relative distance $1/6$, two local queries recover any specified
message bit on at least two thirds of the seeds. Amplification gives a single shared tuple that
recovers every message bit simultaneously with probability at least two thirds.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

open MathlibExt.Combinatorics.Coding.GlobalLocalDecoderAmplification Cslib.CodingTheory Finset

namespace GlobalLocalDecoderAmplificationTest

private abbrev F := ZMod 2
private abbrev Seed (m : ℕ) := Fin m → F

-- The one-shot premise follows from the established two-query decoder's corruption count.
example {m : ℕ} [Nonempty (Fin m)] (a : Fin m → F) (w : Seed m → F)
    (h : 6 * hammingDist w (Hadamard.encode a) ≤ Fintype.card (Seed m)) :
    let t := 12 * Nat.clog 2 (3 * Fintype.card (Fin m))
    2 * Fintype.card (Fin t → Seed m) ≤
      3 * #{U : Fin t → Seed m | (fun i ↦ plurality (Hadamard.localDecode w i ∘ U)) = a} := by
  have hs (i : Fin m) : 2 * Fintype.card (Seed m) ≤
      3 * #{u | Hadamard.localDecode w i u = a i} := by
    have hb := Hadamard.card_localDecode_ne_le a w i
    have ht := univ.card_filter_add_card_filter_not (fun u ↦ Hadamard.localDecode w i u = a i)
    rw [card_univ] at ht
    have arith {N e good bad : ℕ} (h₁ : 6 * e ≤ N) (h₂ : bad ≤ 2 * e)
        (h₃ : good + bad = N) : 2 * N ≤ 3 * good := by omega
    exact arith h hb ht
  exact whole_table_success a (Hadamard.localDecode w) hs

-- Ternary votes 2,1,2,0: the winner has exactly half the votes, not a strict majority.
private def votes : Fin 4 → Fin 3 := ![2, 1, 2, 0]

example : plurality votes = 2 := by
  have h := votes_le votes 2
  have hu : ∀ a : Fin 3, #{j | votes j = 2} ≤ #{j | votes j = a} → a = 2 := by decide
  exact hu _ h

-- With one corrupt coordinate in the length-16 all-zero word, individual local failures really
-- occur, even though the corruption budget for simultaneous recovery is satisfied.
private def corrupt (y : Seed 4) : F := if y = 0 then 1 else 0

example : hammingDist corrupt (fun _ ↦ (0 : F)) = 1 ∧
    #{u | Hadamard.localDecode corrupt 0 u ≠ 0} = 2 := by decide +kernel

end GlobalLocalDecoderAmplificationTest
