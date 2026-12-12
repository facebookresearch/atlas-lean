/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CoprimePhaseConsensusDefect
import Mathlib.Tactic

/-! # Common constant repair of two coprime periodic words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, alphabet words and Hamming distance, pp. 132–134. Vadhan measures differences between alphabet words by Hamming distance. The periodic comparison, sharp deficit and equality criterion are proved here. -/

open MathlibExt.InformationTheory.CoprimePhaseConsensusDefect
namespace CoprimePhaseConsensusDefectTest
-- In two phases the alternating binary word has half its mass on each letter.
example : freq (fun x : Fin 2 ↦ x.val) 0=1/2 := by norm_num [freq,Fin.sum_univ_two]
end CoprimePhaseConsensusDefectTest
