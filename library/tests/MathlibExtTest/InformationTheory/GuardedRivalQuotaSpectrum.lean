/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GuardedRivalQuotaSpectrum
import Mathlib.Tactic

/-! # Full quota spectrum for guarded word confusions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science 7 (2012), nos. 1–3, 1–336, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. The spacing and quota restrictions on the two error sets are local. -/

namespace GuardedRivalQuotaSpectrumTest
open MathlibExt.InformationTheory.GuardedRivalQuotaSpectrum Finset

example : ¬ ∃ c, safe (fun _ : Fin 1 ↦ 3) (fun _ a ↦ a) 2 c := by
  rintro ⟨c,h⟩
  have h01 := h 0 0 0 1 (by decide) (by decide) (Or.inr (by decide))
  have h12 := h 0 0 1 2 (by decide) (by decide) (Or.inr (by decide))
  have h02 := h 0 0 0 2 (by decide) (by decide) (Or.inr (by decide))
  cases x : c 0 0 <;> cases y : c 0 1 <;> cases z : c 0 2 <;> simp_all

end GuardedRivalQuotaSpectrumTest
