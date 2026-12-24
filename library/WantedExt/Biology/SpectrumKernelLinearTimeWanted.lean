/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.StringKernels.SpectrumWeightedDegree
public import CSLibExt.Computability.Machines.RealExpRAM

/-!
# Linear-time evaluation of the spectrum kernel

This module states, as a wanted result, that the `ℓ`-spectrum kernel, a sum over the `|Σ|^ℓ`
words of length `ℓ`, can be evaluated in time linear in the lengths of the two sequences. Time is
measured in the unit-cost real RAM `Cslib.Computability.RealExpRAM`, on the instance laid out by
`spectrumInput`.

## References

* [A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf and G. Rätsch, *Support vector machines
  and kernels for computational biology* (the section on kernels describing ℓ-mer content, the
  text after Eq. (11))][benhur2008support]
-/

public section

namespace WantedExt.Biology.SpectrumKernelLinearTimeWanted

open Cslib.Computability
open Cslib.Bioinformatics.StringKernels

universe u

/-- **Linear-time evaluation of the spectrum kernel.** There are a program for the unit-cost real
RAM and a constant $C$ with the following property. The machine's words hold real numbers, and
each instruction costs one step: loading a natural number, reading or writing the word whose
address, a natural number, is held in another word, adding, subtracting, multiplying or dividing
two words, the exponential of a word, comparing two words to choose the next instruction, and
halting. Let $\Sigma$ be a finite alphabet whose $q$ letters are numbered $0, \dots, q - 1$, let
$\ell$ be a length, and let $x, x'$ be sequences over $\Sigma$. Started at its first instruction
on the memory whose words $0, 1, 2, 3$ hold $\ell$, $|x|$, $|x'|$ and $q$, whose next $|x|$ words
and then $|x'|$ words hold the numbers of the letters of $x$ and of $x'$, and whose other words
hold $0$, the program halts within $C (|x| + |x'| + 1)$ steps with the $\ell$-spectrum kernel
$k^{\mathrm{spec}}_\ell(x, x') = \sum_{s \in \Sigma^\ell} \Phi_\ell(x)_s \, \Phi_\ell(x')_s$ in
word $0$, where $\Phi_\ell(x)_s$ is the number of occurrences of the word $s$ of length $\ell$ in
$x$ (for $\ell = 0$ the empty word occurs $|x| + 1$ times). The bound depends neither on $\ell$
nor on $q$, although the sum ranges over the $q^\ell$ words of length $\ell$. Steps count
operations on real numbers, not bit operations.

Source: [A. Ben-Hur, C. S. Ong, S. Sonnenburg, B. Schölkopf and G. Rätsch, *Support vector
machines and kernels for computational biology* (the section on kernels describing ℓ-mer content,
the text after Eq. (11))][benhur2008support], which states that, since only the words
occurring in the sequences contribute, the kernel can be computed in time linear in the sequence
lengths rather than in $|\Sigma|^\ell$, and refers to further work for the algorithms. -/
theorem_wanted spectrumKernel_linear_time :
    ∃ (code : List RealExpRAM.Instruction) (C : ℕ),
      ∀ (α : Type u) [Fintype α] [DecidableEq α] (e : α ≃ Fin (Fintype.card α)) (ℓ : ℕ)
        (x x' : List α), ∃ mem,
          RealExpRAM.run code (C * (x.length + x'.length + 1)) 0 (spectrumInput e ℓ x x') =
            some mem ∧ mem 0 = spectrumKernel ℓ x x'

end WantedExt.Biology.SpectrumKernelLinearTimeWanted
