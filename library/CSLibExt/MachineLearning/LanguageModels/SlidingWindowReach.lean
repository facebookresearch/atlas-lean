/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Logic.Function.Iterate

/-!
# How far back a stack of sliding-window attention layers can look

In sliding-window attention with a window of $w$ tokens, position $i$ of a layer reads positions
$\max(0, i - w), \dots, i$ of the layer below. After $L$ layers, the output at position $i$ can
depend on positions $\max(0, i - Lw), \dots, i$ of the input, no more and no fewer, so that the
first token can reach position $i$ if and only if $i \le Lw$. Dependence is meant as a relation
between positions: a network may ignore some of the positions that it reads.

* `reach`: the positions that a set of positions reads in the layer below, where position $i$ reads
  the positions $\max(0, i - w), \dots, i$.
* `reach_iterate`: after $L$ layers, position $i$ can depend on positions
  $\max(0, i - Lw), \dots, i$, no more and no fewer.
* `zero_mem_reach_iterate_iff`: the first token can reach position $i$ after $L$ layers if and only
  if $i \le Lw$.

**Reading.** With a window of $4096$ and $32$ layers, the output at position $200000$ can depend on
the positions $68928, \dots, 200000$: the $131072$ positions before it and the position itself
(test).

## References

* I. Beltagy, M. E. Peters and A. Cohan, *Longformer: The Long-Document Transformer*, preprint,
  2020.
* A. Q. Jiang et al., *Mistral 7B*, preprint, 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.SlidingWindow

open Finset

/-- **The positions that a set of positions reads in the layer below.** For a window $w$, position
$i$ of a layer reads the positions $\max(0, i - w), \dots, i$ of the layer below. For a finite set
$S$ of positions, numbered from $0$, the reach of $S$ is the set of the positions read by the
positions of $S$, with Lean's truncated subtraction of natural numbers.

Source: introduced here, as notation, for the sliding-window attention of I. Beltagy, M. E. Peters
and A. Cohan, *Longformer: The Long-Document Transformer*, preprint, 2020, in substance. -/
def reach (w : ℕ) (S : Finset ℕ) : Finset ℕ := S.biUnion fun i => Icc (i - w) i

/-- **Through $L$ layers, position $i$ reads exactly the positions $\max(0, i - Lw), \dots, i$.**
For a window $w$, a number $L$ of layers and a position $i$, the reach of $\{i\}$ iterated $L$ times
is the set of the positions $\max(0, i - Lw), \dots, i$.

Source: derived here; the reach $Lw$ is that of I. Beltagy, M. E. Peters and A. Cohan, *Longformer:
The Long-Document Transformer*, preprint, 2020 and of A. Q. Jiang et al., *Mistral 7B*, preprint,
2023, in substance. -/
theorem reach_iterate (w L i : ℕ) : (reach w)^[L] {i} = Icc (i - L * w) i := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply', ih]
    ext j
    simp only [reach, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, hj1, hj2⟩
      constructor <;> [skip; omega]
      rw [Nat.succ_mul]; omega
    · rintro ⟨hj1, hj2⟩
      refine ⟨min i (j + w), ⟨?_, min_le_left _ _⟩, ?_, ?_⟩
      · rw [Nat.succ_mul] at hj1; omega
      · omega
      · omega

/-- **The first token can reach position $i$ after $L$ layers if and only if $i \le Lw$.** For a
window $w$, a number $L$ of layers and a position $i$, position $0$ is in the reach of $\{i\}$
iterated $L$ times if and only if $i \le Lw$.

Source: derived here. -/
theorem zero_mem_reach_iterate_iff (w L i : ℕ) : 0 ∈ (reach w)^[L] {i} ↔ i ≤ L * w := by
  rw [reach_iterate, mem_Icc]
  omega

end Cslib.MachineLearning.LanguageModels.SlidingWindow
