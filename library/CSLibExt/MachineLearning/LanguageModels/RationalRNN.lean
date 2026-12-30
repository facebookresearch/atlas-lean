/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DepthSeparationConstruction

/-!
# Rational single-layer recurrent neural networks

A single-layer recurrent neural network over an input alphabet $\Sigma$ with hidden neurons $N$
is given by rational data (`Cslib.MachineLearning.LanguageModels.RationalRNN`). On a word
$s = s_1 \cdots s_m$, padded with the boundary symbol $\dashv$ as $s_0 = s_{m+1} = \dashv$
(`Cslib.MachineLearning.LanguageModels.paddedSymbol`), its hidden states follow the recursion
$h_{s,t} = \rho(W h_{s,t-1} + b_{s_t})$ from $h_{s,-1} = h_{-1}$
(`Cslib.MachineLearning.LanguageModels.RationalRNN.hiddenState`), with the activation $\rho$
acting on each coordinate: the rectified linear unit in a ReLU network
(`Cslib.MachineLearning.LanguageModels.RationalRNN.reluHiddenState`) and
$\min(1, \max(0, x))$ in the saturated linear variant
(`Cslib.MachineLearning.LanguageModels.saturatedLinear`,
`Cslib.MachineLearning.LanguageModels.RationalRNN.saturatedHiddenState`).

## References

* [Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent Neural
  Networks as Weighted Language Recognizers* (NAACL-HLT 2018, vol. 1, §2, opening conventions and
  Definitions 1 and 2, p. 2262 (data and recurrence); §3, p. 2265 (saturation); §4, before
  Theorem 10, p. 2267 (binary storage); §6, proof of Theorem 13, p. 2269 (zero
  neurons))][chen2018recurrent] (not read; unverified).
* [Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent Neural
  Networks as Weighted Language Recognizers* (arXiv:1711.05408v2, 2018, §2, Definitions 1 and 2
  (same data and recurrence))][chen2018recurrentv2] (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels

open Matrix

variable {α N : Type*}

/-- **Rational single-layer recurrent neural network.** A single-layer recurrent neural network
has an input alphabet $\Sigma$ and a set $N$ of hidden neurons. Write $A = \Sigma \cup \{\dashv\}$,
where $\dashv$ is a new boundary symbol. The network description lists these sets and the
following rational data: an initial state $h_{-1} \in \mathbb{Q}^N$, a transition matrix
$W \in \mathbb{Q}^{N \times N}$ and one bias $b_a \in \mathbb{Q}^N$ for each $a \in A$, an output
matrix $E \in \mathbb{Q}^{A \times N}$ and a bias $d \in \mathbb{Q}^A$. The parameters are exact
rationals, and both $\Sigma$ and $N$ may be empty.

Here $A$ is $\Sigma$ with one extra element standing for $\dashv$; this encoding is introduced
here. The network description stores the tables in binary, with integer numerators and positive
denominators; that storage is a size convention and is not modelled here. Allowing infinite
$\Sigma$ and $N$ is introduced here; the finite ones are the intended ones.

Source: [Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent
Neural Networks as Weighted Language Recognizers* (NAACL-HLT 2018, vol. 1, §2, opening conventions
and Definitions 1 and 2, p. 2262 (data and recurrence); §3, p. 2265 (saturation); §4, before
Theorem 10, p. 2267 (binary storage); §6, proof of Theorem 13, p. 2269 (zero
neurons))][chen2018recurrent] (not read; unverified); [Yining Chen, Sorcha Gilroy, Andreas
Maletti, Jonathan May and Kevin Knight, *Recurrent Neural Networks as Weighted Language
Recognizers* (arXiv:1711.05408v2, 2018, §2, Definitions 1 and 2 (same data and
recurrence))][chen2018recurrentv2] (not read; unverified). -/
structure RationalRNN (α N : Type*) where
  /-- The initial state $h_{-1}$. -/
  init : N → ℚ
  /-- The transition matrix $W$. -/
  W : Matrix N N ℚ
  /-- The bias $b_a$ of each symbol $a \in A$, with `none` for $\dashv$. -/
  bias : Option α → N → ℚ
  /-- The output matrix $E$. -/
  E : Matrix (Option α) N ℚ
  /-- The output bias $d$. -/
  d : Option α → ℚ

/-- **Boundary-padded word.** For a word $s = s_1 \cdots s_m$ over $\Sigma$ and a natural number
$t$, the symbol $s_t$ of $A = \Sigma \cup \{\dashv\}$, where $s_0 = s_{m+1} = \dashv$ and, for
$1 \le t \le m$, $s_t$ is the $t$-th letter of $s$.

Positions $t > m + 1$ also give $\dashv$ and are not used; this convention is introduced here.

Source: [Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent
Neural Networks as Weighted Language Recognizers* (NAACL-HLT 2018, vol. 1, §2, opening conventions
and Definitions 1 and 2, p. 2262 (data and recurrence); §3, p. 2265 (saturation); §4, before
Theorem 10, p. 2267 (binary storage); §6, proof of Theorem 13, p. 2269 (zero
neurons))][chen2018recurrent] (not read; unverified); [Yining Chen, Sorcha Gilroy, Andreas
Maletti, Jonathan May and Kevin Knight, *Recurrent Neural Networks as Weighted Language
Recognizers* (arXiv:1711.05408v2, 2018, §2, Definitions 1 and 2 (same data and
recurrence))][chen2018recurrentv2] (not read; unverified). -/
def paddedSymbol (s : List α) (t : ℕ) : Option α :=
  if t = 0 then none else s[t - 1]?

/-- **Hidden states of a single-layer recurrent neural network.** Let
$\rho : \mathbb{R} \to \mathbb{R}$ be an activation, applied to each coordinate. For a word
$s = s_1 \cdots s_m$ over $\Sigma$, padded with the boundary symbol as $s_0 = s_{m+1} = \dashv$,
the hidden states start at $h_{s,-1} = h_{-1}$ and satisfy $h_{s,t} = \rho(W h_{s,t-1} + b_{s_t})$
for $0 \le t \le m$.

The state with index $t + 1$ is $h_{s,t}$ and the one with index $0$ is $h_{s,-1}$; the states are
computed in $\mathbb{R}$ from the rational data, and indices after $m + 1$ continue the recursion
with $\dashv$ and are not used. This indexing and the computation in $\mathbb{R}$ are introduced
here.

Source: [Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent
Neural Networks as Weighted Language Recognizers* (NAACL-HLT 2018, vol. 1, §2, opening conventions
and Definitions 1 and 2, p. 2262 (data and recurrence); §3, p. 2265 (saturation); §4, before
Theorem 10, p. 2267 (binary storage); §6, proof of Theorem 13, p. 2269 (zero
neurons))][chen2018recurrent] (not read; unverified); [Yining Chen, Sorcha Gilroy, Andreas
Maletti, Jonathan May and Kevin Knight, *Recurrent Neural Networks as Weighted Language
Recognizers* (arXiv:1711.05408v2, 2018, §2, Definitions 1 and 2 (same data and
recurrence))][chen2018recurrentv2] (not read; unverified). -/
noncomputable def RationalRNN.hiddenState [Fintype N] (R : RationalRNN α N) (ρ : ℝ → ℝ)
    (s : List α) : ℕ → N → ℝ
  | 0 => fun i => (R.init i : ℝ)
  | t + 1 => fun i =>
      ρ ((R.W.map ((↑) : ℚ → ℝ) *ᵥ R.hiddenState ρ s t) i + (R.bias (paddedSymbol s t) i : ℝ))

/-- **Hidden states of a ReLU network.** For a word $s = s_1 \cdots s_m$ over $\Sigma$, padded with
the boundary symbol as $s_0 = s_{m+1} = \dashv$, the hidden states of the ReLU network start at
$h_{s,-1} = h_{-1}$ and satisfy $h_{s,t} = \rho(W h_{s,t-1} + b_{s_t})$ for $0 \le t \le m$, with
the rectified linear unit $\rho(x) = \max(0, x)$ applied to each coordinate.

As for a general activation, the state with index $t + 1$ is $h_{s,t}$ and the one with index $0$
is $h_{s,-1}$, computed in $\mathbb{R}$; this encoding is introduced here.

Source: [Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent
Neural Networks as Weighted Language Recognizers* (NAACL-HLT 2018, vol. 1, §2, opening conventions
and Definitions 1 and 2, p. 2262 (data and recurrence); §3, p. 2265 (saturation); §4, before
Theorem 10, p. 2267 (binary storage); §6, proof of Theorem 13, p. 2269 (zero
neurons))][chen2018recurrent] (not read; unverified); [Yining Chen, Sorcha Gilroy, Andreas
Maletti, Jonathan May and Kevin Knight, *Recurrent Neural Networks as Weighted Language
Recognizers* (arXiv:1711.05408v2, 2018, §2, Definitions 1 and 2 (same data and
recurrence))][chen2018recurrentv2] (not read; unverified). -/
noncomputable def RationalRNN.reluHiddenState [Fintype N] (R : RationalRNN α N) (s : List α) :
    ℕ → N → ℝ :=
  R.hiddenState DepthSeparation.relu s

/-- **Saturated linear activation.** For real $x$, the saturated linear activation is
$\rho(x) = \min(1, \max(0, x))$.

Source: [Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent
Neural Networks as Weighted Language Recognizers* (NAACL-HLT 2018, vol. 1, §2, opening conventions
and Definitions 1 and 2, p. 2262 (data and recurrence); §3, p. 2265 (saturation); §4, before
Theorem 10, p. 2267 (binary storage); §6, proof of Theorem 13, p. 2269 (zero
neurons))][chen2018recurrent] (not read; unverified); [Yining Chen, Sorcha Gilroy, Andreas
Maletti, Jonathan May and Kevin Knight, *Recurrent Neural Networks as Weighted Language
Recognizers* (arXiv:1711.05408v2, 2018, §2, Definitions 1 and 2 (same data and
recurrence))][chen2018recurrentv2] (not read; unverified). -/
noncomputable def saturatedLinear (x : ℝ) : ℝ :=
  min 1 (max 0 x)

/-- **Hidden states of a saturated linear network.** For a word $s = s_1 \cdots s_m$ over $\Sigma$,
padded with the boundary symbol as $s_0 = s_{m+1} = \dashv$, the hidden states of the saturated
linear variant start at $h_{s,-1} = h_{-1}$ and satisfy $h_{s,t} = \rho(W h_{s,t-1} + b_{s_t})$ for
$0 \le t \le m$, with the saturated linear activation $\rho(x) = \min(1, \max(0, x))$ applied to
each coordinate.

As for a general activation, the state with index $t + 1$ is $h_{s,t}$ and the one with index $0$
is $h_{s,-1}$, computed in $\mathbb{R}$; this encoding is introduced here.

Source: [Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent
Neural Networks as Weighted Language Recognizers* (NAACL-HLT 2018, vol. 1, §2, opening conventions
and Definitions 1 and 2, p. 2262 (data and recurrence); §3, p. 2265 (saturation); §4, before
Theorem 10, p. 2267 (binary storage); §6, proof of Theorem 13, p. 2269 (zero
neurons))][chen2018recurrent] (not read; unverified); [Yining Chen, Sorcha Gilroy, Andreas
Maletti, Jonathan May and Kevin Knight, *Recurrent Neural Networks as Weighted Language
Recognizers* (arXiv:1711.05408v2, 2018, §2, Definitions 1 and 2 (same data and
recurrence))][chen2018recurrentv2] (not read; unverified). -/
noncomputable def RationalRNN.saturatedHiddenState [Fintype N] (R : RationalRNN α N)
    (s : List α) : ℕ → N → ℝ :=
  R.hiddenState saturatedLinear s

end Cslib.MachineLearning.LanguageModels
