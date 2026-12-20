/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.UniformOn

/-!
# Codes with `M` messages for a channel

An `M`-code for a channel from `X` to `Y` is a pair of an encoder, a Markov kernel from the
messages to the channel inputs, and a decoder, a Markov kernel from the channel outputs to the
messages or an error symbol. With a uniformly distributed message, a code and a channel define the
joint law of the message, the channel input, the channel output and the decoded message.

## Main definitions

* `InformationTheory.ChannelCode M X Y`: an `M`-code from `X` to `Y`, with messages `Fin M` and
  decoded messages in `Fin M ⊕ Unit`, where `Sum.inr ()` is the error symbol.
* `InformationTheory.ChannelCode.jointLaw`: the law of the message, the channel input, the channel
  output and the decoded message, for a uniformly distributed message and a channel `P`.

## Implementation notes

The messages are `Fin M`, labelled `0, …, M - 1`. Mathlib has no measurable space on `Option`, so
the set of decoded messages is `Fin M ⊕ Unit`; both carry the σ-algebra of all their subsets.
A deterministic encoder `f : Fin M → X` is the kernel `Kernel.deterministic f _`, and a
measurable decoding map `g : Y → Fin M ⊕ Unit` is `Kernel.deterministic g hg`. The joint law is the
composition-product `uniformOn univ ⊗ₘ (encoder ⊗ₖ (P ⊗ₖ decoder))`, with the kernels lifted to the
products by `Kernel.prodMkLeft`. Mathlib's composition-product of kernels is `0` unless both kernels
are s-finite.

## References

* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*
  (§17.1)][polyanskiy2024itbook]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace InformationTheory

/-- **Code with $M$ messages for a channel.** Let $\mathcal X$ and $\mathcal Y$ be measurable
spaces and let $M$ be a natural number. Write $[M] = \{0, 1, \dots, M - 1\}$ for the set of
messages, let $e$ be a symbol not in $[M]$, the error symbol, and give $[M]$ and $[M] \cup \{e\}$
the σ-algebras of all their subsets. An $M$-code from $\mathcal X$ to $\mathcal Y$ is a pair
$(f, g)$ of an encoder $f$, a Markov kernel from $[M]$ to $\mathcal X$, and a decoder $g$, a Markov
kernel from $\mathcal Y$ to $[M] \cup \{e\}$.

Source: introduced here for every natural number $M$, with the messages labelled
$0, \dots, M - 1$, as the $M$-code of [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding
to Learning* (§17.1, Definition 17.1 and footnote 1, p. 342)][polyanskiy2024itbook], which is
defined there for a channel $P_{Y \mid X}$, as an encoder $[M] \to \mathcal X$ and a decoder
$\mathcal Y \to [M] \cup \{e\}$ that may be randomized, with randomized ones identified with
Markov kernels, and $[M] = \{1, \dots, M\}$. -/
structure ChannelCode (M : ℕ) (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  /-- The encoder, a Markov kernel from the messages to the channel inputs. -/
  encoder : Kernel (Fin M) X
  /-- The decoder, a Markov kernel from the channel outputs to the messages and the error
  symbol `Sum.inr ()`. -/
  decoder : Kernel Y (Fin M ⊕ Unit)
  /-- The encoder is a Markov kernel. -/
  [isMarkovKernel_encoder : IsMarkovKernel encoder]
  /-- The decoder is a Markov kernel. -/
  [isMarkovKernel_decoder : IsMarkovKernel decoder]

attribute [instance] ChannelCode.isMarkovKernel_encoder ChannelCode.isMarkovKernel_decoder

namespace ChannelCode

variable {M : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Joint law of a code and a channel.** Let $\mathcal X$ and $\mathcal Y$ be measurable spaces,
let $(f, g)$ be an $M$-code from $\mathcal X$ to $\mathcal Y$, with messages
$[M] = \{0, \dots, M - 1\}$ and error symbol $e$, and let $P_{Y \mid X}$ be a kernel from
$\mathcal X$ to $\mathcal Y$, the channel. The joint law of the message $W$, the channel input
$X$, the channel output $Y$ and the decoded message $\hat W$ is a measure on
$[M] \times \mathcal X \times \mathcal Y \times ([M] \cup \{e\})$. For every kernel $P_{Y \mid X}$
it is the composition-product of the uniform measure on $[M]$ (the zero measure when $M = 0$) with
$f$, then with $P_{Y \mid X}$ and then with $g$; this is $0$ when $P_{Y \mid X}$ is not s-finite,
and for a kernel that is not a Markov kernel it need not be a probability measure (it is $0$ for
the zero kernel). When $P_{Y \mid X}$ is a Markov kernel and $M \ge 1$, it is the law of the chain
$W \to X \to Y \to \hat W$: $W$ is uniform on $[M]$; given $W = m$, the input $X$ has law
$f(\cdot \mid m)$; given $X = x$, the output $Y$ has law $P_{Y \mid X}(\cdot \mid x)$; and given
$Y = y$, the decoded message $\hat W$ has law $g(\cdot \mid y)$.

Source: introduced here for every natural number $M$ and every kernel $P_{Y \mid X}$, as the joint
law of [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (§17.1, (17.1),
pp. 342–343)][polyanskiy2024itbook], which is defined there for a channel $P_{Y \mid X}$, a Markov
kernel, and $M \ge 1$, with $W$ uniform on $\{1, \dots, M\}$. -/
noncomputable def jointLaw (c : ChannelCode M X Y) (P : Kernel X Y) :
    Measure (Fin M × X × Y × (Fin M ⊕ Unit)) :=
  uniformOn Set.univ ⊗ₘ
    (c.encoder ⊗ₖ Kernel.prodMkLeft (Fin M) (P ⊗ₖ Kernel.prodMkLeft X c.decoder))

end ChannelCode

end InformationTheory
