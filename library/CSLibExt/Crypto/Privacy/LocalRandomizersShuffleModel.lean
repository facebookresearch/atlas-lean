/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn

/-!
# Local randomizers and the shuffle model

Discrete local randomizers and a specification of the anonymous shuffled output law
and its differential privacy predicate.
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Crypto.Privacy

/-- A randomizer `R` is `ε₀`-locally differentially private if, for all inputs `x, x'` and all
measurable events `E ⊆ Y`, `Pr[R(x) ∈ E] ≤ exp(ε₀) Pr[R(x') ∈ E]`. The `PMF` supplies
probability normalization. -/
def LocallyDifferentiallyPrivate {X Y : Type*} [MeasurableSpace Y]
    (R : X → PMF Y) (ε₀ : ℝ) : Prop :=
  DifferentiallyPrivate (fun _ _ => True) (fun x => (R x).toMeasure) ε₀ 0

/-- Independently sample one output per user, in user order. The list positions retain
the association between users and their outputs in the local model. -/
noncomputable def localModel {X Y : Type*} (R : X → PMF Y) {n : ℕ}
    (x : Fin n → X) : PMF (List Y) :=
  List.ofFnM (fun i => R (x i))

/-- Uniformly permute all message positions, retaining repeated messages. Only the message
values are released; neither the permutation nor sender labels are included in the output. -/
noncomputable def shuffleMessages {Y : Type*} (messages : List Y) : PMF (List Y) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin messages.length))).map
    (fun σ => List.ofFn (fun i => messages.get (σ i)))

/-- **Local randomizers and the shuffle model.** A shuffle model consists of an output law
`model.1` and a privacy predicate `model.2`. Each of `n` users independently applies `R` to
its input, producing a nonempty finite list of messages. The shuffler pools these lists and
independently draws a uniform permutation of all message positions, releasing the resulting
list of message values without sender identities. The output law is specified exactly by
`localModel` followed by `shuffleMessages`. The protocol is `(ε, δ)`-private precisely when
this law satisfies `DifferentiallyPrivate` for `hammingAdj` on the fixed-size dataset.

`LocallyDifferentiallyPrivate R₀ ε₀` expresses the local randomizer condition
`Pr[R₀(x) ∈ E] ≤ exp(ε₀) * Pr[R₀(x') ∈ E]` for all inputs and measurable events.
The one-message protocol is the instance sending the singleton list `[R₀(x)]`.
`PMF` models discrete randomized outputs and supplies normalization. Each batch is finite
and nonempty, as in the single- and multiple-message protocols; no finite message alphabet
or uniform bound on batch length is required. Measurable events are taken in the supplied
output σ-algebra. The intermediate trust assumption between the local and trusted-curator
central models is contextual: the shuffler is trusted to hide sender association.

Source version: Cheu et al., §3.2 (preceding Definition 3.4), use an encoder into `Yᵐ` for a
fixed `m` and a uniform shuffle of all `nm` positions; `m = 1` is their one-message case.
The variable, nonempty message lists here extend that definition.

Sources: A. Cheu, A. Smith, J. Ullman, D. Zeber, M. Zhilyaev,
*Distributed Differential Privacy via Shuffling*, EUROCRYPT 2019, arXiv:1808.01394;
U. Erlingsson, V. Feldman, I. Mironov, A. Raghunathan, K. Talwar, A. Thakurta,
*Amplification by Shuffling: From Local to Central Differential Privacy via Anonymity*,
SODA 2019, arXiv:1811.12469. -/
noncomputable def shuffleModel {X Y : Type*} [MeasurableSpace (List Y)]
    (R : X → PMF {messages : List Y // messages ≠ []}) (n : ℕ) :
    {model : ((Fin n → X) → PMF (List Y)) × (ℝ → ℝ≥0∞ → Prop) //
      (∀ x, model.1 x = (localModel R x).bind (fun batches =>
        shuffleMessages (batches.map Subtype.val).flatten)) ∧
      ∀ ε δ, model.2 ε δ ↔ DifferentiallyPrivate hammingAdj
        (fun x => (model.1 x).toMeasure) ε δ} :=
  let outputLaw (x : Fin n → X) := (localModel R x).bind (fun batches =>
    shuffleMessages (batches.map Subtype.val).flatten)
  ⟨(outputLaw, DifferentiallyPrivate hammingAdj (fun x => (outputLaw x).toMeasure)),
    fun _ => rfl, fun _ _ => Iff.rfl⟩

end Cslib.Crypto.Privacy
