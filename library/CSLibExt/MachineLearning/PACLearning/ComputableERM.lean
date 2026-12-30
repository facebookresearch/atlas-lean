/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.RiskERMBridge
public import Mathlib.Computability.PartrecCode

/-!
# Computable empirical risk minimization

A class of binary hypotheses on `ℕ` has a computable implementation of empirical risk minimization
when a single computable map sends every finite list of labelled examples to a program that
computes a member of the class making the fewest mistakes on the list among all members of the
class (Tom F. Sterkenburg, *On characterizations of learnability with computable learners*,
COLT 2022, PMLR 178, §2.1, Definition 2).

## Main definitions

- `HasComputableERM H`: there is a computable map from finite labelled samples to programs
  (`Nat.Partrec.Code`) whose outputs compute, as total `{0, 1}`-valued functions, empirical risk
  minimizers of the 0-1 loss over `H`.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- **Computable empirical risk minimization.** A class `H` of hypotheses `ℕ → Bool` has a
computable implementation of empirical risk minimization if there is a computable map `f` from
finite lists of labelled examples to programs `Nat.Partrec.Code` and a map `g` from lists to
hypotheses such that:

- for every list `S` and input `x`, the program `f S` halts on `x` with output `1` if `g S x` is
  `true` and `0` if it is `false`;
- `g S ∈ H` for every list `S`, the empty list included;
- for every length `m ≥ 1`, the learner sending a sample `S` of size `m` to `g` of its list of
  examples is an empirical risk minimizer of the 0-1 loss over `H` (`IsERMLearner zeroOneLoss H`):
  no member of `H` makes fewer mistakes on `S`, mistakes being counted over the positions of `S`.

Repeated examples count separately, and ties may be broken arbitrarily. `H` may be any class: only
the returned hypotheses are required to be computable, not the other members of `H`. Source, for
classes of total computable functions: Tom F. Sterkenburg, *On characterizations of learnability
with computable learners*, COLT 2022, PMLR 178, §2.1, Definition 2. -/
def HasComputableERM (H : ConceptClass ℕ Bool) : Prop :=
  ∃ f : List (ℕ × Bool) → Nat.Partrec.Code, Computable f ∧
    ∃ g : List (ℕ × Bool) → ℕ → Bool,
      (∀ S x, (f S).eval x = Part.some (g S x).toNat) ∧ (∀ S, g S ∈ H) ∧
      ∀ (m : ℕ) [NeZero m],
        IsERMLearner zeroOneLoss H (fun S : LabeledSample ℕ Bool m => g (List.ofFn S))

end Cslib.MachineLearning.PACLearning
