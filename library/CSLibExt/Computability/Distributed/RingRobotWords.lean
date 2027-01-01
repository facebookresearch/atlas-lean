/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.OfFn

/-!
# Machine-like ring words

A ring of positions, each holding at most one robot, is read as a word once around the ring from a
starting position in a direction: a letter `F` for each vacant position and `R` for each occupied
one. A machine-like word has a fixed shape of blocks `B_j = F R^j F` separated by single robots with
vacant gaps, which the source uses to encode configurations of a two-counter machine.

## Main definitions

* `Cslib.Distributed.RingRobots.IsMachineLikeWord w`: the word `w` over `{F, R}` is machine-like.

## Implementation notes

* Words over `{F, R}` are lists of Booleans: `false` is the vacant letter `F` and `true` the robot
  letter `R`.

## References

* [A. Sangnier, N. Sznajder, M. Potop-Butucaru and S. Tixeuil, *Parameterized Verification of
  Algorithms for Oblivious Robots on a Ring* (arXiv:1706.05193v1: §3, proof sketch of Theorem 2,
  p. 9)][sangnier2017robotsArxiv], FMCAD 2017, doi:10.23919/FMCAD.2017.8102262 (not read;
  unverified).
-/

public section

namespace Cslib.Distributed.RingRobots

/-- **Machine-like ring words for the two-counter simulation.** Write a ring with at most one robot
per position as a word read once around the ring from a chosen starting position and in a chosen
direction, the last and first positions being adjacent: the letter `F` denotes a vacant position
and `R` a position occupied by one robot, and a power denotes repetition, with exponent zero giving
the empty word. The word is machine-like for the two-counter simulation if it has the form

`(∏_{j=3}^{7} B_j F^{a_j} R F^{b_j}) B_8 P_1 P_2 P_3 P_4 P_5 R F R`,

with `B_j = F R^j F` for `3 ≤ j ≤ 8`, where the product is concatenation in increasing order of
`j`, each `a_j` and `b_j` is a nonnegative integer, exactly one of `P_1, P_2` is `R` and the other
is `F`, and exactly one of `P_3, P_4, P_5` is `R` and the other two are `F`.

In Lean a word is a list of Booleans, `false` being `F` and `true` being `R`. The index `i : Fin 5`
stands for `j = i + 3`: `a i` and `b i` are the exponents `a_{i+3}` and `b_{i+3}` above. The letter
`P_{k+1}`, for `k : Fin 2`, is `R` exactly when `k = p`, and the letter `P_{k+3}`, for `k : Fin 3`,
is `R` exactly when `k = q`.

Source: [A. Sangnier, N. Sznajder, M. Potop-Butucaru and S. Tixeuil, *Parameterized Verification
of Algorithms for Oblivious Robots on a Ring* (arXiv:1706.05193v1: §3, proof sketch of Theorem 2,
p. 9)][sangnier2017robotsArxiv], FMCAD 2017, doi:10.23919/FMCAD.2017.8102262 (not read;
unverified). -/
def IsMachineLikeWord (w : List Bool) : Prop :=
  ∃ (a b : Fin 5 → ℕ) (p : Fin 2) (q : Fin 3),
    w = (List.ofFn fun i : Fin 5 ↦
          (false :: List.replicate (i + 3) true ++ [false]) ++
            List.replicate (a i) false ++ true :: List.replicate (b i) false).flatten ++
        (false :: List.replicate 8 true ++ [false]) ++
        List.ofFn (fun k : Fin 2 ↦ decide (k = p)) ++
        List.ofFn (fun k : Fin 3 ↦ decide (k = q)) ++ [true, false, true]

end Cslib.Distributed.RingRobots
