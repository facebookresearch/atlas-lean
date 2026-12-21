/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoQueryDictatorObstruction

open MathlibExt.Complexity.DictatorTesting Finset
open scoped BigOperators

-- In particular every such perfectly complete test accepts majority on all three coordinates.
open Convexity in
example {R : Type*} (μ : StdSimplex ℝ R) (x y : R → Fin 3 → Bool)
    (test : R → Bool → Bool → Bool) :
    let fail := fun (f : (Fin 3 → Bool) → Bool) => μ.weights.sum fun r w =>
      if test r (f (x r)) (f (y r)) then 0 else w
    (∀ i, fail (fun z => z i) = 0) →
      fail (fun z => decide (1 < (univ.filter fun j => z j).card)) = 0 :=
  two_query_accepts_majority (k := 1) (Function.Embedding.refl (Fin 3)) μ x y test
