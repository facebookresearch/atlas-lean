/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.RabinowitschPrimeValues

open NumberField

set_option maxRecDepth 20000 in
example : ∀ k : Fin 40, (k.val^2+k.val+41).Prime := by decide +kernel

#print axioms rabinowitsch_prime_values
