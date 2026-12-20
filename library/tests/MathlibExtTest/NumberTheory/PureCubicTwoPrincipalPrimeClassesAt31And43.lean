/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PureCubicTwoPrincipalPrimeClassesAt31And43

open MetaMathlibExt Polynomial Ideal

example : let t := AdjoinRoot.root (X^3-2 : ℤ[X])
    (1-2*t^2)*(1-2*t-t^2)*(3+t^2)=31 := pure_cubic_two_principal_prime_classes_at_31_and_43.1
