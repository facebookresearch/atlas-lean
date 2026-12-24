/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CrossedSemiprimeFactorizationsOf11501689

open MetaMathlibExt

example : (11501689 : ℕ).primeFactorsList = [41,53,67,79] :=
  crossed_semiprime_factorizations_of_11501689.2.1
