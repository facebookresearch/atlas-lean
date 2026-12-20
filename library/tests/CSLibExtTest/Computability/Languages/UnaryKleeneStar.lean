/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.UnaryKleeneStar

open scoped Computability
open Cslib.Language

example (L : Language Unit) : (L∗).IsRegular := isRegular_kstar_of_subsingleton L

example (L : Language Empty) : (L∗).IsRegular := isRegular_kstar_of_subsingleton L

example : ∃ L : Language Bool, ¬ (L∗).IsRegular :=
  ⟨eqPowLang false true, not_isRegular_kstar_eqPowLang⟩
