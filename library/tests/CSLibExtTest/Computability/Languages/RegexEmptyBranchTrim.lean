/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.RegexEmptyBranchTrim
public meta import CSLibExt.Computability.Languages.RegexEmptyBranchTrim

open RegexTrim RegularExpression
#guard trim (star (comp zero (char true))) == some .eps
#guard trim (comp (char true) zero) == none
#guard trim (plus zero (char false)) == some (.lit false)
#guard (trim (comp (plus (char false) (char true)) (char true))).map witness == some [false, true]
