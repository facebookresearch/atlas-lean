/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PrefixOracleWitnessEnumerationCost
public meta import MathlibExt.Complexity.PrefixOracleWitnessEnumerationCost

open WitnessVisits
private def W : Finset (List Bool) := {[false,false],[false,true]}
#guard front (live W) 2 == W
#guard bill (live W) 2 == 5
#guard bill (live ∅) 8 == 1
#guard bill (live {[]}) 0 == 1
#guard front (live ∅) 0 == ∅
