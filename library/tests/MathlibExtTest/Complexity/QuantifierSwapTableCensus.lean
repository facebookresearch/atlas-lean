/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.QuantifierSwapTableCensus
public meta import MathlibExt.Complexity.QuantifierSwapTableCensus

open QuantifierCensus
#guard (gap Bool Bool).card == 2
#guard (gap (Fin 0) (Fin 0)).card == 1
#guard (gap Unit Bool).card == 0
