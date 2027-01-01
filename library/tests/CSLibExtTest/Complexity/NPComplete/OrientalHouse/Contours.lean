/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Contours

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Tile

-- Every directed run in a signal tour leads to its prescribed next contact.
example (m : Shape) (p z : Point) (h : (p, z) ∈ signalPairs m) :
    ∀ d ∈ tour (signal m) ((signalPairs m).map Prod.fst) p,
      Arrives (signal m) ((signalPairs m).map Prod.fst) z d :=
  (first_return (signal_follows m) (signal_closed m) h).2
