/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistoriesMemNP

namespace MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories

open MetaMathlibExt.BitstringEncoding (bitEncode)

private abbrev History := List (ℕ × Bool)

private def serial01 : History := [(0, false), (0, true), (1, false), (1, true)]

private def serial10 : History := [(1, false), (1, true), (0, false), (0, true)]

private def check (i : SerializabilityOfDatabaseHistoriesInstance) (h : History)
    (live : List ℕ) : Bool :=
  serializabilityOfDatabaseHistoriesVerifier (bitEncode i, bitEncode (h, live))

private def deadReader : SerializabilityOfDatabaseHistoriesInstance :=
  (2 ^ 100, [([0], []), ([], [0])], [(0, false), (1, false), (1, true), (0, true)])

-- Transaction 0's read changes source, but it is not live. The huge binary variable count
-- also leaves variables untouched by every real transaction.
set_option maxRecDepth 4096 in
example : check deadReader serial10 [1, 2, 3] = true := by decide

-- The final reader's source (transaction 1) must be in the certificate.
set_option maxRecDepth 4096 in
example : check deadReader serial10 [2, 3] = false := by decide

private def lostUpdate : SerializabilityOfDatabaseHistoriesInstance :=
  (1, [([0], [0]), ([0], [0])], [(0, false), (1, false), (0, true), (1, true)])

example : check lostUpdate serial01 [1, 2, 3] = false := by decide
example : check lostUpdate serial10 [1, 2, 3] = false := by decide

example : serializabilityOfDatabaseHistoriesVerifier
    ([true], bitEncode ((serial10, [1, 2, 3]) : History × List ℕ)) = false := by decide

set_option maxRecDepth 4096 in
example : serializabilityOfDatabaseHistoriesVerifier (bitEncode deadReader, [true]) = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories
