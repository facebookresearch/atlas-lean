/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistoriesMemNP

namespace MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories

open MetaMathlibExt.BitstringEncoding (bitDecode)

example : serializabilityOfDatabaseHistoriesDec ∈ Cslib.Complexity.NP :=
  serializabilityOfDatabaseHistories_mem_NP

private def serial01 : History := [(0, false), (0, true), (1, false), (1, true)]

private def serial10 : History := [(1, false), (1, true), (0, false), (0, true)]

private def deadReader : SerializabilityOfDatabaseHistoriesInstance :=
  (2 ^ 100, [([0], []), ([], [0])], [(0, false), (1, false), (1, true), (0, true)])

-- Transaction 0's read changes source, but it is not live. The huge binary variable count
-- also leaves variables untouched by every real transaction.
example : verificationCheck (deadReader, serial10, [1, 2, 3]) = true := by decide

-- The final reader's source (transaction 1) must be in the certificate.
example : verificationCheck (deadReader, serial10, [2, 3]) = false := by decide

-- Repeating the first write instead of the second passes the length and order tests.
example : historyCheck deadReader [(0, false), (0, true), (0, true), (1, false)] = false := by
  decide

private def lostUpdate : SerializabilityOfDatabaseHistoriesInstance :=
  (1, [([0], [0]), ([0], [0])], [(0, false), (1, false), (0, true), (1, true)])

example : verificationCheck (lostUpdate, serial01, [1, 2, 3]) = false := by decide
example : verificationCheck (lostUpdate, serial10, [1, 2, 3]) = false := by decide

example : bitDecode (α := SerializabilityOfDatabaseHistoriesInstance) [true] = none := by decide
example : bitDecode (α := Cert) [true] = none := by decide

end MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories
