/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.SectorLisp.Binary

namespace DomainsTest.SectorLisp.BinaryTests

open Domains.SectorLisp

example : Binary.bytes.length = 512 := Binary.size
example : Binary.sha256 = "0d6ad163e77e89de7d0cc2eaa95136545bb28724165c60f71305a81335ead953" := by
  rfl
example : Binary.bytes.take 6 = [0x4e, 0x49, 0x4c, 0, 0x54, 0] := Binary.boot_prefix
example : Binary.bytes.drop 510 = [0x55, 0xaa] := Binary.boot_signature
example : (Binary.bytes.drop Binary.consOffset).take 11 =
    [0x87, 0xf9, 0x89, 0x0d, 0x89, 0x01, 0x8d, 0x4d, 0x04, 0x97, 0xc3] := Binary.cons_bytes
example : Binary.bytes[Binary.evalOffset]? = some 0x85 := by decide

end DomainsTest.SectorLisp.BinaryTests
