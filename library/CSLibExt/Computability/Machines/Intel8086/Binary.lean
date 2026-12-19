/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`bin/sectorlisp.bin` (jart/sectorlisp, commit 162c845c1dc3d0ac445951b6ef5af9f660682143),
built from `sectorlisp.S` by the repository's Makefile:
Copyright 2020 Justine Alexandra Roberts Tunney, Copyright 2021 Alain Greppin,
Copyright 2022 Hikaru Ikuta; some size optimisations by Peter Ferrie.
Licensed under the ISC License
(https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/LICENSE);
the original notice follows.

The copied binary's SHA-256 is 0d6ad163e77e89de7d0cc2eaa95136545bb28724165c60f71305a81335ead953.

/*-*- mode:unix-assembly; indent-tabs-mode:t; tab-width:8; coding:utf-8     -*-│
│ vi: set noet ft=asm ts=8 tw=8 fenc=utf-8                                 :vi │
╞══════════════════════════════════════════════════════════════════════════════╡
│ Copyright 2020 Justine Alexandra Roberts Tunney                              │
│ Copyright 2021 Alain Greppin                                                 │
│ Some size optimisations by Peter Ferrie                                      │
│ Copyright 2022 Hikaru Ikuta                                                  │
│                                                                              │
│ Permission to use, copy, modify, and/or distribute this software for         │
│ any purpose with or without fee is hereby granted, provided that the         │
│ above copyright notice and this permission notice appear in all copies.      │
│                                                                              │
│ THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL                │
│ WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED                │
│ WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE             │
│ AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL         │
│ DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR        │
│ PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER               │
│ TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR             │
│ PERFORMANCE OF THIS SOFTWARE.                                                │
╚─────────────────────────────────────────────────────────────────────────────*/
-/
module

/-!
# Sector Lisp fixed binary image

This module records a fixed 512-byte Sector Lisp image and named byte offsets.
The source commit and its permission notice appear above.

Original formalization by jcguu95.
-/
@[expose] public section

namespace Cslib.Machines.Intel8086.Binary

/-- The fixed 512-byte Sector Lisp image. -/
def bytes : List Nat := [
  0x4e, 0x49, 0x4c, 0x00, 0x54, 0x00, 0xea, 0x37, 0x00, 0xc0, 0x07, 0x00, 0x51, 0x55, 0x4f, 0x54,
  0x45, 0x00, 0x43, 0x4f, 0x4e, 0x44, 0x00, 0x52, 0x45, 0x41, 0x44, 0x00, 0x50, 0x52, 0x49, 0x4e,
  0x54, 0x00, 0x43, 0x41, 0x52, 0x00, 0x43, 0x44, 0x52, 0x00, 0x43, 0x4f, 0x4e, 0x53, 0x00, 0x45,
  0x51, 0x00, 0x41, 0x54, 0x4f, 0x4d, 0x00, 0xbc, 0x00, 0x80, 0x0e, 0x1f, 0x0e, 0x07, 0x0e, 0x17,
  0xbb, 0x02, 0x00, 0x89, 0xe1, 0xb0, 0x0d, 0xe8, 0x4b, 0x00, 0xe8, 0x69, 0x00, 0xe8, 0x49, 0x01,
  0x96, 0xe8, 0x56, 0x00, 0xeb, 0xed, 0x89, 0xcf, 0x88, 0xd0, 0x3c, 0x20, 0x76, 0x02, 0xaa, 0x96,
  0x31, 0xc0, 0xcd, 0x16, 0x89, 0xc5, 0xe8, 0x2c, 0x00, 0x3c, 0x20, 0x76, 0xeb, 0x3c, 0x29, 0x76,
  0x05, 0x80, 0xfa, 0x29, 0x77, 0xe2, 0x88, 0x3d, 0x96, 0xc3, 0xb0, 0x28, 0xff, 0x30, 0x8b, 0x34,
  0xe8, 0x24, 0x00, 0xb0, 0x20, 0x5e, 0x85, 0xf6, 0x78, 0xf2, 0x74, 0x05, 0xb0, 0xf9, 0xe8, 0x16,
  0x00, 0xb0, 0x2e, 0x34, 0x07, 0xb4, 0x0e, 0xcd, 0x10, 0x3c, 0x0d, 0x74, 0xf6, 0x92, 0xc3, 0x87,
  0xfe, 0x85, 0xff, 0x75, 0x05, 0xb0, 0x0d, 0xe8, 0xeb, 0xff, 0x85, 0xf6, 0x78, 0xcc, 0xac, 0x84,
  0xc0, 0x75, 0xf4, 0xc3, 0x89, 0xea, 0xe8, 0x9d, 0xff, 0x3c, 0x28, 0x74, 0x63, 0x51, 0x89, 0xfd,
  0x29, 0xcd, 0x45, 0x31, 0xff, 0x5e, 0x56, 0x89, 0xe9, 0x89, 0xf8, 0x38, 0x3d, 0x74, 0x0c, 0xf3,
  0xa6, 0x74, 0x0a, 0x4f, 0x31, 0xc0, 0xae, 0x75, 0xfd, 0xeb, 0xea, 0xf3, 0xa4, 0x59, 0xc3, 0x85,
  0xff, 0x74, 0x16, 0xff, 0x31, 0x8b, 0x05, 0xe8, 0xaf, 0x00, 0x5f, 0x50, 0xe8, 0xf0, 0xff, 0x5f,
  0x87, 0xf9, 0x89, 0x0d, 0x89, 0x01, 0x8d, 0x4d, 0x04, 0x97, 0xc3, 0x3d, 0x32, 0x00, 0x77, 0x49,
  0x8b, 0x3c, 0x74, 0x6b, 0x3c, 0x1c, 0x74, 0x97, 0x3c, 0x17, 0x74, 0xa8, 0x3c, 0x22, 0x74, 0x71,
  0x3c, 0x2a, 0x72, 0x6c, 0x8b, 0x30, 0xad, 0x74, 0xd7, 0x31, 0xf8, 0x75, 0x56, 0xb0, 0x04, 0xc3,
  0xe8, 0x33, 0xff, 0x3c, 0x29, 0x74, 0x4c, 0xe8, 0x8f, 0xff, 0x50, 0xe8, 0xf2, 0xff, 0xeb, 0xbf,
  0x39, 0xd7, 0x72, 0xc5, 0xff, 0x31, 0x8b, 0x3d, 0xe8, 0xf5, 0xff, 0x5f, 0x50, 0xe8, 0xf0, 0xff,
  0x5f, 0xe8, 0xac, 0xff, 0x29, 0xf0, 0x01, 0xd0, 0xc3, 0x56, 0xe8, 0x29, 0x00, 0x5e, 0x85, 0xc0,
  0x79, 0xa9, 0x97, 0x8b, 0x39, 0x57, 0x8b, 0x3d, 0x85, 0xff, 0x74, 0x38, 0xad, 0xff, 0x31, 0x8b,
  0x3d, 0x8b, 0x34, 0xe8, 0x8a, 0xff, 0x97, 0x92, 0xe8, 0x85, 0xff, 0x92, 0x5f, 0xeb, 0xe9, 0x85,
  0xff, 0x79, 0xaa, 0x31, 0xc0, 0xc3, 0x89, 0xd6, 0x8b, 0x3c, 0x8b, 0x30, 0xaf, 0x75, 0xf9, 0x3c,
  0xaf, 0x8b, 0x05, 0xc3, 0x8b, 0x39, 0x57, 0x8b, 0x35, 0xad, 0xe8, 0x0c, 0x00, 0x5f, 0x85, 0xc0,
  0x74, 0xf2, 0xff, 0x35, 0x5f, 0x8b, 0x39, 0x8b, 0x05, 0x85, 0xc0, 0x74, 0x37, 0x79, 0xd7, 0x96,
  0xad, 0x3d, 0x0c, 0x00, 0x8b, 0x3c, 0x74, 0xd9, 0x3d, 0x12, 0x00, 0x74, 0xd9, 0x52, 0x51, 0x50,
  0xe8, 0x2c, 0xff, 0x96, 0x58, 0xe8, 0x96, 0xff, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x00, 0xd2,
  0x5a, 0x89, 0xce, 0x97, 0xe8, 0x69, 0xff, 0x89, 0xd7, 0x00, 0xd2, 0x29, 0xf1, 0x3c, 0x00, 0xf3,
  0xa4, 0x89, 0xf9, 0x5a, 0xc3, 0xce, 0x00, 0x00, 0x00, 0x00, 0xce, 0xce, 0xce, 0xce, 0x80, 0x00,
  0x01, 0x00, 0x7f, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0xce, 0xce, 0xce, 0xce, 0x00, 0x53,
  0x45, 0x43, 0x54, 0x4f, 0x52, 0x4c, 0x49, 0x53, 0x50, 0x00, 0x20, 0x76, 0x32, 0x20, 0x55, 0xaa
]

/-- Offset of the label `_start` in the pinned `bin/sectorlisp.bin` identified above. -/
def bootOffset : Nat := 0
/-- Offset of the label `start` in the pinned `bin/sectorlisp.bin` identified above. -/
def startOffset : Nat := 6
/-- Offset of the label `begin` in the pinned `bin/sectorlisp.bin` identified above. -/
def beginOffset : Nat := 55
/-- Offset of the label `main` in the pinned `bin/sectorlisp.bin` identified above. -/
def mainOffset : Nat := 67
/-- Offset of the label `Gc` in the pinned `bin/sectorlisp.bin` identified above. -/
def gcOffset : Nat := 304
/-- Offset of the label `Eval` in the pinned `bin/sectorlisp.bin` identified above. -/
def evalOffset : Nat := 409
/-- Offset of the label `Evlis` in the pinned `bin/sectorlisp.bin` identified above. -/
def evlisOffset : Nat := 223
/-- Offset of the label `Apply` in the pinned `bin/sectorlisp.bin` identified above. -/
def applyOffset : Nat := 334
/-- Offset of the label `Pairlis` in the pinned `bin/sectorlisp.bin` identified above. -/
def pairlisOffset : Nat := 344
/-- Offset of the label `Assoc` in the pinned `bin/sectorlisp.bin` identified above. -/
def assocOffset : Nat := 374
/-- Offset of the label `Cons` in the pinned `bin/sectorlisp.bin` identified above. -/
def consOffset : Nat := 240
/-- Offset of the label `Car` in the pinned `bin/sectorlisp.bin` identified above. -/
def carOffset : Nat := 385
/-- Offset of the label `Cdr` in the pinned `bin/sectorlisp.bin` identified above. -/
def cdrOffset : Nat := 384
/-- Offset of the label `Read` in the pinned `bin/sectorlisp.bin` identified above. -/
def readOffset : Nat := 182
/-- Offset of the label `PrintObject` in the pinned `bin/sectorlisp.bin` identified above. -/
def printObjectOffset : Nat := 170
/-- Offset of the label `Builtin` in the pinned `bin/sectorlisp.bin` identified above. -/
def builtinOffset : Nat := 251
/-- Offset of the label `Intern` in the pinned `bin/sectorlisp.bin` identified above. -/
def internOffset : Nat := 189
/-- Offset of the label `GetToken` in the pinned `bin/sectorlisp.bin` identified above. -/
def getTokenOffset : Nat := 86
/-- Offset of the label `Evcon` in the pinned `bin/sectorlisp.bin` identified above. -/
def evconOffset : Nat := 390

-- Reducing the complete 512-element image needs a larger recursion limit.
set_option maxRecDepth 4096 in
/-- The image occupies one 512-byte boot sector. -/
theorem size : bytes.length = 512 := by decide
-- Reducing the complete 512-element image needs a larger recursion limit.
set_option maxRecDepth 4096 in
/-- Every stored natural number represents a byte. -/
theorem byte_range : ∀ b ∈ bytes, b < 256 := by decide
/-- The initial NIL and T atom encodings at `_start`. -/
theorem boot_prefix : bytes.take 6 = [0x4e, 0x49, 0x4c, 0, 0x54, 0] := by decide
-- Reducing the complete 512-element image needs a larger recursion limit.
set_option maxRecDepth 4096 in
/-- The final two bytes are the BIOS boot signature. -/
theorem boot_signature : bytes.drop 510 = [0x55, 0xaa] := by decide
/-- The complete entry sequence of `Cons`, ending in RET. -/
theorem cons_bytes : (bytes.drop consOffset).take 11 =
    [0x87, 0xf9, 0x89, 0x0d, 0x89, 0x01, 0x8d, 0x4d, 0x04, 0x97, 0xc3] := by decide
/-- The initial comparison and conditional branch at `Gc`. -/
theorem gc_bytes : (bytes.drop gcOffset).take 4 = [0x39, 0xd7, 0x72, 0xc5] := by decide
/-- The initial test and NIL branch at `Eval`. -/
theorem eval_bytes : (bytes.drop evalOffset).take 4 = [0x85, 0xc0, 0x74, 0x37] := by decide
/-- The initial scan and comparison sequence of `Assoc`. -/
theorem assoc_bytes : (bytes.drop assocOffset).take 13 =
    [0x89, 0xd6, 0x8b, 0x3c, 0x8b, 0x30, 0xaf, 0x75, 0xf9, 0x3c, 0xaf, 0x8b, 0x05] := by decide
/-- The `Cdr` entry falls through to the load and RET at `Car`. -/
theorem cdr_bytes : (bytes.drop cdrOffset).take 4 = [0xaf, 0x8b, 0x05, 0xc3] := by decide

/-- The first 6 bytes at the pinned `_start` label. -/
theorem boot_bytes : (bytes.drop bootOffset).take 6 = [0x4e, 0x49, 0x4c, 0x0, 0x54, 0x0] := by decide

/-- The first 5 bytes at the pinned `start` label. -/
theorem start_bytes : (bytes.drop startOffset).take 5 = [0xea, 0x37, 0x0, 0xc0, 0x7] := by decide

/-- The first 4 bytes at the pinned `begin` label. -/
theorem begin_bytes : (bytes.drop beginOffset).take 4 = [0xbc, 0x0, 0x80, 0xe] := by decide

/-- The first 4 bytes at the pinned `main` label. -/
theorem main_bytes : (bytes.drop mainOffset).take 4 = [0x89, 0xe1, 0xb0, 0xd] := by decide

/-- The first 4 bytes at the pinned `Evlis` label. -/
theorem evlis_bytes : (bytes.drop evlisOffset).take 4 = [0x85, 0xff, 0x74, 0x16] := by decide

/-- The first 4 bytes at the pinned `Apply` label. -/
theorem apply_bytes : (bytes.drop applyOffset).take 4 = [0x85, 0xc0, 0x79, 0xa9] := by decide

/-- The first 4 bytes at the pinned `Pairlis` label. -/
theorem pairlis_bytes : (bytes.drop pairlisOffset).take 4 = [0x85, 0xff, 0x74, 0x38] := by decide

/-- The first 4 bytes at the pinned `Car` label. -/
theorem car_bytes : (bytes.drop carOffset).take 4 = [0x8b, 0x5, 0xc3, 0x8b] := by decide

/-- The first 4 bytes at the pinned `Read` label. -/
theorem read_bytes : (bytes.drop readOffset).take 4 = [0xe8, 0x9d, 0xff, 0x3c] := by decide

/-- The first 4 bytes at the pinned `PrintObject` label. -/
theorem printObject_bytes : (bytes.drop printObjectOffset).take 4 = [0x85, 0xf6, 0x78, 0xcc] := by decide

/-- The first 4 bytes at the pinned `Builtin` label. -/
theorem builtin_bytes : (bytes.drop builtinOffset).take 4 = [0x3d, 0x32, 0x0, 0x77] := by decide

/-- The first 4 bytes at the pinned `Intern` label. -/
theorem intern_bytes : (bytes.drop internOffset).take 4 = [0x51, 0x89, 0xfd, 0x29] := by decide

/-- The first 4 bytes at the pinned `GetToken` label. -/
theorem getToken_bytes : (bytes.drop getTokenOffset).take 4 = [0x89, 0xcf, 0x88, 0xd0] := by decide

/-- The first 4 bytes at the pinned `Evcon` label. -/
theorem evcon_bytes : (bytes.drop evconOffset).take 4 = [0x57, 0x8b, 0x35, 0xad] := by decide

/-- The far jump at `start` encodes the offset of `begin` in little-endian order. -/
theorem start_jump_target :
    bytes[startOffset]? = some 0xea ∧
    bytes[startOffset + 1]? = some (beginOffset % 256) ∧
    bytes[startOffset + 2]? = some (beginOffset / 256) := by decide

/-- The CALL at `Read` has displacement −99 and targets `GetToken`. -/
theorem read_call_target :
    (bytes.drop readOffset).take 3 = [0xe8, 0x9d, 0xff] ∧
    (readOffset : Int) + 3 - 99 = (getTokenOffset : Int) := by decide

/-- The SCASW at `Cdr` falls through into the load at `Car`. -/
theorem cdr_car_fallthrough :
    carOffset = cdrOffset + 1 ∧ bytes[cdrOffset]? = some 0xaf ∧
    (bytes.drop carOffset).take 3 = [0x8b, 0x05, 0xc3] := by decide

end Cslib.Machines.Intel8086.Binary
