/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.MaskBounds
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.ChartBase

/-!
# Commuting profiles on the 36-label chart

The rows are lower bounds ordered by size. A branch picks an additional
marked label up to the symmetries of that bound, generates new labels by
reflections, and transports them into a later row. This avoids enumerating
the orbit of a mask. Each row is checked independently of its construction.

Use the four generating reflections and `rotate` to identify equivalent bounds. Inspect
all labels; start from the listed representatives, including the empty mask.
For each bound, partition possible extra marks using the reflections preserving the
bound. Adjoin an orbit representative and close under thirds. Identify the next row by
breadth-first search under the chart generators; record a word and the deductions for
its generating labels. Pack by `Row.packed`: 9-bit label lists, 18-bit pairs for closure,
and a 5-bit branch index followed by a transport word for each inspected position.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Bounds

/- An extra symmetry permuting the four directions in the nine-point plane. -/
@[expose] public def rotate (j : Nat) :=
  Book.field 0x8c958f31a35029879785564e44b6e051f49c4dd8850880471060c0 j 6

/- Permutations used to change the orientation of a 36-point profile. -/
@[expose] public def baseMove (g j : Nat) :=
  if g < 36 then baseChart.op g j else rotate j

private def row0 : Row :=
    Row.packed 0 0 0 36 0 0 1 0 25 0x18240230200 15
      (incidenceHex%
      0x87840880400782007c20080200842004c2005020048200582005c2005420064200682006020070200742006c20
      0x034200382003020040200442003c200282002c2082c40010200142000c2001c200202001820004200082000000)

private def row1 : Row :=
    Row.packed 897 268435456 0 36 0 268435456 7 24 45
      (incidenceHex%
      0x4801120c000000105400000000000000000081a00000890123000000040830480c00012f00c008303182402240
      0x094000000180a4482400890dc008020c02024048900240000000600)
      18
      (incidenceHex%
      0x80a88101c1020382140544180688500d10602a2180000000684601c08401a1100542000e04700d10c000030070
      0x2000684201508801a1000702200a84201508c00002c0704380e08301510a01a2000000400404600000c0101100
      0x202000404200000800000800000)

private def row2 : Row :=
    Row.packed 459170 268443648 0 36 0 268443648 6 60 38
      (incidenceHex%
      0xc12240490000000000000000205400000c482000000000000000080804060901900000b8343806008301800089
      0x01246808200d0e008030c02244824121340d0e0041a0100c30064008244850000280d0e000020c00)
      18
      (incidenceHex%
      0x80a88101c1020382140544180688500d10602a2180000000684601c08401a1100542000e04700d10c000028070
      0x2000684201508801a1000702200a84201508c0000040704380e08301510a01a2000000400404600000c0101100
      0x202000404200000800000800000)

private def row3 : Row :=
    Row.packed 459202 272646144 14694401 36 0 272646144 7 42 54
      (incidenceHex%
      0x8001201001400007020010c080000000200048c0000b01c010c070000000209008c0000e018010c06000024062
      0x4121000007014010e050000240600121380407010020e0400002406240092c030700c020e0390080c4809019b8
      0x0007000020e00)
      18
      (incidenceHex%
      0xb04201c0880381180582300704200e08801c1300000000b04c01608382c2170704300e04800000001c12007020
      0xe0b087c1c10782c20803820e0e08400000002c1280702500e04201608801c1180000600000a000010000018000
      0x02000003c1c10382c20000000)

private def row4 : Row :=
    Row.packed 148547 17179869697 0 36 0 17179869697 5 78 29
      (incidenceHex%
      0xa239048241ec1222028240a0500008200a0090482888810090408808000104010000090200003c44060480c000
      0x188018000000162201024042200800041001)
      11
      (incidenceHex%
      0x400008c20884088208c408821882288238c418c438c428c238c218c22884288418843244224432441242324222
      0x421244024200000002200230021000300020001002000000000)

private def row5 : Row :=
    Row.packed 76055652 51539608065 0 36 0 51539608065 4 78 29
      (incidenceHex%
      0x9048241ec1222028240a0500008200a0090482000000000a82446040084010000090200008c06060480c000188
      0x018000000000000000420911804021001)
      11
      (incidenceHex%
      0x8c20884088208c408821882288238c418c438c428c238c218c2288428841884324422443244124232422242124
      0x4024200000002200230021000300020001002000000000)

private def row6 : Row :=
    Row.packed 25232163 34635832 0xc80c32040200c03 36 0 34635832 2 77 16
      0x3000800000000601e10018042020000180307800100302000041200 25
      (incidenceHex%
      0xa19100020504000a0f1000203c40008191000285040c0a191800005020c080f1800005021000000000000c2100
      0x0190830205060c0a0f1800000000000040840183c410000f0840000001000000030285060c08191800003c2000
      0x61910001850400060f1000001020000050800000c20000000000000000000000000181040006051000000000)

private def row7 : Row :=
    Row.packed 16483 511 0x6010100c0a030300406000080006 36 0 511 1 0 0 4617 24
      (incidenceHex%
      0x80c0a3040c081800603880030204000c08200060510002028800100c4000808200040810002030800101c40004
      0x062000204100010288000818400040e200020810000040400001c200000c100000508000020400000c20000041
      0x000001080000000000000000000000000000000000000000000000000000000000000000000000000)

private def row8 : Row :=
    Row.packed 8913956 67645738503 0x4200110843e011000046201080442200080008 36 0 67645738503 1 0 0
      4611 11
      (incidenceHex%
      0x88202c2084208c402c407c4028208c2080202840884078408440804024407c2078202420000000000000042008
      0x200020044008400000000000000000)

private def row9 : Row :=
    Row.packed 8438052 68719476735
      (incidenceHex%
      0x3406098182206080183006090182202080081c020680818020d8201e020900814060b8082e090500c100903824
      0x0c090282408090480c04090480406010100c0a030300406000080020)
      36 0 68719476735 0 0 0 0 0 0

private def rows : Nat → Row
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7
  | 8 => row8
  | _ => row9

private def table : Search := ⟨36, baseChart.op, baseMove, 10, rows⟩

private lemma checked : table.check = true := by decide +kernel

/- Representatives of the full-width profiles returned by this search. -/
@[expose] public def baseMasks : List Nat :=
  [0,
    268435456,
    268443648,
    272646144,
    17179869697,
    51539608065,
    34635832,
    511,
    67645738503,
    68719476735]

private lemma outputs : checkAll 10 7 (fun k =>
    let b := rows k
    decide (b.width = 36 ∧ b.pattern ∈ baseMasks)) = true := by decide +kernel

/- Any nonempty invariant family admits a representative on the list. -/
public theorem baseCases {F : (Nat → Prop) → Prop}
    (A : Family 36 baseChart.op baseMove F) (ne : ∃ P, F P) :
    ∃ P, F P ∧ ∃ m ∈ baseMasks, Exact P 36 m := by
  obtain ⟨k, hk, P, p, hit⟩ := result table A ne checked
  have b := of_decide_eq_true (checkAll_sound outputs k hk)
  change Exact P (rows k).width (rows k).pattern at hit
  exact ⟨P, p, _, b.2, b.1 ▸ hit⟩

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Bounds
