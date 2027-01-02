/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.SectionCatalogue

/-!
# Local comparisons at the initial line

The label 3 is the reference partner of the line 0,1,2. For each possible profile
missing the line we give two partners on the chart. The first can be interchanged
with the test point by a reflection fixing the line and the second partner. The
last check computes all phase comparisons needed at these partners.

For placement enumerate pairs of labels commuting with 0 until the image of 1 is marked.
For bridges enumerate ordered pairs of rich labels satisfying `links`. Starting with 3,
add partners greedily to cover the most remaining masks per added partner, and select a
witness pair for each mask. Store placements as two bytes (outer reflection high), the
selected labels as bytes, and bridge indices as two nibbles (first partner low). In all
three tables field zero is least significant. Compute `signs` directly from the chart.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Section

/- Two indices for placing the initial pair of the chart. -/
@[expose] public def placement (k : Nat) : Nat :=
  Book.field (incidenceHex%
      0x93e00000024093f00000024000000000000003f000000000000003e000000000000000000240024003f0000002
      0x300240000000000000025000000000024000000000000003e00220024000000000009000000000009000000000
      0x000002300000022000900250000000900000009000000240000000900000024000000000000002200000000000
      0x900000023000000000024000000000000000000000000000000230009000000000000000000220009000000000
      0x000002200000000002300230022002300000024002300000024000000000022000000230023002200000000002
      0x200000022000900230023002200230022002300230009000000000009000000090022000000090023002300220
      0x023002200090023002300220022000000090022000000220000000900090022000900090000002200090000000
      0x900230009000000220023002200230022000000000000002300090000000000000000000000000009000000230
      0x023002300220022002200000023000900000009002300090023000000230000000900090000002300090000002
      0x300000009000000000000002200000000000000220009000000000000002200000009002200000000000000090
      0x000000000090022000000090000002200000000000000000000000000220000002300220000002300000000000
      0x900220009002300000000002300220000000000000000002200220000002200000000000000090023002300230
      0x009000000220000002300000000002300000022000000090009000900090009000900220022002200230023002
      0x300220022002200230023002300000009000000000000000000240000002400000025002500250025002500250
      0x03e003e003e003f003f003f003e003e003e003f003f003f0000002400000052005600530053005600520024000
      0x00000)
    (k - 165) 16

/- Selected partners of the initial line. -/
@[expose] public def partner (j : Nat) := Book.field 0x9b8a88796e5b5955393628110f0e0d03 j 8

/- Indices of two partners for each profile missing the line. -/
@[expose] public def bridge (k : Nat) : Nat :=
  Book.field (incidenceHex%
      0x800000d1000000000081000000f0000000000000d000950000000072000000000000b130000000000000000000
      0x00d00000006000870000000000000000000000c7000000001b00000000000000000000002c0000000000e00000
      0x00000000ed00efad00000000000000300006001800002700dfe40e570082000000720000ed007c0000fe75008b
      0x81000fda4e03b100950000fd00180d28605700fe64009c870000c2460300c8000000c800000000000000000062
      0x354764032600005300002600000053007400000006007400350000000000000081000000003500000000000062
      0x0000b1620000000000000000000009008030000800009030080000000900000000000000000800000009000060
      0x800000000000000000000081823c0e1dc3d1722c2e64c3e42e03c2b13c00000000000000000000c71b95067d5f
      0x276b75460d5f7db60f6b87f50000001828789a9a9a000000)
    (k - 165) 8

/- Three commuting tests on either half of a plane off the initial line. -/
@[expose] public def compareBits (a b c d f g : Bool) :=
  ((a ^^ b ^^ c) && !(a && b && c)) || (d && f && g)

/- The ordered comparison with a profile on the chart. -/
@[expose] public def colour (u : Nat) (b : Nat → Bool) : Bool :=
  let r := sectionChart.op
  compareBits (b u) (b (r 1 (r 0 u))) (b (r 0 (r 1 u)))
    (b (r 0 u)) (b (r 0 (r 1 (r 0 u)))) (b (r 1 u))

/- Hitting one of the six off-line labels. -/
@[expose] public def covers (u : Nat) (b : Nat → Bool) : Bool :=
  let r := sectionChart.op
  let pair (j : Nat) := b j || b (r 0 j)
  pair u || pair (r 1 u) || pair (r 1 (r 0 u))

/- Avoidance of the initial line. -/
@[expose] public def richMask (k : Nat) : Prop :=
  (mask k).testBit 0 = false ∧ (mask k).testBit 1 = false ∧ (mask k).testBit 2 = false

/- An index adjacent to all three initial labels. -/
@[expose] public def good (u : Nat) : Prop :=
  u < 165 ∧ sectionChart.op 0 u ≠ u ∧ sectionChart.op 1 u ≠ u ∧ sectionChart.op 2 u ≠ u

public instance instDecidableRichMask (k : Nat) : Decidable (richMask k) := by
  unfold richMask; infer_instance

public instance instDecidableGood (u : Nat) : Decidable (good u) := by
  unfold good; infer_instance

/- The selected labels are all rich partners. -/
public lemma goodPartners : checkAll 16 4 (fun j => decide (good (partner j))) = true := by
  decide +kernel

/- Two chart reflections fixing the initial label make label one meet the given test. -/
public lemma place : checkAll 342 9 (fun i =>
    let k := i + 165
    let a := placement k / 256
    let b := placement k % 256
    let r := sectionChart.op
    decide ((mask k).testBit 0 = false → a < 165 ∧ b < 165 ∧ r a 0 = 0 ∧ r b 0 = 0 ∧
      (mask k).testBit (r a (r b 1)) = true)) = true := by decide +kernel

/- The indicated partners give a bridge fixing all three labels of the line. -/
public lemma links : checkAll 342 9 (fun i =>
    let k := i + 165
    let a := bridge k % 16
    let b := bridge k / 16
    let x := partner a
    let y := partner b
    let r := sectionChart.op
    let m := (mask k).testBit
    decide (richMask k → a < 16 ∧ b < 16 ∧ m x = false ∧ m y = true ∧ r x y = y ∧
      m (r x 0) = true ∧ m (r x 1) = true ∧ m (r x 2) = true)) = true := by decide +kernel

/- At every selected partner, a rich profile hits the plane and has the reference phase
up to the sign fixed by the partner. -/
public lemma signs : checkAll 342 9 (fun i =>
    let k := i + 165
    if richMask k then checkAll 16 4 (fun j =>
      let u := partner j
      let m := (mask k).testBit
      let phase := colour 3 (fun z => sectionChart.op z u == u)
      covers u m && colour u m == (phase == colour 3 m)) else true) = true := by decide +kernel

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Section
