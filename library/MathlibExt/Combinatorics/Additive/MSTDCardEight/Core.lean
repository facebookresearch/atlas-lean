/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic

/-!
# Certificates for eight ordered integers

`Cut p n` rules out an eight-element integer MSTD set that satisfies the equalities in `p` and
inequalities in `n` but is not an affine image of Conway's set.
-/

namespace MetaMathlibExt.MSTDCardEight

@[expose] public section

/-- Kernel-efficient `Nat.ldiff` for the large literal masks in the collision certificate. -/
def without (a b : Nat) : Nat := a ^^^ (a &&& b)

/-- Bit sets for the positive, zero and negative entries in a column of the collision matrix. -/
structure Column where
  pos : Nat
  zero : Nat
  neg : Nat

/-- Column `g` corresponds to the gap after point `g`. The bits enumerate `(i,j,k,l)` with
`i < j ≤ k < l < 8` in lexicographic order; their forms are `xᵢ + xₗ - xⱼ - xₖ`. -/
def column : Nat → Column
  | 0 => ⟨0, 85070591730234615865771594263904124928, 72057594037927935⟩
  | 1 => ⟨63, 85070591727758735787272891308145901504, 2475880078570760549796151296⟩
  | 2 => ⟨2233785415240779774, 85067995581805350810906785104040818689,
      2596148429265052703081338660454400⟩
  | 3 => ⟨37138236633059403760517808060, 82412138234354285716431918453527380035,
      2658453458742093516352329643896864768⟩
  | 4 => ⟨18191098091387754944665604036228920, 42680824375025458887911620527469103303,
      42371576257117769222987365726436720640⟩
  | 5 => ⟨8552276981544286997141662271785625136, 11384844879776877350186901936419150287,
      65133469868913451518515087649737277440⟩
  | _ => ⟨82217234005611868078575937217267123232, 2853357724622747787267714640674929631, 0⟩

/-- The coefficient of gap `g` in collision form `t`. -/
def coeff (g t : Nat) : Int :=
  if (column g).pos.testBit t then 1 else if (column g).neg.testBit t then -1 else 0

/-- Integer multipliers for two assumed vanishing forms and a third form to test. -/
structure Weight where
  a : Int
  b : Int
  c : Int

/-- Select the coefficient classes that pass a scalar test. -/
def signMask (m : Column) (p z n : Bool) : Nat :=
  (if p then m.pos else 0) ||| (if z then m.zero else 0) ||| (if n then m.neg else 0)

/-- The collision bits whose weighted residual in this column is zero, respectively nonnegative. -/
def rowMasks (i j g : Nat) (w : Weight) : Nat × Nat :=
  let z := w.a * coeff g i + w.b * coeff g j
  let m := column g
  (signMask m (z + w.c == 0) (z == 0) (z - w.c == 0),
   signMask m (z + w.c ≥ 0) (z ≥ 0) (z - w.c ≥ 0))

/-- Intersect the two tests over the specified columns. -/
def meetMasks (i j : Nat) (w : Weight) : List Nat → Nat × Nat
  | [] => (2^126 - 1, 2^126 - 1)
  | g :: gs =>
    let h := rowMasks i j g w
    let r := meetMasks i j w gs
    (h.1 &&& r.1, h.2 &&& r.2)

/-- With a nonzero coefficient on the tested form, zero residual implies equality; a nonnegative
nonzero residual implies inequality because all seven gaps are strictly positive. -/
def weightMasks (i j : Nat) (w : Weight) : Nat × Nat :=
  if w.c = 0 then (0, 0) else
    let p := meetMasks i j w [0, 1, 2, 3, 4, 5, 6]
    (p.1, without p.2 p.1)

/-- Collect the deductions certified by a list of multiplier triples. -/
def ruleMasks (i j : Nat) : List Weight → Nat × Nat
  | [] => (0, 0)
  | w :: ws =>
    let a := weightMasks i j w
    let b := ruleMasks i j ws
    (a.1 ||| b.1, a.2 ||| b.2)

/-- A certificate that requiring the two input equalities forces all the indicated equalities and
inequalities. Each output is checked against the coefficient tests, not assumed. -/
structure Rule (ant eq ne : Nat) where
  i : Nat
  j : Nat
  weights : List Weight
  inputs : (1 <<< i) ||| (1 <<< j) = ant
  equalities : eq &&& (ruleMasks i j weights).1 = eq
  inequalities : ne &&& (ruleMasks i j weights).2 = ne

/-- For each of the 36 unordered pairs in lexicographic order, the collision bits witnessing an
equal sum at an earlier pair. -/
def sumPrior : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 63, 1984, 30720, 229376, 786432, 1048576, 0, 2233785415240777728,
   34587645139212042240, 258254417039449915392, 885443715563828281344, 1180591620751771041792, 0,
   37138236596310030800104980480, 277298833252448229974117187584, 950738856865536788482687500288,
   1267651809154049051310250000384, 0, 18190786130200053386575080652275712,
   62368409589257325896828847950659584, 83157879452343101195771797267546112, 0,
   8474315251423553844597473145287344128, 11299087001898071792796630860383125504, 0,
   65133469868913451518515087649737277440, 0, 0]

/-- For each of the 28 strictly increasing pairs in lexicographic order, the collision bits
witnessing an equal positive difference at an earlier pair. -/
def diffPrior : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 1, 66, 2180, 37128, 336400, 1721376, 72057594040025152,
   2449958197360853120, 41793404543214551296, 378734714274371863040, 1938061049300514767872,
   2475882442059845062621136896, 44565883920183722978687586304, 406044720128879708784937672704,
   2079741249411808468880125345792, 2598723347004794869888870602801152,
   25986916557095365038720690522488832, 135131712566533831273213178312523776,
   2845561537250556307158268679918190592, 16990210076399184407113168220219506688,
   76515716017915676747148162369410039808]

/-- Reject when the maximum number of distinct sums is at most twice the minimum number of
distinct positive differences plus one. -/
def cardinalityCut (p n : Nat) : Bool :=
  decide (sumPrior.countP (fun m => m &&& p == 0) ≤
    2 * diffPrior.countP (fun m => m &&& n == m) + 1)

/-- Equalities of Conway’s set, in increasing point order. -/
def mainMask : Nat := 41541227088174058862715849216622594

/-- Equalities of the reflected Conway set, in increasing point order. -/
def reflectedMask : Nat := 23967642462404859295741326975430623232

/-- A derivation excluding a counterexample satisfying positive mask `p` and negative mask `n`.
A split discharges a bit by cases; an inference discharges consequences using a checked rule. -/
inductive Cut : Nat → Nat → Type where
  | clash (k : Nat) : Cut (1 <<< k) (1 <<< k)
  | conway : Cut mainMask 0
  | reflected : Cut reflectedMask 0
  | count (p n : Nat) (valid : cardinalityCut p n = true) : Cut p n
  | split (k : Nat) {p n q m : Nat} (left : Cut p n) (right : Cut q m) :
      Cut (without p (1 <<< k) ||| q) (n ||| without m (1 <<< k))
  | infer {a y z p n : Nat} (rule : Rule a y z) (tail : Cut p n) :
      Cut (without p y ||| a) (without n z)

end

end MetaMathlibExt.MSTDCardEight
