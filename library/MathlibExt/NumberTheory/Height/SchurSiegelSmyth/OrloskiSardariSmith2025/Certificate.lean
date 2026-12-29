/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.FourierNumerator
meta import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.FourierNumerator
meta import Lean.Elab.Term

/-!
# Integer certificate for the trace bound

The certificate bounds the Fourier sum by polynomial remainders and the logarithms by rational
tangents on intervals with dyadic endpoints.

## References

* [B. J. Orloski, N. Talebizadeh Sardari and A. Smith, *New Lower Bounds for the
  Schur-Siegel-Smyth Trace Problem* (Corollary 1.9)][OrloskiSardariSmithTrace].
* [D. Niedbala Giraudin, *A new lower bound for the Schur–Siegel–Smyth trace problem*
  (§3, auxiliary polynomials)][GiraudinTrace].
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

abbrev W : ℤ := 1000000000000
abbrev R : ℕ := 100000000
abbrev B : ℕ := 256

-- At the rational abscissa x/S, (U+iV)/d is its Cayley transform.
def unitParts (x : ℕ) : ℤ × ℤ × ℤ :=
  partsZ x

-- Precompute data, not evidence: the proof independently checks this integer against `numerator`.
local elab "traceOriginNumeral%" : term => return Lean.toExpr (numerator origin coefficientTree)

-- This proof-only literal must not be emitted as a decimal constant by the C backend.
noncomputable def originValue : ℤ := traceOriginNumeral%

-- Congruence modulo origin - x gives an upper bound from the residue at the interpolation point.
noncomputable def fourier (x : ℕ) : ℤ :=
  let d := (partsZ x).2.2 ^ 400
  let cap := 2 * W * d
  (cap - (cap - originValue) % (origin - x)) / d + 1

structure Box where
  left : ℤ
  right : ℤ
  err : ℕ
  den : ℕ

def polyBox (a b : ℕ) (pRev : List ℤ) : Box :=
  pRev.foldl (fun z c ↦
    let d := z.den * S
    ⟨a * z.left + c * d, b * z.right + c * d, b * z.err + (b - a) * (z.right - z.left).natAbs,
      d⟩) ⟨0, 0, 0, 1⟩

def tangent (l r d : ℕ) : ℕ × ℕ × ℕ :=
  let n := l + r
  let den := 2 * d
  let e := (n.log2 : ℤ) - den.log2
  let e := if n * 2 ^ (-e).toNat < den * 2 ^ e.toNat then e - 1 else e
  let A := 2 ^ e.toNat
  let C := 2 ^ (-e).toNat
  let k := min B ((2 * n * C * B + den * A) / (2 * den * A) - B)
  (e.toNat, (-e).toNat, k)

def logIndex (logs k : ℕ) : ℕ := (logs >>> (32 * k)) % 4294967296

def costs (logs : ℕ) (l r d : ℕ) : ℤ × ℤ :=
  let (up, dn, k) := tangent l r d
  let top := 2 ^ up * (B + k)
  let bot := 2 ^ dn * B
  let U : ℤ := (logIndex logs k : ℕ) + (up : ℤ) * 69314719 - (dn : ℤ) * 69314718 - R
  (U + ((l * R * bot + top * d - 1) / (top * d) : ℕ), U + ((r * R * bot + top * d - 1) /
      (top * d) : ℕ))

abbrev PolyRow := ℕ × ℕ × List ℤ

def logCosts (logs : ℕ) (ps : List PolyRow) (a b : ℕ) : ℤ × ℤ :=
  ps.foldl (fun q row ↦
    let (w, k, p) := row
    let z := polyBox a b p
    let c := costs logs z.left.natAbs (z.right.natAbs + z.err) (k * z.den)
    (q.1 + w * c.1, q.2 + w * c.2)) (0, 0)

def radius (a b : ℕ) := Nat.sqrt ((2 * max (a - S) (S - b)) ^ 2 + (3 * S) ^ 2)

def passes (x delta rad : ℕ) (cost four : ℤ) : Bool :=
  decide (((x : ℤ) * R * W * S - (1802035000000 * R + cost + (R : ℤ) * (169745664000 + four)) *
      (S : ℤ) ^ 2) * (rad : ℤ) ^ 3 ≥ 300 * (delta : ℤ) ^ 2 * R * W * (3 * (S : ℤ)) ^ 3)

noncomputable def check (logs : ℕ) (ps : List PolyRow) :
    ℕ → ℤ → List ℕ → ℕ → Bool
  | a, _, [], stop => a == stop
  | a, fa, b :: bs, stop =>
    let c := logCosts logs ps a b
    let fb := fourier b
    let rad := radius a b
    (a < b) && passes a (b - a) rad c.1 fa && passes b (b - a) rad c.2 fb &&
      check logs ps b fb bs stop

def logs : ℕ :=
  ([0x2929bc002359a3001d83da0017a8540011c707000bdfe80005f2ea00000001,
    0x56e2bb00513ea5004b95330045e65b00403213003a78500034b908002ef42f,
    0x83472b007dcc9000784ce80072c828006d3e470067af3c00621afd005c8180,
    0xae6a4f00a916de00a3bea7009e61a10098ffc300939904008e2d5c0088bcc1,
    0xd85dd100d32f6a00cdfc7e00c8c50500c388f800be484d00b902fe00b3b901,
    0x10131f200fc269f00f7170400f2031900ecead600e7ce3600e2ad2f00dd87ba,
    0x128f5ac01240b9f011f1d81011a2b4b011534f801103a7f010b3bdb01063903,
    0x14fb6d7014aec6301461e1201414bde013c75c101379bb40132bdb0012ddbb0,
    0x17582420170d5db016c25c7016772010162ba81015dff440159404101547d75,
    0x19a63ce0195d404019140ba018ca9ea01880f8f018371a2017ed020017a2b02,
    0x1be668601b9f20301b57a2901b0fef301ac805c01a7fe5f01a378f6019ef01d,
    0x1e194af01dd3a3501d8dc8901d47ba901d0178f01cbb03701c7459b01c2d7b7,
    0x203f7e001ffb64401fb719b01f729e201f2df1401ee912c01ea402701e5ebff,
    0x225990a02216f36021d4278021912cc0214e02c0210aa96020c720502083674,
    0x246808c02426d7d023e57a3023a3efa0236237f0232052e022de4010229bff7,
    0x266b63c0262b8fe025eb913025ab6760256b1260252a91d024e9e58024a90d3,
    0x286417502825923027e6e3f027a80c7027690b602729e0a026ea8be026ab0d0,
    0x2a5291f02a154e2029d7e2d0299a4fe0295c9520291eb24028e0a72028a2739,
    0x2c373b802bfb2c502bbef7402b829c102b461a902b0972a02acca4002a8fae8,
    0x2e1275d02dd78f602d9c84802d6155002d2600b02cea87502caee8d02c7324e,
    0x2fe49d302faad4402f70e8402f36d9002efca6502ec250002e87d5f02e4d37f,
    0x31ae08a0317552a0313c7ad03103811030ca6520309127003057c660301e433,
    0x336f0a6033375d4032ff8f9032c7a110328f91c032576160321f0fe031e69d0,
    0x3527f05034f1428034ba755034838890344c7c2034154fd033de039033a6972,
    0x36d903f036a34c90366d76e0363782b036016ff035cb3e703594ee20355e7ec,
    0x38828b20384dc1a03818dad037e3d6a037aeb4e03779757037441840370e9d2,
    0x3a24c82039f0e47039bce4603988c7f039548ef03920394038ebc6e038b7378,
    0x3bbff9d03b8cf4203b59d3203b2696a03af33e903abfcad03a8c3b403a588fc,
    0x3d545bd03d222cf03cefe3a03cbd7fc03c8b01203c5867c03c25b3803bf2e43,
    0x3ee227103eb0c8103e7f4f603e4dbd103e1c10e03dea4ac03db86aa03d86706,
    0x406991a04038fbd040084d303fd785b03fa6a5303f75ab903f4498c03f136ca,
    0x41eacf0041bafc20418b1130415b0e20412af2d040fabf4040ca7340409a0ec,
    0x421a8a0] : List ℕ).foldr (fun w acc ↦ w + (acc <<< 256)) 0

def polys : List PolyRow := [
  (505149578033, 1, [1, 0]),
  (378456584712, 1, [1, -1]),
  (148403872595, 1, [1, -3, 1]),
  (17815522406, 1, [1, -5, 6, -1]),
  (11689954125, 1, [1, -7, 13, -7, 1]),
  (9492739892, 1, [1, -2]),
  (13864613252, 1, [1, -7, 14, -8, 1]),
  (50675068, 1, [1, -9, 26, -29, 11, -1]),
  (5980773267, 1, [1, -9, 27, -33, 15, -2]),
  (637148863, 1, [1, -11, 46, -91, 85, -31, 2]),
  (1123786349, 1, [1, -9, 27, -31, 12, -1]),
  (41094910129, 1, [1, -6, 11, -7, 1]),
  (4280605915, 1, [1, -11, 46, -92, 89, -36, 4]),
  (9181078719, 1, [1, -9, 32, -57, 53, -24, 4]),
  (1187639445, 1, [1, -10, 36, -58, 43, -13, 1]),
  (700231641, 1, [1, -10, 37, -63, 50, -16, 1]),
  (52230934, 1, [1, -10, 35, -55, 40, -12, 1]),
  (123408283, 1, [1, -18, 134, -538, 1273, -1822, 1560, -766, 200, -24, 1]),
  (72986501, 1, [1, -18, 135, -549, 1320, -1920, 1662, -813, 206, -24, 1]),
  (9221280, 1, [1, -18, 134, -537, 1265, -1798, 1526, -743, 194, -24, 1]),
  (670448648, 1, [1, -9, 28, -35, 15, -1]),
  (535000000000, 12, [4, -8, 13])]

-- A panel records both its abscissae and the kernel check for them.
inductive Panels : ℕ → ℕ → Type where
  | block {a b : ℕ} (xs : List ℕ) (ok : check logs polys a (fourier a) xs b = true) :
      Panels a b
  | join {a b c : ℕ} : Panels a b → Panels b c → Panels a c

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
