/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Affine classes of sums of three thirteenth roots of unity

The three-element subsets of $\mathbb F_{13}$ fall into three orbits under the affine maps
$x\mapsto ux+v$, $u\ne0$. For each orbit representative the module determines the minimal
polynomial of the squared absolute value of the corresponding sum of three powers of a primitive
thirteenth root of unity. The main theorem is stated at the end.
-/

namespace MetaMathlibExt
namespace ThirteenTriples
open Polynomial
noncomputable section
/-- Residues modulo 13, used as exponents of a primitive thirteenth root of unity. -/
public abbrev R := ZMod 13
/-- Ordered triples of residues modulo 13. -/
public abbrev T := R × R × R
/-- The third entries $2,3,4$ of the orbit representatives $\{0,1,2\},\{0,1,3\},\{0,1,4\}$. -/
public def family : Fin 3 → R := ![2,3,4]
/-- The orbit representative $(0,1,k)$, where $k$ is entry `j` of `family`. -/
public def base (j : Fin 3) : T := (0,1,family j)
/-- Apply the affine map $x\mapsto ux+v$, where $g=(u,v)$, to each entry of a triple. -/
public def affine (g : R × R) (s : T) : T := (g.1 * s.1 + g.2, g.1 * s.2.1 + g.2, g.1 * s.2.2 + g.2)
/-- The set of entries of a triple. -/
public def support (s : T) : Finset R := {s.1,s.2.1,s.2.2}
/-- The entries of the triple, read as integers in $[0,13)$, are strictly increasing. -/
public abbrev increasing (t : T) := t.1.val<t.2.1.val ∧ t.2.1.val<t.2.2.val
/-- The entries of `t` form the image of the entries of `base j` under some affine map
$x\mapsto ux+v$ with $u\ne0$. -/
public abbrev hit (t : T) (j : Fin 3) := ∃ g:R×R,g.1≠0 ∧ support t=support (affine g (base j))
private def codePart0 : Array ℕ := #[15,16,17,18,19,20,21,22,23,24,25,29,30,31,32,33,34,35,36,
    37,38,43,44,45,46,47,48,49,
    50,51,57,58,59,60,61,62,63,64,71,72,73,74,75,76,77,85,86,87,88,89,90,99,100,101,102,
    103,113,114,115,116,127,128,129,141]
private def codePart1 : Array ℕ := #[142,155,198,199,200,201,202,203,204,205,206,207,212,213,
    214,215,216,217,218,219,220,
    226,227,228,229,230,231,232,233,240,241,242,243,244,245,246,254,255,256,257,258,259,
    268,269,270,271,272,282,283,284,285,296,297,298,310,311,324,381,382,383,384,385,386,
    387]
private def codePart2 : Array ℕ := #[388,389,395,396,397,398,399,400,401,402,409,410,411,412,
    413,414,415,423,424,425,426,
    427,428,437,438,439,440,441,451,452,453,454,465,466,467,479,480,493,564,565,566,567,
    568,569,570,571,578,579,580,581,582,583,584,592,593,594,595,596,597,606,607,608,609,
    610]
private def codePart3 : Array ℕ := #[620,621,622,623,634,635,636,648,649,662,747,748,749,750,
    751,752,753,761,762,763,764,
    765,766,775,776,777,778,779,789,790,791,792,803,804,805,817,818,831,930,931,932,933,
    934,935,944,945,946,947,948,958,959,960,961,972,973,974,986,987,1000,1113,1114,1115,
    1116,1117]
private def codePart4 : Array ℕ := #[1127,1128,1129,1130,1141,1142,1143,1155,1156,1169,1296,
    1297,1298,1299,1310,1311,1312,
    1324,1325,1338,1479,1480,1481,1493,1494,1507,1662,1663,1676,1845]
private def code (n : ℕ) : ℕ := ((#[codePart0,codePart1,codePart2,codePart3,
    codePart4] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def kindPart0 : Array ℕ := #[0,1,2,1,1,0,1,1,2,1,0,1,0,1,1,2,2,1,1,0,1,2,1,0,1,0,1,0,
    1,2,1,1,1,0,0,1,1,1,1,2,0,0,0,
    2,1,0,2,1,1,2,0,1,1,0,1,1,1,1,1,1,2,0,2,1]
private def kindPart1 : Array ℕ := #[1,0,0,1,2,1,1,0,1,1,2,1,1,0,1,1,2,2,1,1,0,2,1,0,1,0,1,0,
    1,1,1,1,0,0,1,1,1,2,0,0,0,2,0,
    2,1,1,2,1,1,0,1,1,1,1,2,0,1,0,1,2,1,1,0,1]
private def kindPart2 : Array ℕ := #[1,2,1,0,1,1,2,2,1,1,2,1,0,1,0,1,0,1,1,1,0,0,1,1,2,0,0,0,
    0,2,1,1,1,1,0,1,1,2,0,1,2,1,1,
    0,1,1,1,0,1,1,2,2,1,2,1,0,1,0,1,1,1,1,0,0]
private def kindPart3 : Array ℕ := #[1,2,0,0,0,2,1,1,1,1,0,1,2,1,1,0,1,1,0,1,1,2,2,2,1,0,1,0,
    1,1,1,0,1,2,0,0,2,1,0,1,2,1,1,
    0,1,0,1,1,2,2,1,0,1,1,1,1,1,2,0,0,1,2,1,1]
private def kindPart4 : Array ℕ := #[1,0,1,1,2,1,0,1,1,1,0,1,2,1,1,0,1,2,1,1,0,1,2,1,0,2,0,1,1,0]
private def kind (n : ℕ) : ℕ := ((#[kindPart0,kindPart1,kindPart2,kindPart3,
    kindPart4] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def idxPart0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,0,0,
    0,11,12,13,14,15,16,17,18,19,
    20,0,0,0,0,21,22,23,24,25,26,27,28,29,0,0,0,0,0,30,31,32,33,34,35,36]
private def idxPart1 : Array ℕ := #[37,0,0,0,0,0,0,38,39,40,41,42,43,44,0,0,0,0,0,0,0,45,46,
    47,48,49,50,0,0,0,0,0,0,0,0,
    51,52,53,54,55,0,0,0,0,0,0,0,0,0,56,57,58,59,0,0,0,0,0,0,0,0,0,0,60]
private def idxPart2 : Array ℕ := #[61,62,0,0,0,0,0,0,0,0,0,0,0,63,64,0,0,0,0,0,0,0,0,0,0,0,0,
    65,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart3 : Array ℕ := #[0,0,0,0,0,0,66,67,68,69,70,71,72,73,74,75,0,0,0,0,76,77,
    78,79,80,81,82,83,84,0,0,0,0,
    0,85,86,87,88,89,90,91,92,0,0,0,0,0,0,93,94,95,96,97,98,99,0,0,0,0,0,0,0,100,101]
private def idxPart4 : Array ℕ := #[102,103,104,105,0,0,0,0,0,0,0,0,106,107,108,109,110,0,0,0,
    0,0,0,0,0,0,111,112,113,114,
    0,0,0,0,0,0,0,0,0,0,115,116,117,0,0,0,0,0,0,0,0,0,0,0,118,119,0,0,0,0,0,0,0,0]
private def idxPart5 : Array ℕ := #[0,0,0,0,120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,121,122,123]
private def idxPart6 : Array ℕ := #[124,125,126,127,128,129,0,0,0,0,0,130,131,132,133,134,135,
    136,137,0,0,0,0,0,0,138,139,
    140,141,142,143,144,0,0,0,0,0,0,0,145,146,147,148,149,150,0,0,0,0,0,0,0,0,151,152,153,
    154,155,0,0,0,0,0,0]
private def idxPart7 : Array ℕ := #[0,0,0,156,157,158,159,0,0,0,0,0,0,0,0,0,0,160,161,162,0,0,
    0,0,0,0,0,0,0,0,0,163,164,0,
    0,0,0,0,0,0,0,0,0,0,0,165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart8 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,166,167,168,169,170,171,172,173,0,0,0,0]
private def idxPart9 : Array ℕ := #[0,0,174,175,176,177,178,179,180,0,0,0,0,0,0,0,181,182,183,
    184,185,186,0,0,0,0,0,0,0,0,
    187,188,189,190,191,0,0,0,0,0,0,0,0,0,192,193,194,195,0,0,0,0,0,0,0,0,0,0,196,197,198,
    0,0,0]
private def idxPart10 : Array ℕ := #[0,0,0,0,0,0,0,0,199,200,0,0,0,0,0,0,0,0,0,0,0,0,201,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    202,203,204,205,206,207,208,0,0,0,0,0,0,0,209,210,211,212,213,214,0]
private def idxPart12 : Array ℕ := #[0,0,0,0,0,0,0,215,216,217,218,219,0,0,0,0,0,0,0,0,0,220,
    221,222,223,0,0,0,0,0,0,0,0,0,
    0,224,225,226,0,0,0,0,0,0,0,0,0,0,0,227,228,0,0,0,0,0,0,0,0,0,0,0,0,229]
private def idxPart13 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart14 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,230,231,232,233,
    234,235,0,0,0,0,0,0,0,0,236,237,238,239,240,0,0,0,0,0,0,0,0,0,241,242]
private def idxPart15 : Array ℕ := #[243,244,0,0,0,0,0,0,0,0,0,0,245,246,247,0,0,0,0,0,0,0,0,
    0,0,0,248,249,0,0,0,0,0,0,0,0,
    0,0,0,0,250,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart16 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart17 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,251,
    252,253,254,255,0,0,0,0,0,0,0,0,
    0,256,257,258,259,0,0,0,0,0,0,0,0,0,0,260,261,262,0,0,0,0,0,0,0,0]
private def idxPart18 : Array ℕ := #[0,0,0,263,264,0,0,0,0,0,0,0,0,0,0,0,0,265,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart19 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart20 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,266,267,268,269,0,0,0,0,
    0,0,0,0,0,0,270,271,272,0,0,0,
    0,0,0,0,0,0,0,0,273,274,0,0,0,0,0,0,0,0,0,0,0,0,275,0,0,0,0,0]
private def idxPart21 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart22 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart23 : Array ℕ := #[0,0,0,0,0,0,0,276,277,278,0,0,0,0,0,0,0,0,0,0,0,279,280,
    0,0,0,0,0,0,0,0,0,0,0,0,281,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart24 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart25 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,282,283]
private def idxPart26 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,284,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart28 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,285,0,0,0,0,0,0,0,0,0,0]
private def idxPart29 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart30 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart31 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart32 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart33 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idxPart34 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def idx (n : ℕ) : ℕ := ((#[idxPart0,idxPart1,idxPart2,idxPart3,idxPart4,idxPart5,
    idxPart6,idxPart7,idxPart8,
    idxPart9,idxPart10,idxPart11,idxPart12,idxPart13,idxPart14,idxPart15,idxPart16,
    idxPart17,idxPart18,idxPart19,idxPart20,idxPart21,idxPart22,idxPart23,idxPart24,
    idxPart25,idxPart26,idxPart27,idxPart28,idxPart29,idxPart30,idxPart31,idxPart32,
    idxPart33,idxPart34] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def witPart0 : Array ℕ := #[158,13,121,53,97,91,86,117,157,157,157,159,147,65,26,145,
    80,145,106,145,25,160,109,
    136,133,104,39,133,76,120,121,149,43,125,121,130,37,52,78,85,109,117,114,143,96,97,
    151,139,49,78,103,91,33,130,143,85,61,73,104,129,117,143,156,23]
private def witPart1 : Array ℕ := #[156,156,159,14,122,54,98,92,87,118,158,158,160,148,66,27,
    146,81,146,107,146,161,110,
    137,134,105,40,134,77,122,150,44,126,122,131,38,79,86,110,118,115,144,98,152,140,50,
    79,92,34,131,144,62,74,105,118,144,24,160,15,123,55,99,93,88]
private def witPart2 : Array ℕ := #[119,159,161,149,67,28,147,82,147,108,162,111,138,135,106,
    41,135,123,151,45,127,123,
    132,80,87,111,119,116,99,153,141,51,93,35,132,63,75,119,161,16,124,56,100,94,89,120,
    162,150,68,29,148,83,148,163,112,139,136,107,42,124,152,46,128,124]
private def witPart3 : Array ℕ := #[81,88,112,120,100,154,142,94,36,64,162,17,125,57,101,95,
    90,163,151,69,30,149,84,164,
    113,140,137,108,125,153,47,129,82,89,113,101,155,95,163,18,126,58,102,96,164,152,70,
    31,150,165,114,141,138,126,154,48,83,90,102,164,19,127,59,103]
private def witPart4 : Array ℕ := #[165,153,71,32,166,115,142,127,155,84,165,20,128,60,166,
    154,72,167,116,128,166,21,129,
    167,155,168,167,22,168,168]
private def wit (n : ℕ) : ℕ := ((#[witPart0,witPart1,witPart2,witPart3,witPart4] : Array
    (Array ℕ))[n/64]!).getD (n%64) 0
/-- Entry `i` of a table of 286 triples, decoded in base 13 from the private table `code`. -/
public def triple (i : Fin 286) : T := let n:=code i.val; ((n/169:ℕ),(n/13%13:ℕ),(n%13:ℕ))
/-- The orbit label in `Fin 3` recorded for entry `i` of the table of triples. -/
public def tag (i : Fin 286) := Fin.ofNat 3 (kind i.val)
private def key (t : T) := Fin.ofNat 286 (idx (169*t.1.val+13*t.2.1.val+t.2.2.val))
private def g (i : Fin 286) : R×R := (((wit i.val/13):ℕ),((wit i.val%13):ℕ))
set_option maxHeartbeats 900000 in
-- The enumeration checks the ordered residues and the distinct triples.
private lemma enum (t : T) : increasing t ↔ ∃! i,triple i=t := by
  constructor
  · intro h; obtain ⟨x,y,z⟩:=t
    have e:=(by decide +kernel : ∀ x y z:R,increasing (x,y,z) → triple (key (x,y,z))=(x,y,
      z)) x y z h
    exact ⟨_,e,fun j eq => (by decide +kernel : ∀ i j,triple i=triple j → i=j) _ _
      (eq.trans e.symm)⟩
  · rintro ⟨i,rfl,_⟩; exact (by decide +kernel : ∀ i,increasing (triple i)) i
private def recognise (v : Finset R) :=
  let l : List ℕ := (List.range 13).filter (fun n : ℕ => decide (((n : ℕ) : R) ∈ v))
  let atR (j : ℕ) : R := ((l.getD j 0 : ℕ) : R)
  tag (key (atR 0, atR 1, atR 2))
private lemma orbit (i : Fin 286) (j : Fin 3) : hit (triple i) j ↔ tag i=j := by
  constructor
  · rintro ⟨u,hu,e⟩
    have left:=(by decide +kernel : ∀ i:Fin 286,recognise (support (triple i))=tag i) i
    have right:=(by decide +kernel : ∀ (u:R×R) (j:Fin 3),u.1≠0 →
      recognise (support (affine u (base j)))=j) u j hu
    exact left.symm.trans ((congrArg recognise e).trans right)
  · rintro rfl
    exact ⟨g i,(by decide +kernel : ∀ i,(g i).1≠0 ∧ support (triple i)=support (affine (g i)
      (base (tag i)))) i⟩
private abbrev K := ZMod 2
private lemma two : (2:K[X])=0 := by
  have e:=congrArg (C:K→+*K[X]) (show (2:K)=0 by decide); simpa only [map_ofNat,map_zero] using e
/-- The sextic $X^6-15X^5+71X^4-124X^3+83X^2-18X+1$ over a commutative ring. -/
public def f0 (A : Type*) [CommRing A] : A[X] := X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1
private lemma bz0_1 : IsCoprime (1:K[X]) (f0 K) := by
  refine ⟨1,0,?_⟩; unfold f0
  calc (1:K[X])*(1)+(0)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) = 1+(2:K[X])*(0) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_2 : IsCoprime (X:K[X]) (f0 K) := by
  refine ⟨X^5+X^4+X^3+X,1,?_⟩; unfold f0
  calc (X^5+X^4+X^3+X:K[X])*(X)+(1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^6-7*X^5+36*X^4-62*X^3+42*X^2-9*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_3 : IsCoprime (X+1:K[X]) (f0 K) := by
  refine ⟨X^5+X^3+X^2,1,?_⟩; unfold f0
  calc (X^5+X^3+X^2:K[X])*(X+1)+(1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^6-7*X^5+36*X^4-61*X^3+42*X^2-9*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_4 : IsCoprime (X^2:K[X]) (f0 K) := by
  refine ⟨X^4+X^3+X^2+1,1,?_⟩; unfold f0
  calc (X^4+X^3+X^2+1:K[X])*(X^2)+(1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^6-7*X^5+36*X^4-62*X^3+42*X^2-9*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_5 : IsCoprime (X^2+1:K[X]) (f0 K) := by
  refine ⟨X^5+X^4+X^2+X+1,X,?_⟩; unfold f0
  calc (X^5+X^4+X^2+X+1:K[X])*(X^2+1)+(X)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^7-7*X^6+36*X^5-61*X^4+42*X^3-8*X^2+X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_6 : IsCoprime (X^2+X:K[X]) (f0 K) := by
  refine ⟨X^4+X^2+X,1,?_⟩; unfold f0
  calc (X^4+X^2+X:K[X])*(X^2+X)+(1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^6-7*X^5+36*X^4-61*X^3+42*X^2-9*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_7 : IsCoprime (X^2+X+1:K[X]) (f0 K) := by
  refine ⟨X^5+X^4+X,X+1,?_⟩; unfold f0
  calc (X^5+X^4+X:K[X])*(X^2+X+1)+(X+1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^7-6*X^6+29*X^5-26*X^4-20*X^3+33*X^2-8*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_8 : IsCoprime (X^3:K[X]) (f0 K) := by
  refine ⟨X^5+X^4+X^2,X^2+1,?_⟩; unfold f0
  calc (X^5+X^4+X^2:K[X])*(X^3)+(X^2+1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^8-7*X^7+36*X^6-69*X^5+77*X^4-71*X^3+42*X^2-9*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_9 : IsCoprime (X^3+1:K[X]) (f0 K) := by
  refine ⟨X^5+X^4+X^3+X^2+1,X^2,?_⟩; unfold f0
  calc (X^5+X^4+X^3+X^2+1:K[X])*(X^3+1)+(X^2)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^8-7*X^7+36*X^6-61*X^5+42*X^4-8*X^3+X^2) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_10 : IsCoprime (X^3+X:K[X]) (f0 K) := by
  refine ⟨X^5+1,X^2+X+1,?_⟩; unfold f0
  calc (X^5+1:K[X])*(X^3+X)+(X^2+X+1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^8-7*X^7+29*X^6-34*X^5+15*X^4-29*X^3+33*X^2-8*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_11 : IsCoprime (X^3+X+1:K[X]) (f0 K) := by
  refine ⟨X^3+X^2,1,?_⟩; unfold f0
  calc (X^3+X^2:K[X])*(X^3+X+1)+(1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^6-7*X^5+36*X^4-61*X^3+42*X^2-9*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_12 : IsCoprime (X^3+X^2:K[X]) (f0 K) := by
  refine ⟨X^3+X+1,1,?_⟩; unfold f0
  calc (X^3+X+1:K[X])*(X^3+X^2)+(1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^6-7*X^5+36*X^4-61*X^3+42*X^2-9*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_13 : IsCoprime (X^3+X^2+1:K[X]) (f0 K) := by
  refine ⟨X^5,X^2+1,?_⟩; unfold f0
  calc (X^5:K[X])*(X^3+X^2+1)+(X^2+1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^8-7*X^7+36*X^6-69*X^5+77*X^4-71*X^3+42*X^2-9*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_14 : IsCoprime (X^3+X^2+X:K[X]) (f0 K) := by
  refine ⟨X^4+X^3+1,X+1,?_⟩; unfold f0
  calc (X^4+X^3+1:K[X])*(X^3+X^2+X)+(X+1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*X+1) =
    1+(2:K[X])*(X^7-6*X^6+29*X^5-26*X^4-20*X^3+33*X^2-8*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz0_15 : IsCoprime (X^3+X^2+X+1:K[X]) (f0 K) := by
  refine ⟨X^5+X^4+X^3+X^2+X,X^2+X+1,?_⟩; unfold f0
  calc (X^5+X^4+X^3+X^2+X:K[X])*(X^3+X^2+X+1)+(X^2+X+1)*(X^6-15*X^5+71*X^4-124*X^3+83*X^2-18*
      X+1) = 1+(2:K[X])*(X^8-6*X^7+30*X^6-32*X^5+17*X^4-28*X^3+34*X^2-8*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma gcd0 (a b c d : K) : (C a+C b*X^1+C c*X^2+C d*X^3=0) ∨ IsCoprime
    (C a+C b*X^1+C c*X^2+C d*X^3) (f0 K) := by
  rcases (by decide : ∀ x:K,x=0 ∨ x=1) a with rfl|rfl
  all_goals rcases (by decide : ∀ x:K,x=0 ∨ x=1) b with rfl|rfl
  all_goals rcases (by decide : ∀ x:K,x=0 ∨ x=1) c with rfl|rfl
  all_goals rcases (by decide : ∀ x:K,x=0 ∨ x=1) d with rfl|rfl
  · left; simp
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_8
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_4
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_12
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_2
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_10
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_6
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_14
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_1
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_9
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_5
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_13
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_3
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_11
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_7
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz0_15
private lemma irr0 : Irreducible (f0 ℚ) := by
  have mon (R:Type) [CommRing R] [Nontrivial R] : (f0 R).Monic := by unfold f0; monicity!
  have degK : (f0 K).natDegree=6 := by unfold f0; compute_degree!
  have irr : Irreducible (f0 K) := by
    apply ((mon K).irreducible_iff_degree_lt (fun e => by rw [e,natDegree_one] at degK; omega)).mpr
    intro q h dv
    have qdeg : q.natDegree<4 := by
      rw [degK] at h; exact Nat.lt_succ_of_le (natDegree_le_of_degree_le h)
    have qeq:=q.as_sum_range_C_mul_X_pow' qdeg
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one] at qeq
    rcases gcd0 (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3) with e|e
    · rw [qeq,e] at dv; exact False.elim ((mon K).ne_zero (zero_dvd_iff.mp dv))
    · rw [←qeq] at e; exact e.isUnit_of_dvd dv
  have zi : Irreducible (f0 ℤ) := by
    apply (mon ℤ).irreducible_of_irreducible_map (Int.castRingHom K); simpa [f0,map_ofNat] using irr
  simpa [f0,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (mon ℤ).isPrimitive).mp zi
/-- The sextic $X^6-15X^5+84X^4-228X^3+317X^2-213X+53$ over a commutative ring. -/
public def f1 (A : Type*) [CommRing A] : A[X] := X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53
private lemma bz1_1 : IsCoprime (1:K[X]) (f1 K) := by
  refine ⟨1,0,?_⟩; unfold f1
  calc (1:K[X])*(1)+(0)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) = 1+(2:K[X])*(0) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_2 : IsCoprime (X:K[X]) (f1 K) := by
  refine ⟨X^5+X^4+X+1,1,?_⟩; unfold f1
  calc (X^5+X^4+X+1:K[X])*(X)+(1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^6-7*X^5+42*X^4-114*X^3+159*X^2-106*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_3 : IsCoprime (X+1:K[X]) (f1 K) := by
  refine ⟨X^5+X,1,?_⟩; unfold f1
  calc (X^5+X:K[X])*(X+1)+(1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^6-7*X^5+42*X^4-114*X^3+159*X^2-106*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_4 : IsCoprime (X^2:K[X]) (f1 K) := by
  refine ⟨X^5+X^3+X,X+1,?_⟩; unfold f1
  calc (X^5+X^3+X:K[X])*(X^2)+(X+1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^7-7*X^6+35*X^5-72*X^4+45*X^3+52*X^2-80*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_5 : IsCoprime (X^2+1:K[X]) (f1 K) := by
  refine ⟨X^4+X^3+X^2+X,1,?_⟩; unfold f1
  calc (X^4+X^3+X^2+X:K[X])*(X^2+1)+(1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^6-7*X^5+43*X^4-113*X^3+159*X^2-106*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_6 : IsCoprime (X^2+X:K[X]) (f1 K) := by
  refine ⟨X^4+1,1,?_⟩; unfold f1
  calc (X^4+1:K[X])*(X^2+X)+(1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^6-7*X^5+42*X^4-114*X^3+159*X^2-106*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_7 : IsCoprime (X^2+X+1:K[X]) (f1 K) := by
  refine ⟨X^5+X^4+X^3,X+1,?_⟩; unfold f1
  calc (X^5+X^4+X^3:K[X])*(X^2+X+1)+(X+1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^7-6*X^6+36*X^5-71*X^4+45*X^3+52*X^2-80*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_8 : IsCoprime (X^3:K[X]) (f1 K) := by
  refine ⟨X^4+X^2+1,X+1,?_⟩; unfold f1
  calc (X^4+X^2+1:K[X])*(X^3)+(X+1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^7-7*X^6+35*X^5-72*X^4+45*X^3+52*X^2-80*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_9 : IsCoprime (X^3+1:K[X]) (f1 K) := by
  refine ⟨X^5+X^4+X^2+1,X^2,?_⟩; unfold f1
  calc (X^5+X^4+X^2+1:K[X])*(X^3+1)+(X^2)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^8-7*X^7+42*X^6-113*X^5+159*X^4-106*X^3+27*X^2) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_10 : IsCoprime (X^3+X:K[X]) (f1 K) := by
  refine ⟨X^3+X^2+X+1,1,?_⟩; unfold f1
  calc (X^3+X^2+X+1:K[X])*(X^3+X)+(1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^6-7*X^5+43*X^4-113*X^3+159*X^2-106*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_11 : IsCoprime (X^3+X+1:K[X]) (f1 K) := by
  refine ⟨X^4+X^3+X^2+1,X,?_⟩; unfold f1
  calc (X^4+X^3+X^2+1:K[X])*(X^3+X+1)+(X)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^7-7*X^6+43*X^5-113*X^4+160*X^3-106*X^2+27*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_12 : IsCoprime (X^3+X^2:K[X]) (f1 K) := by
  refine ⟨X^5+X^4+X^3+X+1,X^2+X+1,?_⟩; unfold f1
  calc (X^5+X^4+X^3+X+1:K[X])*(X^3+X^2)+(X^2+X+1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+
      53) = 1+(2:K[X])*(X^8-6*X^7+36*X^6-79*X^5+87*X^4-61*X^3+79*X^2-80*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_13 : IsCoprime (X^3+X^2+1:K[X]) (f1 K) := by
  refine ⟨X^5+X^4+X^2+X+1,X^2+X,?_⟩; unfold f1
  calc (X^5+X^4+X^2+X+1:K[X])*(X^3+X^2+1)+(X^2+X)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+
      53) = 1+(2:K[X])*(X^8-6*X^7+35*X^6-71*X^5+46*X^4+53*X^3-79*X^2+27*X) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_14 : IsCoprime (X^3+X^2+X:K[X]) (f1 K) := by
  refine ⟨X^4+X^3+X^2,X+1,?_⟩; unfold f1
  calc (X^4+X^3+X^2:K[X])*(X^3+X^2+X)+(X+1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^7-6*X^6+36*X^5-71*X^4+45*X^3+52*X^2-80*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz1_15 : IsCoprime (X^3+X^2+X+1:K[X]) (f1 K) := by
  refine ⟨X^3+X,1,?_⟩; unfold f1
  calc (X^3+X:K[X])*(X^3+X^2+X+1)+(1)*(X^6-15*X^5+84*X^4-228*X^3+317*X^2-213*X+53) =
    1+(2:K[X])*(X^6-7*X^5+43*X^4-113*X^3+159*X^2-106*X+26) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma gcd1 (a b c d : K) : (C a+C b*X^1+C c*X^2+C d*X^3=0) ∨ IsCoprime
    (C a+C b*X^1+C c*X^2+C d*X^3) (f1 K) := by
  rcases (by decide : ∀ x:K,x=0 ∨ x=1) a with rfl|rfl
  all_goals rcases (by decide : ∀ x:K,x=0 ∨ x=1) b with rfl|rfl
  all_goals rcases (by decide : ∀ x:K,x=0 ∨ x=1) c with rfl|rfl
  all_goals rcases (by decide : ∀ x:K,x=0 ∨ x=1) d with rfl|rfl
  · left; simp
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_8
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_4
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_12
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_2
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_10
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_6
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_14
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_1
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_9
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_5
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_13
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_3
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_11
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_7
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz1_15
private lemma irr1 : Irreducible (f1 ℚ) := by
  have mon (R:Type) [CommRing R] [Nontrivial R] : (f1 R).Monic := by unfold f1; monicity!
  have degK : (f1 K).natDegree=6 := by unfold f1; compute_degree!
  have irr : Irreducible (f1 K) := by
    apply ((mon K).irreducible_iff_degree_lt (fun e => by rw [e,natDegree_one] at degK; omega)).mpr
    intro q h dv
    have qdeg : q.natDegree<4 := by
      rw [degK] at h; exact Nat.lt_succ_of_le (natDegree_le_of_degree_le h)
    have qeq:=q.as_sum_range_C_mul_X_pow' qdeg
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one] at qeq
    rcases gcd1 (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3) with e|e
    · rw [qeq,e] at dv; exact False.elim ((mon K).ne_zero (zero_dvd_iff.mp dv))
    · rw [←qeq] at e; exact e.isUnit_of_dvd dv
  have zi : Irreducible (f1 ℤ) := by
    apply (mon ℤ).irreducible_of_irreducible_map (Int.castRingHom K); simpa [f1,map_ofNat] using irr
  simpa [f1,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (mon ℤ).isPrimitive).mp zi
/-- The quadratic $X^2-5X+3$ over a commutative ring. -/
public def f2 (A : Type*) [CommRing A] : A[X] := X^2-5*X+3
private lemma bz2_1 : IsCoprime (1:K[X]) (f2 K) := by
  refine ⟨1,0,?_⟩; unfold f2
  calc (1:K[X])*(1)+(0)*(X^2-5*X+3) = 1+(2:K[X])*(0) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz2_2 : IsCoprime (X:K[X]) (f2 K) := by
  refine ⟨X+1,1,?_⟩; unfold f2
  calc (X+1:K[X])*(X)+(1)*(X^2-5*X+3) = 1+(2:K[X])*(X^2-2*X+1) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma bz2_3 : IsCoprime (X+1:K[X]) (f2 K) := by
  refine ⟨X,1,?_⟩; unfold f2
  calc (X:K[X])*(X+1)+(1)*(X^2-5*X+3) = 1+(2:K[X])*(X^2-2*X+1) := by ring
       _ = 1 := by rw [two,zero_mul,add_zero]
private lemma gcd2 (a b : K) : (C a+C b*X^1=0) ∨ IsCoprime (C a+C b*X^1) (f2 K) := by
  rcases (by decide : ∀ x:K,x=0 ∨ x=1) a with rfl|rfl
  all_goals rcases (by decide : ∀ x:K,x=0 ∨ x=1) b with rfl|rfl
  · left; simp
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz2_2
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz2_1
  · right; simpa only [map_zero,map_one,zero_mul,one_mul,pow_one,add_zero,zero_add,add_comm,
    add_left_comm,add_assoc] using bz2_3
private lemma irr2 : Irreducible (f2 ℚ) := by
  have mon (R:Type) [CommRing R] [Nontrivial R] : (f2 R).Monic := by unfold f2; monicity!
  have degK : (f2 K).natDegree=2 := by unfold f2; compute_degree!
  have irr : Irreducible (f2 K) := by
    apply ((mon K).irreducible_iff_degree_lt (fun e => by rw [e,natDegree_one] at degK; omega)).mpr
    intro q h dv
    have qdeg : q.natDegree<2 := by
      rw [degK] at h; exact Nat.lt_succ_of_le (natDegree_le_of_degree_le h)
    have qeq:=q.as_sum_range_C_mul_X_pow' qdeg
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one] at qeq
    rcases gcd2 (q.coeff 0) (q.coeff 1) with e|e
    · rw [qeq,e] at dv; exact False.elim ((mon K).ne_zero (zero_dvd_iff.mp dv))
    · rw [←qeq] at e; exact e.isUnit_of_dvd dv
  have zi : Irreducible (f2 ℤ) := by
    apply (mon ℤ).irreducible_of_irreducible_map (Int.castRingHom K); simpa [f2,map_ofNat] using irr
  simpa [f2,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (mon ℤ).isPrimitive).mp zi
/-- The product $(1+z+z^k)(1+z^{12}+z^{13-k})$, where $k$ is entry `j` of `family`. -/
public def B (j : Fin 3) (z : ℂ) := (1+z+z^(family j).val)*(1+z^12+z^(13-(family j).val))
/-- The three polynomials `f0`, `f1`, `f2` over $\mathbb Q$, indexed like `family`. -/
public def f : Fin 3 → ℚ[X] := ![f0 ℚ,f1 ℚ,f2 ℚ]
private lemma minimum (j : Fin 3) (z : ℂ) (hz : IsPrimitiveRoot z 13) : f j=minpoly ℚ (B j z) := by
  have rel:=hz.geom_sum_eq_zero (by decide : 1<13); norm_num [Finset.sum_range_succ] at rel
  fin_cases j
  · change f0 ℚ=minpoly ℚ ((1+z+z^2)*(1+z^12+z^11))
    have eq :
      (1+z+z^2)*(1+z^12+z^11)=-z^11-2*z^10-2*z^9-2*z^8-2*z^7-2*z^6-2*z^5-2*z^4-2*z^3-z^2+1 := by
      linear_combination (z^2+z)*rel
    rw [eq]; apply minpoly.eq_of_irreducible_of_monic irr0
    · simp only [f0,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X]
      linear_combination
        (z^54+11*z^53+60*z^52+220*z^51+620*z^50+1452*z^49+2972*z^48+5500*z^47+9420*z^46+15174*
            z^45+23226*z^44+33981*z^43+47701*z^42+64461*z^41+84119*z^40+106280*z^39+130280*
            z^38+155192*z^37+179847*z^36+202925*z^35+223135*z^34+239335*z^33+250537*z^32+
            255983*z^31+255293*z^30+248517*z^29+236125*z^28+218979*z^27+198188*z^26+174882*
            z^25+150178*z^24+125307*z^23+101497*z^22+79697*z^21+60513*z^20+44257*z^19+30950*
            z^18+20426*z^17+12519*z^16+7023*z^15+3505*z^14+1382*z^13+184*z^12-384*z^11-559*
            z^10-515*z^9-341*z^8-142*z^7-22*z^6+6*z^5+2*z^4+9*z^3+9*z^2+z-1)*rel
    · unfold f0; monicity!
  · change f1 ℚ=minpoly ℚ ((1+z+z^3)*(1+z^12+z^10))
    have eq : (1+z+z^3)*(1+z^12+z^10)=-z^9-z^8-z^7-z^6-z^5-z^4+2 := by
      linear_combination (z^3-z^2+2*z-1)*rel
    rw [eq]; apply minpoly.eq_of_irreducible_of_monic irr1
    · simp only [f1,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
      linear_combination
        (z^42+5*z^41+15*z^40+35*z^39+70*z^38+126*z^37+204*z^36+300*z^35+405*z^34+508*z^33+593*
            z^32+639*z^31+635*z^30+581*z^29+488*z^28+363*z^27+224*z^26+100*z^25+5*z^24-56*
            z^23-93*z^22-101*z^21-87*z^20-73*z^19-57*z^18-46*z^17-31*z^16-21*z^15-16*z^14-4*
            z^13+z^12+5*z^11+4*z^10+5*z^9+5*z^8+z^4+z-1)*rel
    · unfold f1; monicity!
  · change f2 ℚ=minpoly ℚ ((1+z+z^4)*(1+z^12+z^9))
    have eq : (1+z+z^4)*(1+z^12+z^9)=-z^11-z^8-z^7-z^6-z^5-z^2+2 := by
      linear_combination (z^4-z^3+2*z-1)*rel
    rw [eq]; apply minpoly.eq_of_irreducible_of_monic irr2
    · simp only [f2,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
      linear_combination (z^10-z^9+2*z^7+z^4-z^3+z^2+3*z-3)*rel
    · unfold f2; monicity!
private lemma normEq (j : Fin 3) (z : ℂ) (h : IsPrimitiveRoot z 13) :
    B j z=(Complex.normSq (1+z+z^(family j).val):ℂ) := by
  rw [←Complex.mul_conj]; unfold B; congr 1
  have hh : starRingEnd ℂ z=z^12 := by
    have hnorm : ‖z‖=1 := h.norm'_eq_one (by decide)
    apply mul_left_cancel₀ (h.ne_zero (by decide)); rw [Complex.mul_conj,←Complex.sq_norm,hnorm]
    norm_num; rw [←pow_succ']; exact h.pow_eq_one.symm
  rw [map_add,map_add,map_one,map_pow,hh,←pow_mul]
  have e:=pow_mod_orderOf z (12*(family j).val); rw [←h.eq_orderOf] at e
  rw [←e,show 13-(family j).val=12*(family j).val%13 from
    (by decide +kernel : ∀ j,13-(family j).val=12*(family j).val%13) j]
private lemma greatest : IsGreatest {y : ℝ | (f2 ℝ).eval y=0} ((5+Real.sqrt 13)/2) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤13)
  have pos := Real.sqrt_nonneg (13:ℝ)
  constructor
  · change (f2 ℝ).eval _=0; simp only [f2, eval_add, eval_sub, eval_pow, eval_X, eval_ofNat,
      eval_mul]; nlinarith
  · intro y hy; change (f2 ℝ).eval y=0 at hy
    simp only [f2, eval_add, eval_sub, eval_pow, eval_X, eval_ofNat, eval_mul] at hy
    by_contra! gt
    have h₁ : 0<2*y-5-Real.sqrt 13 := by linarith
    have h₂ : 0<2*y-5+Real.sqrt 13 := by linarith
    nlinarith [mul_pos h₁ h₂]
end
end ThirteenTriples
open ThirteenTriples

/-- **Three affine classes of sums of three thirteenth roots of unity.**
Let $\zeta$ be a primitive thirteenth root. The 286 three-element subsets $S$ of
$\mathbb F_{13}$ have three orbits under $S\mapsto uS+v$, $u\ne0$. Their representatives
are $\{0,1,2\},\{0,1,3\},\{0,1,4\}$, with sizes 78, 156, 52. At these representatives,
$|\sum_{j\in S}\zeta^j|^2$ has minimal polynomial respectively
$X^6-15X^5+71X^4-124X^3+83X^2-18X+1$, $X^6-15X^5+84X^4-228X^3+317X^2-213X+53$,
and $X^2-5X+3$. Translation multiplies the sum by a root of unity and dilation permutes
the primitive thirteenth roots. The last squared norm therefore has largest conjugate
$(5+\sqrt{13})/2$.

Source: Frank Calegari, “Small cyclotomic integers”, blog post of 26 January 2013, in
[*Persiflage: Math Blog Posts*](https://www.math.uchicago.edu/~fcale/papers/blog.pdf), §13,
p. 19, for the value $(5+\sqrt{13})/2$. The orbit classification, the orbit sizes and the two
sextic minimal polynomials are derived here. -/
public theorem three_affine_classes_of_sums_of_three_thirteenth_roots_of_unity :
    (∀ t:T,increasing t ↔ ∃! i,triple i=t) ∧
    (∀ (i:Fin 286) (j:Fin 3),hit (triple i) j ↔ tag i=j) ∧
    (∀ j:Fin 3,(Finset.univ.filter fun i => tag i=j).card=(![78,156,52]:Fin 3→ℕ) j) ∧
    (∀ (j:Fin 3) (z:ℂ),IsPrimitiveRoot z 13 → f j=minpoly ℚ (Complex.normSq
      (1+z+z^(family j).val):ℂ)) ∧
    IsGreatest {y : ℝ | (f2 ℝ).eval y=0} ((5+Real.sqrt 13)/2) :=
  ⟨enum,orbit,by decide +kernel,(fun j z h => (normEq j z h) ▸ minimum j z h),greatest⟩
end MetaMathlibExt
