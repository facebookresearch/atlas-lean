/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GrossTori
/-- **The three rings.** Index $0,1,2$ for $(T,N)=(0,2),(0,1),(1,1)$ in $w^2=Tw-N$. -/
public abbrev K := Fin 3
/-- **Exponents.** The index `e` stands for the exponent $e+1\in\{1,\dots,5\}$. -/
public abbrev E := Fin 5
/-- **The modulus.** `modulus e` is $3^{e+1}$. -/
public def modulus (e : E) := 3^(e.val+1)
private instance nonemptyLine (e : E) : NeZero (modulus e+modulus e/3) :=
    ⟨by unfold modulus; positivity⟩
/-- **Indices of projective points.** $m+m/3$ indices for $m$ = `modulus e`; see `pt`. -/
public abbrev L (e : E) := Fin (modulus e+modulus e/3)
/-- **Chart of the projective line.** For $m$ = `modulus e`, an index $i<m$ gives $(1,i)$, and
an index $m+j$ gives $(3j,1)$. -/
public def pt (e : E) (i : L e) : ℕ×ℕ :=
  if i.val<modulus e then (1,i.val) else (3*(i.val-modulus e),1)
/-- **Traces.** The coefficient $T$ of $w^2=Tw-N$: $0,0,1$. -/
public def tr : K → ℕ := ![0,0,1]
/-- **Norms of $w$.** The coefficient $N$ of $w^2=Tw-N$: $2,1,1$. -/
public def nm : K → ℕ := ![2,1,1]
/-- **Norm form.** `norm k (x, y)` is $x^2+Txy+Ny^2$. -/
public def norm (k : K) (p : ℕ × ℕ) := p.1 ^ 2 + tr k * p.1 * p.2 + nm k * p.2 ^ 2
/-- **Conductor of a line.** For $m$ = `modulus e` and $(x,y)$ = `pt e i`, the number
$m/\gcd(m,x^2+Txy+Ny^2)$. -/
public def cond (k : K) (e : E) (i : L e) := modulus e/(modulus e).gcd (norm k (pt e i))
/-- **Unit test.** The element with coordinates `pt e g` has norm prime to 3. -/
public abbrev unit (k : K) (e : E) (g : L e) := (norm k (pt e g))%3≠0
/-- **Product.** With $(a,b)$ = `pt e g` and $(x,y)$ = `pt e v`, the coordinates of
$(a+bw)(x+yw)$ modulo `modulus e`, that is $(ax-Nby,\ ay+bx+Tby)$. -/
public def prodP (k : K) (e : E) (g v : L e) : ℕ×ℕ := let (a,b):=pt e g; let (x,y):=pt e v
  ((a*x+modulus e-(nm k*b*y)%modulus e)%modulus e,(a*y+b*x+tr k*b*y)%modulus e)
private def inv1Part0 : Array ℕ := #[0,1,2]
private def inv1 (n : ℕ) : ℕ := ((#[inv1Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk0e1Part0 : Array ℕ := #[0,1,2,0]
private def tagk0e1 (n : ℕ) : ℕ := ((#[tagk0e1Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk0e1Part0 : Array ℕ := #[0,3,3,3]
private def wk0e1 (n : ℕ) : ℕ := ((#[wk0e1Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk1e1Part0 : Array ℕ := #[0,0,0,0]
private def tagk1e1 (n : ℕ) : ℕ := ((#[tagk1e1Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk1e1Part0 : Array ℕ := #[0,1,2,3]
private def wk1e1 (n : ℕ) : ℕ := ((#[wk1e1Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk2e1Part0 : Array ℕ := #[0,1,0,0]
private def tagk2e1 (n : ℕ) : ℕ := ((#[tagk2e1Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk2e1Part0 : Array ℕ := #[0,3,2,3]
private def wk2e1 (n : ℕ) : ℕ := ((#[wk2e1Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def inv2Part0 : Array ℕ := #[0,1,5,0,7,2,0,4,8]
private def inv2 (n : ℕ) : ℕ := ((#[inv2Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk0e2Part0 : Array ℕ := #[0,1,2,0,1,3,0,4,3,0,0,0]
private def tagk0e2 (n : ℕ) : ℕ := ((#[tagk0e2Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk0e2Part0 : Array ℕ := #[0,6,11,3,11,6,6,11,11,9,10,11]
private def wk0e2 (n : ℕ) : ℕ := ((#[wk0e2Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk1e2Part0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk1e2 (n : ℕ) : ℕ := ((#[tagk1e2Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk1e2Part0 : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11]
private def wk1e2 (n : ℕ) : ℕ := ((#[wk1e2Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk2e2Part0 : Array ℕ := #[0,1,0,0,1,0,0,1,0,0,0,0]
private def tagk2e2 (n : ℕ) : ℕ := ((#[tagk2e2Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk2e2Part0 : Array ℕ := #[0,6,2,3,8,5,6,11,8,9,10,11]
private def wk2e2 (n : ℕ) : ℕ := ((#[wk2e2Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def inv3Part0 : Array ℕ := #[0,1,14,0,7,11,0,4,17,0,19,5,0,25,2,0,22,8,0,10,23,0,16,
    20,0,13,26]
private def inv3 (n : ℕ) : ℕ := ((#[inv3Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk0e3Part0 : Array ℕ := #[0,1,2,0,1,3,0,4,3,0,1,5,0,1,3,0,6,3,0,1,2,0,1,3,0,4,3,
    0,0,0,0,0,0,0,0,0]
private def tagk0e3 (n : ℕ) : ℕ := ((#[tagk0e3Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk0e3Part0 : Array ℕ := #[0,18,24,3,34,18,6,24,33,9,21,35,12,33,24,15,35,34,18,24,
    35,21,35,21,24,35,35,27,28,29,
    30,31,32,33,34,35]
private def wk0e3 (n : ℕ) : ℕ := ((#[wk0e3Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk1e3Part0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0]
private def tagk1e3 (n : ℕ) : ℕ := ((#[tagk1e3Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk1e3Part0 : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,
    22,23,24,25,26,27,28,29,30,31,
    32,33,34,35]
private def wk1e3 (n : ℕ) : ℕ := ((#[wk1e3Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk2e3Part0 : Array ℕ := #[0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,
    0,0,0,0,0,0,0,0,0]
private def tagk2e3 (n : ℕ) : ℕ := ((#[tagk2e3Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk2e3Part0 : Array ℕ := #[0,18,2,3,23,5,6,35,8,9,21,11,12,26,14,15,34,17,18,24,20,
    21,20,23,24,33,26,27,28,29,30,
    31,32,33,34,35]
private def wk2e3 (n : ℕ) : ℕ := ((#[wk2e3Part0] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def inv4Part0 : Array ℕ := #[0,1,41,0,61,65,0,58,71,0,73,59,0,25,29,0,76,62,0,64,77,0,
    70,74,0,13,53,0,55,14,0,34,
    38,0,31,44,0,46,32,0,79,2,0,49,35,0,37,50,0,43,47,0,67,26,0,28,68,0,7,11,0,4,17,0]
private def inv4Part1 : Array ℕ := #[19,5,0,52,56,0,22,8,0,10,23,0,16,20,0,40,80]
private def inv4 (n : ℕ) : ℕ := ((#[inv4Part0,inv4Part1] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk0e4Part0 : Array ℕ := #[0,1,2,0,1,3,0,4,3,0,1,5,0,1,3,0,6,3,0,1,2,0,1,3,0,4,3,
    0,1,2,0,1,3,0,4,3,0,1,7,0,1,3,0,
    6,3,0,1,2,0,1,3,0,4,3,0,1,2,0,1,3,0,4,3,0]
private def tagk0e4Part1 : Array ℕ := #[1,7,0,1,3,0,8,3,0,1,2,0,1,3,0,4,3,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0]
private def tagk0e4 (n : ℕ) : ℕ := ((#[tagk0e4Part0,tagk0e4Part1] : Array
    (Array ℕ))[n/64]!).getD (n%64) 0
private def wk0e4Part0 : Array ℕ := #[0,54,72,3,100,54,6,72,99,9,66,107,12,102,69,15,78,106,
    18,69,105,21,101,66,24,107,107,
    27,63,75,30,106,72,33,78,102,36,75,78,39,99,60,42,107,100,45,78,107,48,107,57,51,105,
    101,54,72,78,57,103,63,60,75,105,63]
private def wk0e4Part1 : Array ℕ := #[57,107,66,105,78,69,107,103,72,60,106,75,104,75,78,106,
    104,81,82,83,84,85,86,87,88,89,
    90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107]
private def wk0e4 (n : ℕ) : ℕ := ((#[wk0e4Part0,wk0e4Part1] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk1e4Part0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk1e4Part1 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0]
private def tagk1e4 (n : ℕ) : ℕ := ((#[tagk1e4Part0,tagk1e4Part1] : Array
    (Array ℕ))[n/64]!).getD (n%64) 0
private def wk1e4Part0 : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,
    22,23,24,25,26,27,28,29,30,31,
    32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,
    60,61,62,63]
private def wk1e4Part1 : Array ℕ := #[64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,
    82,83,84,85,86,87,88,89,90,91,
    92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107]
private def wk1e4 (n : ℕ) : ℕ := ((#[wk1e4Part0,wk1e4Part1] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk2e4Part0 : Array ℕ := #[0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,
    0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,
    1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0]
private def tagk2e4Part1 : Array ℕ := #[1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0]
private def tagk2e4 (n : ℕ) : ℕ := ((#[tagk2e4Part0,tagk2e4Part1] : Array
    (Array ℕ))[n/64]!).getD (n%64) 0
private def wk2e4Part0 : Array ℕ := #[0,54,2,3,68,5,6,104,8,9,75,11,12,71,14,15,103,17,18,78,
    20,21,65,23,24,105,26,27,63,29,
    30,77,32,33,101,35,36,57,38,39,80,41,42,100,44,45,60,47,48,74,50,51,102,53,54,72,56,
    57,59,59,60,107,62,63]
private def wk2e4Part1 : Array ℕ := #[66,65,66,62,68,69,106,71,72,69,74,75,56,77,78,99,80,81,
    82,83,84,85,86,87,88,89,90,91,
    92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107]
private def wk2e4 (n : ℕ) : ℕ := ((#[wk2e4Part0,wk2e4Part1] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def inv5Part0 : Array ℕ := #[0,1,122,0,61,146,0,139,152,0,73,221,0,187,191,0,76,143,0,
    64,158,0,232,74,0,175,215,0,
    217,176,0,196,38,0,193,125,0,46,32,0,79,83,0,130,116,0,37,212,0,124,209,0,229,188,0,
    190,230,0,88,173,0,4,98,0]
private def inv5Part1 : Array ℕ := #[19,86,0,214,218,0,184,89,0,10,23,0,16,101,0,40,161,0,163,
    41,0,223,65,0,58,71,0,235,
    140,0,106,110,0,238,62,0,226,77,0,151,236,0,94,134,0,136,95,0,115,200,0,112,44,0,208,
    194,0,241,2,0,49,35,0,199]
private def inv5Part2 : Array ℕ := #[131,0,43,128,0,148,107,0,109,149,0,7,92,0,166,17,0,181,5,
    0,133,137,0,103,8,0,172,185,
    0,178,20,0,202,80,0,82,203,0,142,227,0,220,233,0,154,59,0,25,29,0,157,224,0,145,239,0,
    70,155,0,13,53,0,55,14]
private def inv5Part3 : Array ℕ := #[0,34,119,0,31,206,0,127,113,0,160,164,0,211,197,0,118,50,
    0,205,47,0,67,26,0,28,68,0,
    169,11,0,85,179,0,100,167,0,52,56,0,22,170,0,91,104,0,97,182,0,121,242]
private def inv5 (n : ℕ) : ℕ := ((#[inv5Part0,inv5Part1,inv5Part2,inv5Part3] : Array
    (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk0e5Part0 : Array ℕ := #[0,1,2,0,1,3,0,4,3,0,1,5,0,1,3,0,6,3,0,1,2,0,1,3,0,4,3,
    0,1,2,0,1,3,0,4,3,0,1,7,0,1,3,0,
    6,3,0,1,2,0,1,3,0,4,3,0,1,2,0,1,3,0,4,3,0]
private def tagk0e5Part1 : Array ℕ := #[1,7,0,1,3,0,8,3,0,1,2,0,1,3,0,4,3,0,1,2,0,1,3,0,4,3,0,
    1,9,0,1,3,0,6,3,0,1,2,0,1,3,0,4,
    3,0,1,2,0,1,3,0,4,3,0,1,7,0,1,3,0,6,3,0,1]
private def tagk0e5Part2 : Array ℕ := #[2,0,1,3,0,4,3,0,1,2,0,1,3,0,4,3,0,1,7,0,1,3,0,8,3,0,1,
    2,0,1,3,0,4,3,0,1,2,0,1,3,0,4,3,
    0,1,9,0,1,3,0,6,3,0,1,2,0,1,3,0,4,3,0,1,2]
private def tagk0e5Part3 : Array ℕ := #[0,1,3,0,4,3,0,1,7,0,1,3,0,6,3,0,1,2,0,1,3,0,4,3,0,1,2,
    0,1,3,0,4,3,0,1,7,0,1,3,0,10,3,
    0,1,2,0,1,3,0,4,3,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk0e5Part4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk0e5Part5 : Array ℕ := #[0,0,0,0]
private def tagk0e5 (n : ℕ) : ℕ := ((#[tagk0e5Part0,tagk0e5Part1,tagk0e5Part2,tagk0e5Part3,
    tagk0e5Part4,tagk0e5Part5] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk0e5Part0 : Array ℕ := #[0,162,216,3,298,162,6,216,306,9,174,323,12,318,231,15,
    234,322,18,231,321,21,317,201,
    24,317,305,27,171,237,30,322,234,33,240,309,36,237,234,39,306,168,42,323,307,45,186,
    320,48,323,165,51,315,299,54,180,240,57,319,225,60,228,312,63]
private def wk0e5Part1 : Array ℕ := #[219,322,66,321,186,69,240,319,72,222,322,75,302,210,78,
    319,320,81,189,225,84,316,216,
    87,234,315,90,201,240,93,309,204,96,237,304,99,177,318,102,308,174,105,320,314,108,
    198,219,111,313,207,114,231,318,117,183,240,120,297,222,123,322,316,126,213]
private def wk0e5Part2 : Array ℕ := #[317,129,314,219,132,318,308,135,207,222,138,310,198,141,
    219,321,144,165,323,147,312,
    240,150,323,301,153,168,319,156,320,183,159,322,302,162,216,234,165,307,189,168,225,
    297,171,228,323,174,300,177,177,240,313,180,204,315,183,299,228,186,323,323,189,225,
    228]
private def wk0e5Part3 : Array ℕ := #[192,304,180,195,222,300,198,210,237,201,315,195,204,321,
    298,207,240,323,210,305,192,
    213,321,317,216,234,231,219,301,171,222,237,303,225,192,321,228,303,213,231,323,310,
    234,195,316,237,311,237,240,316,311,243,244,245,246,247,248,249,250,251,252,253,254,
    255]
private def wk0e5Part4 : Array ℕ := #[256,257,258,259,260,261,262,263,264,265,266,267,268,269,
    270,271,272,273,274,275,276,
    277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,
    298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,
    319]
private def wk0e5Part5 : Array ℕ := #[320,321,322,323]
private def wk0e5 (n : ℕ) : ℕ := ((#[wk0e5Part0,wk0e5Part1,wk0e5Part2,wk0e5Part3,wk0e5Part4,
    wk0e5Part5] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk1e5Part0 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk1e5Part1 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk1e5Part2 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk1e5Part3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk1e5Part4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk1e5Part5 : Array ℕ := #[0,0,0,0]
private def tagk1e5 (n : ℕ) : ℕ := ((#[tagk1e5Part0,tagk1e5Part1,tagk1e5Part2,tagk1e5Part3,
    tagk1e5Part4,tagk1e5Part5] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk1e5Part0 : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,
    22,23,24,25,26,27,28,29,30,31,
    32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,
    60,61,62,63]
private def wk1e5Part1 : Array ℕ := #[64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,
    82,83,84,85,86,87,88,89,90,91,
    92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,
    115,116,117,118,119,120,121,122,123,124,125,126,127]
private def wk1e5Part2 : Array ℕ := #[128,129,130,131,132,133,134,135,136,137,138,139,140,141,
    142,143,144,145,146,147,148,
    149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,
    170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,
    191]
private def wk1e5Part3 : Array ℕ := #[192,193,194,195,196,197,198,199,200,201,202,203,204,205,
    206,207,208,209,210,211,212,
    213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,
    234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,
    255]
private def wk1e5Part4 : Array ℕ := #[256,257,258,259,260,261,262,263,264,265,266,267,268,269,
    270,271,272,273,274,275,276,
    277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,
    298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,
    319]
private def wk1e5Part5 : Array ℕ := #[320,321,322,323]
private def wk1e5 (n : ℕ) : ℕ := ((#[wk1e5Part0,wk1e5Part1,wk1e5Part2,wk1e5Part3,wk1e5Part4,
    wk1e5Part5] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def tagk2e5Part0 : Array ℕ := #[0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,
    0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,
    1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0]
private def tagk2e5Part1 : Array ℕ := #[1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,
    1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,
    0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1]
private def tagk2e5Part2 : Array ℕ := #[0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,
    0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,
    0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0]
private def tagk2e5Part3 : Array ℕ := #[0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,
    0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,
    1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk2e5Part4 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tagk2e5Part5 : Array ℕ := #[0,0,0,0]
private def tagk2e5 (n : ℕ) : ℕ := ((#[tagk2e5Part0,tagk2e5Part1,tagk2e5Part2,tagk2e5Part3,
    tagk2e5Part4,tagk2e5Part5] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def wk2e5Part0 : Array ℕ := #[0,162,2,3,203,5,6,311,8,9,183,11,12,179,14,15,319,17,18,
    186,20,21,173,23,24,321,26,27,
    171,29,30,185,32,33,317,35,36,219,38,39,215,41,42,307,44,45,168,47,48,182,50,51,318,
    53,54,180,56,57,167,59,60,323,62,63]
private def wk2e5Part1 : Array ℕ := #[174,65,66,170,68,69,322,71,72,231,74,75,191,77,78,315,
    80,81,189,83,84,230,86,87,302,
    89,90,210,92,93,206,95,96,310,98,99,213,101,102,200,104,105,312,107,108,198,110,111,
    212,113,114,308,116,117,165,119,120,242,122,123,298,125,126,195]
private def wk2e5Part2 : Array ℕ := #[128,129,209,131,132,309,134,135,207,137,138,194,140,141,
    314,143,144,201,146,147,197,
    149,150,313,152,153,177,155,156,218,158,159,306,161,162,216,164,165,176,167,168,320,
    170,171,237,173,174,233,176,177,301,179,180,240,182,183,227,185,186,303,188,189,225,
    191]
private def wk2e5Part3 : Array ℕ := #[192,239,194,195,299,197,198,192,200,201,188,203,204,316,
    206,207,222,209,210,236,212,
    213,300,215,216,234,218,219,221,221,222,305,224,225,228,227,228,224,230,231,304,233,
    234,204,236,237,164,239,240,297,242,243,244,245,246,247,248,249,250,251,252,253,254,
    255]
private def wk2e5Part4 : Array ℕ := #[256,257,258,259,260,261,262,263,264,265,266,267,268,269,
    270,271,272,273,274,275,276,
    277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,
    298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,
    319]
private def wk2e5Part5 : Array ℕ := #[320,321,322,323]
private def wk2e5 (n : ℕ) : ℕ := ((#[wk2e5Part0,wk2e5Part1,wk2e5Part2,wk2e5Part3,wk2e5Part4,
    wk2e5Part5] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def labelOfK0E1 : (ℕ → ℕ) := tagk0e1
private def labelOfK0E2 : (ℕ → ℕ) := tagk0e2
private def labelOfK0E3 : (ℕ → ℕ) := tagk0e3
private def labelOfK0E4 : (ℕ → ℕ) := tagk0e4
private def labelOfK0E5 : (ℕ → ℕ) := tagk0e5
private def labelOfK0 : E → (ℕ → ℕ) := ![labelOfK0E1,labelOfK0E2,labelOfK0E3,labelOfK0E4,
    labelOfK0E5]
private def labelOfK1E1 : (ℕ → ℕ) := tagk1e1
private def labelOfK1E2 : (ℕ → ℕ) := tagk1e2
private def labelOfK1E3 : (ℕ → ℕ) := tagk1e3
private def labelOfK1E4 : (ℕ → ℕ) := tagk1e4
private def labelOfK1E5 : (ℕ → ℕ) := tagk1e5
private def labelOfK1 : E → (ℕ → ℕ) := ![labelOfK1E1,labelOfK1E2,labelOfK1E3,labelOfK1E4,
    labelOfK1E5]
private def labelOfK2E1 : (ℕ → ℕ) := tagk2e1
private def labelOfK2E2 : (ℕ → ℕ) := tagk2e2
private def labelOfK2E3 : (ℕ → ℕ) := tagk2e3
private def labelOfK2E4 : (ℕ → ℕ) := tagk2e4
private def labelOfK2E5 : (ℕ → ℕ) := tagk2e5
private def labelOfK2 : E → (ℕ → ℕ) := ![labelOfK2E1,labelOfK2E2,labelOfK2E3,labelOfK2E4,
    labelOfK2E5]
/-- **Orbit labels.** A table assigning to each point index a label; the main theorem shows that
two points share a label exactly when a unit moves one to the other. -/
public def labelOf : K → E → (ℕ → ℕ) := ![labelOfK0,labelOfK1,labelOfK2]
private def witK0E1 : (ℕ → ℕ) := wk0e1
private def witK0E2 : (ℕ → ℕ) := wk0e2
private def witK0E3 : (ℕ → ℕ) := wk0e3
private def witK0E4 : (ℕ → ℕ) := wk0e4
private def witK0E5 : (ℕ → ℕ) := wk0e5
private def witK0 : E → (ℕ → ℕ) := ![witK0E1,witK0E2,witK0E3,witK0E4,witK0E5]
private def witK1E1 : (ℕ → ℕ) := wk1e1
private def witK1E2 : (ℕ → ℕ) := wk1e2
private def witK1E3 : (ℕ → ℕ) := wk1e3
private def witK1E4 : (ℕ → ℕ) := wk1e4
private def witK1E5 : (ℕ → ℕ) := wk1e5
private def witK1 : E → (ℕ → ℕ) := ![witK1E1,witK1E2,witK1E3,witK1E4,witK1E5]
private def witK2E1 : (ℕ → ℕ) := wk2e1
private def witK2E2 : (ℕ → ℕ) := wk2e2
private def witK2E3 : (ℕ → ℕ) := wk2e3
private def witK2E4 : (ℕ → ℕ) := wk2e4
private def witK2E5 : (ℕ → ℕ) := wk2e5
private def witK2 : E → (ℕ → ℕ) := ![witK2E1,witK2E2,witK2E3,witK2E4,witK2E5]
/-- **Witness table.** For each point index, the index of an element used inside the proof to
carry the orbit representative to that point. -/
public def wit : K → E → (ℕ → ℕ) := ![witK0,witK1,witK2]
private def representativesK0E1 : (List ℕ) := [0,1,2]
private def representativesK0E2 : (List ℕ) := [0,1,2,5,7]
private def representativesK0E3 : (List ℕ) := [0,1,2,5,7,11,16]
private def representativesK0E4 : (List ℕ) := [0,1,2,5,7,11,16,38,70]
private def representativesK0E5 : (List ℕ) := [0,1,2,5,7,11,16,38,70,92,232]
private def representativesK0 : E → (List ℕ) := ![representativesK0E1,representativesK0E2,
    representativesK0E3,representativesK0E4,representativesK0E5]
private def representativesK1E1 : (List ℕ) := [0]
private def representativesK1E2 : (List ℕ) := [0]
private def representativesK1E3 : (List ℕ) := [0]
private def representativesK1E4 : (List ℕ) := [0]
private def representativesK1E5 : (List ℕ) := [0]
private def representativesK1 : E → (List ℕ) := ![representativesK1E1,representativesK1E2,
    representativesK1E3,representativesK1E4,representativesK1E5]
private def representativesK2E1 : (List ℕ) := [0,1]
private def representativesK2E2 : (List ℕ) := [0,1]
private def representativesK2E3 : (List ℕ) := [0,1]
private def representativesK2E4 : (List ℕ) := [0,1]
private def representativesK2E5 : (List ℕ) := [0,1]
private def representativesK2 : E → (List ℕ) := ![representativesK2E1,representativesK2E2,
    representativesK2E3,representativesK2E4,representativesK2E5]
/-- **Orbit representatives.** For each label, the index of one point with that label. -/
public def representatives : K → E → (List ℕ) := ![representativesK0,representativesK1,
    representativesK2]
private def sizesK0E1 : (List ℕ) := [2,1,1]
private def sizesK0E2 : (List ℕ) := [6,2,1,2,1]
private def sizesK0E3 : (List ℕ) := [18,6,2,6,2,1,1]
private def sizesK0E4 : (List ℕ) := [54,18,6,18,6,1,2,2,1]
private def sizesK0E5 : (List ℕ) := [162,54,18,54,18,1,6,6,2,2,1]
private def sizesK0 : E → (List ℕ) := ![sizesK0E1,sizesK0E2,sizesK0E3,sizesK0E4,sizesK0E5]
private def sizesK1E1 : (List ℕ) := [4]
private def sizesK1E2 : (List ℕ) := [12]
private def sizesK1E3 : (List ℕ) := [36]
private def sizesK1E4 : (List ℕ) := [108]
private def sizesK1E5 : (List ℕ) := [324]
private def sizesK1 : E → (List ℕ) := ![sizesK1E1,sizesK1E2,sizesK1E3,sizesK1E4,sizesK1E5]
private def sizesK2E1 : (List ℕ) := [3,1]
private def sizesK2E2 : (List ℕ) := [9,3]
private def sizesK2E3 : (List ℕ) := [27,9]
private def sizesK2E4 : (List ℕ) := [81,27]
private def sizesK2E5 : (List ℕ) := [243,81]
private def sizesK2 : E → (List ℕ) := ![sizesK2E1,sizesK2E2,sizesK2E3,sizesK2E4,sizesK2E5]
/-- **Orbit sizes.** A table of sizes per label; the main theorem shows that each is the number
of points with that label. -/
public def sizes : K → E → (List ℕ) := ![sizesK0,sizesK1,sizesK2]
private def conductorsK0E1 : (List ℕ) := [3,1,1]
private def conductorsK0E2 : (List ℕ) := [9,3,1,3,1]
private def conductorsK0E3 : (List ℕ) := [27,9,3,9,3,1,1]
private def conductorsK0E4 : (List ℕ) := [81,27,9,27,9,1,3,3,1]
private def conductorsK0E5 : (List ℕ) := [243,81,27,81,27,1,9,9,3,3,1]
private def conductorsK0 : E → (List ℕ) := ![conductorsK0E1,conductorsK0E2,conductorsK0E3,
    conductorsK0E4,conductorsK0E5]
private def conductorsK1E1 : (List ℕ) := [3]
private def conductorsK1E2 : (List ℕ) := [9]
private def conductorsK1E3 : (List ℕ) := [27]
private def conductorsK1E4 : (List ℕ) := [81]
private def conductorsK1E5 : (List ℕ) := [243]
private def conductorsK1 : E → (List ℕ) := ![conductorsK1E1,conductorsK1E2,conductorsK1E3,
    conductorsK1E4,conductorsK1E5]
private def conductorsK2E1 : (List ℕ) := [3,1]
private def conductorsK2E2 : (List ℕ) := [9,3]
private def conductorsK2E3 : (List ℕ) := [27,9]
private def conductorsK2E4 : (List ℕ) := [81,27]
private def conductorsK2E5 : (List ℕ) := [243,81]
private def conductorsK2 : E → (List ℕ) := ![conductorsK2E1,conductorsK2E2,conductorsK2E3,
    conductorsK2E4,conductorsK2E5]
/-- **Orbit conductors.** A table of conductors per label; the main theorem shows that each
point's `cond` equals the entry of its label. -/
public def conductors : K → E → (List ℕ) := ![conductorsK0,conductorsK1,conductorsK2]
private def inv (e : E) := (![inv1,inv2,inv3,inv4,inv5]:E → ℕ → ℕ) e
/-- **Action on lines.** The index, in the chart `pt`, of the line through the product of the
element `pt e g` and the line `pt e x`. -/
public def action (k : K) (e : E) (g x : L e) : L e := let (u,v):=prodP k e g x
  Fin.ofNat _ (if u%3≠0 then (v*inv e u)%modulus e else modulus e+((u*inv e v)%modulus e)/3)
/-- **Same orbit.** Some unit carries the line `x` to the line `y`. -/
public def moves (k : K) (e : E) (x y : L e) := ∃ g:L e,unit k e g ∧ action k e g x=y
/-- **Representative point.** The point index listed in `representatives` for label `c`. -/
public def rep (k : K) (e : E) (c : ℕ) : L e := Fin.ofNat _ ((representatives k e).getD c 0)
private def cert (k : K) (e : E) (c : Fin (representatives k e).length) :=
  let p:=rep k e c.val; let n:=modulus e
  (List.finRange (n+n/3)).all fun g => !decide (unit k e g) ||
    decide (labelOf k e (action k e g p).val=c.val)
private def covers (k : K) (e : E) (i : L e) :=
  let c := labelOf k e i.val
  let g:L e:=Fin.ofNat _ (wit k e i.val)
  decide (c<(representatives k e).length ∧ unit k e g ∧ action k e g (rep k e c) = i ∧
    cond k e i=(conductors k e).getD c 0)
private def census (k : K) (e : E) (c : Fin (representatives k e).length) := decide (
  ((List.finRange (modulus e+modulus e/3)).filter fun i => labelOf k e
    i.val==c.val).length=(sizes k e).getD c.val 0)
set_option maxHeartbeats 1100000 in
-- Each projective torus image is compared with its entire conductor class.
private lemma part (k : K) (e : E) (x : L e) : labelOf k e x.val<(representatives k e).length ∧
    cond k e x=(conductors k e).getD (labelOf k e x.val) 0 ∧
    ∀ c:Fin (representatives k e).length,moves k e (rep k e c.val) x ↔ labelOf k e x.val=c.val := by
  have v:=(by decide +kernel : ∀ (k:K) (e:E) (x:L e),covers k e x=true) k e x
  simp only [covers,decide_eq_true_eq] at v; refine ⟨v.1,v.2.2.2,?_⟩; intro c; constructor
  · rintro ⟨g,h,rfl⟩
    have pp := (by decide +kernel : ∀ (k:K) (e:E) (c:Fin (representatives k e).length),
      cert k e c=true) k e c
    have a:=List.all_eq_true.mp pp g (List.mem_finRange _); simpa [h] using a
  · intro eq; refine ⟨_,v.2.1,?_⟩; rw [←eq]; exact v.2.2.1
private def good (k : K) (e : E) (i : L e) := let d:=cond k e i; let n:=modulus e
  (List.range (n/3+1)).all fun j => decide (n∣3*j*norm k (pt e i) ↔ d∣3*j)
private lemma normRule {d n b : ℕ} (hn : 0 < n) : n ∣ b * d ↔ n / n.gcd d ∣ b := by
  let g:=n.gcd d; have hpos : 0<g := Nat.gcd_pos_of_pos_left _ hn
  have en : g*(n/g)=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have ed : g*(d/g)=d := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have he : b*d=g*(b*(d/g)) := by
    conv_lhs => rw [←ed]
    ac_rfl
  calc n∣b*d ↔ g*(n/g)∣g*(b*(d/g)) := by rw [en,he]
       _ ↔ n/g∣b*(d/g) := Nat.mul_dvd_mul_iff_left hpos
       _ ↔ n/g∣b := ⟨fun h => (Nat.coprime_div_gcd_div_gcd hpos).dvd_of_dvd_mul_right h,
         fun h => dvd_mul_of_dvd_left h _⟩
/-- **Fixing a line.** Multiplication by the element `pt e u` sends the coordinates `pt e v` to a
scalar multiple of themselves modulo `modulus e`. -/
public def preserves (k : K) (e : E) (u v : L e) :=
  let a:ZMod (modulus e):=(pt e u).1; let b:ZMod (modulus e):=(pt e u).2
  let x:ZMod (modulus e):=(pt e v).1; let y:ZMod (modulus e):=(pt e v).2
  ∃ c:ZMod (modulus e),a*x-nm k*b*y=c*x ∧ a*y+b*x+tr k*b*y=c*y
private lemma proj (k : K) (e : E) (u v : L e) : preserves k e u v ↔ cond k e v∣(pt e u).2 := by
  let a:ZMod (modulus e):=(pt e u).1; let b:ZMod (modulus e):=(pt e u).2
  let x:ZMod (modulus e):=(pt e v).1; let y:ZMod (modulus e):=(pt e v).2
  let p:=a*x-nm k*b*y; let q:=a*y+b*x+tr k*b*y
  have det : q*x-p*y=b*(norm k (pt e v):ℕ) := by dsimp [q,p,x,y,norm]; push_cast; ring
  have chart : x=1 ∨ y=1 := by dsimp [x,y,pt]; split <;> simp
  have detEquiv : preserves k e u v ↔ q*x-p*y=0 := by
    change (∃ c,p=c*x ∧ q=c*y) ↔ _; constructor
    · rintro ⟨c,hp,hq⟩; rw [hp,hq]; ring
    · intro h; rcases chart with h1|h1
      · refine ⟨p,by rw [h1,mul_one],?_⟩; simpa [h1] using sub_eq_zero.mp h
      · refine ⟨q,?_,by rw [h1,mul_one]⟩; simpa [h1] using (sub_eq_zero.mp h).symm
  rw [detEquiv,det]; change (((pt e u).2:ZMod (modulus e))*(norm k (pt e v):ℕ)=0) ↔ _
  rw [←Nat.cast_mul,CharP.cast_eq_zero_iff (ZMod (modulus e)) (modulus e)]
  exact normRule (by unfold modulus; positivity)
/-- **Orbit profile.** The number of labels with conductor `d` and size `l`. -/
public def profile (k : K) (e : E) (d l : ℕ) := ((List.range (representatives k e).length).filter
    (fun c =>
  (conductors k e).getD c 0==d && (sizes k e).getD c 0==l)).length
/-- **Expected orbit pattern.** In the split case $2e+1$ orbits: two of size 1 at conductor 1,
and for $1\le j\le e$ two orbits (one when $j=e$) of size $2\cdot3^{j-1}$ at conductor $3^j$.
In the inert case one orbit of size $4m/3$ at conductor $m$. In the ramified case two orbits,
of sizes and conductors $m/3$ and $m$. Here $m$ = `modulus e`. -/
public def shape (k : K) (e : E) := let m := modulus e; let n := e.val + 1
  if k = 0 then (2 * n + 1 = (representatives k e).length ∧ profile k e 1 1 = 2 ∧
    (∀ f:Fin 6,1≤f.val → f.val≤n → profile k e (3^f.val) (2*3^(f.val-1))=if f.val=n then 1 else 2))
  else if k=1 then ((representatives k e).length=1 ∧ profile k e m (4*m/3)=1)
  else ((representatives k e).length=2 ∧ profile k e (m/3) (m/3)=1 ∧ profile k e m m=1)
end GrossTori
open GrossTori

/-- **Three quadratic torus actions on projective lines through level 243.**
Over $\mathbb Z/3^e$ for $1\le e\le5$, let $w^2=Tw-N$ with $(T,N)=(0,2),(0,1),(1,1)$.
The units act by multiplication on primitive lines $[x:y]$. Put $m=3^e$ and
$d=m/\gcd(m,x^2+Txy+Ny^2)$. A unit $a+bw$ fixes the line exactly when $d\mid b$.
In the split case there are two fixed lines, two orbits of size $2\cdot3^{j-1}$ at
$d=3^j$ for $1\le j<e$, and one of that size at $j=e$. In the inert case all
$4\cdot3^{e-1}$ lines form one orbit. In the ramified case there is one orbit of each
size $3^{e-1}$ and $3^e$, with $d$ equal to the orbit size.

Source: B. H. Gross, *Heegner points and representation theory*, in *Heegner Points and Rankin
L-Series*, ed. H. Darmon and S.-W. Zhang, MSRI Publications 49, Cambridge University Press,
2004, pp. 37–65, DOI 10.1017/CBO9780511756375.005. In the author's preprint:
[§4, p. 7; §11, “Local test vectors”, pp. 15–17](https://people.math.harvard.edu/~gross/preprints/heegner.pdf#page=16). -/
public theorem three_quadratic_torus_actions_on_projective_lines_through_level_243 :
    (∀ (k:K) (e:E) (x:L e),labelOf k e x.val<(representatives k e).length ∧
      cond k e x=(conductors k e).getD (labelOf k e x.val) 0 ∧
      ∀ c:Fin (representatives k e).length,moves k e (rep k e c.val) x ↔ labelOf k e x.val=c.val) ∧
    (∀ (k:K) (e:E) (u v:L e),preserves k e u v ↔ cond k e v∣(pt e u).2) ∧
    (∀ (k:K) (e:E) (c:Fin (representatives k e).length),
      ((List.finRange (modulus e+modulus e/3)).filter fun i => labelOf k e i.val==c.val).length=
        (sizes k e).getD c.val 0) ∧ (∀ (k:K) (e:E),shape k e) := by
  refine ⟨part,proj,?_,?_⟩
  · intro k e c; exact of_decide_eq_true ((by decide +kernel : ∀ k e c,census k e c=true) k e c)
  · unfold shape; decide +kernel
end MetaMathlibExt
