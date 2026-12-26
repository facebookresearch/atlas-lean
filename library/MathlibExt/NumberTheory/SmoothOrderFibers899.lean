/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

namespace MetaMathlibExt

/-- Three modular residues after successive prime-power exponentiations. -/
public def sutherlandSmoothTrace (n e a : ℕ) : ℕ × ℕ × ℕ :=
  let b := a^(2^e) % n
  let c := b^(3^7) % n
  (b,c,c^(5^5) % n)

/-- The first checkpoint and its gcd, or $(0,1)$ if none of the three returns a factor. -/
public def smoothFirstGCD (n e a : ℕ) : ℕ × ℕ :=
  let (x,y,z) := sutherlandSmoothTrace n e a
  if Nat.gcd (x-1) n ≠ 1 then (2,Nat.gcd (x-1) n)
  else if Nat.gcd (y-1) n ≠ 1 then (3,Nat.gcd (y-1) n)
  else if Nat.gcd (z-1) n ≠ 1 then (5,Nat.gcd (z-1) n) else (0,1)

/-- **First-hit distributions for the smooth-order computation modulo 899 and 1271.**
Run Algorithm 11.7 on $N=899=29\cdot31$ and on $N=1271=31\cdot41$ with the stated exponents, raising
a unit $a$ successively by the powers of $2$, $3$ and $5$ and stopping at the first $\gcd(b-1,N)>1$.
Over the $840$ units modulo $899$ the first hit is $29$ at $2$ for $112$ bases, $31$ at $2$ for
$48$, $899$ at $2$ for $8$, $31$ at $3$ for $96$ and $31$ at $5$ for $576$. Over the $1200$ units
modulo $1271$ it is $41$ at $2$ for $224$, $31$ at $2$ for $64$, $1271$ at $2$ for $16$, $31$ at $3$
for $128$ and $1271$ at $5$ for $768$. A gcd equal to the entire modulus is counted separately from
a proper divisor; earlier successful checkpoints take precedence over later ones.

Source: Andrew Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 11,
Algorithm 11.7 and Example 11.8, p. 6,
<https://math.mit.edu/classes/18.783/2017/LectureNotes11.pdf#page=6>. The example gives the
base-two trace modulo 899 and the contrasting modulus. The complete unit counts are derived. -/
public theorem smooth_order_fibers_899 :
    sutherlandSmoothTrace 899 10 2=(605,690,683) ∧
    sutherlandSmoothTrace 1271 11 2=(256,715,1) ∧
    smoothFirstGCD 899 10 2=(5,31) ∧ smoothFirstGCD 1271 11 2=(5,1271) ∧
    let table (n e : ℕ) := ((List.range n).filter (fun a ↦ a.Coprime n)).map (smoothFirstGCD n e)
    let x := table 899 10; let y := table 1271 11
    x.length=840 ∧ y.length=1200 ∧
    [x.count (2,29),x.count (2,31),x.count (2,899),x.count (3,31),x.count (5,31)] =
      [112,48,8,96,576] ∧
    [y.count (2,41),y.count (2,31),y.count (2,1271),y.count (3,31),y.count (5,1271)] =
      [224,64,16,128,768] := by
  have t1 : sutherlandSmoothTrace 899 10 2=(605,690,683) := by decide +kernel
  have t2 : sutherlandSmoothTrace 1271 11 2=(256,715,1) := by decide +kernel
  refine ⟨t1,t2,by unfold smoothFirstGCD; rw [t1]; decide,
    by unfold smoothFirstGCD; rw [t2]; decide,?_⟩
  set_option maxRecDepth 12000 in
  decide +kernel

end MetaMathlibExt
