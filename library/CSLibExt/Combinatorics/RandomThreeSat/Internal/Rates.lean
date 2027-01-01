/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Packed

/-!
# Integer checks for a mixed-degree supersolution

All interval endpoints use the denominator `clock`; the unnormalised Bernstein coefficients
of the mixed-degree table use `scale`. The two arguments `x`, `z` of a homogeneous polynomial
stand for `1 - s`, `s` before clearing denominators. The two evaluations for `checkPacked`
use `(1, 1)` and `(1, radix)`; `(0, 1)` gives the right endpoint.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

namespace Rates

/-- Common denominator for the two clocks at the endpoints of each slab. -/
def clock : ℕ := 10 ^ 10

/-- Integer scale used to store the degree and tail coefficients. -/
def scale : ℕ := 10 ^ 28

/-- Evaluation base for the packed polynomial tests. -/
def radix : ℕ := 2 ^ 2650

/-- Last term and partial sum in a rounded exponential series. -/
def expTerms (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (scale, scale)
  | k + 1 =>
    let (u, s) := expTerms a k
    let v := u * 264 * a ^ 2 / (25 * (k + 1) * clock ^ 2)
    (v, s + v)

/-- Scaled upper approximation to the Gaussian factor at a grid point. -/
def poissonBase (a : ℕ) : ℕ := scale ^ 2 / (expTerms a 64).2 + 1

/-- Round a scaled exponential factor times the factorial weight upwards. -/
def initial (p i j : ℕ) : ℕ :=
  p * 132 ^ (i + j) / (25 ^ (i + j) * i.factorial * j.factorial) + 1

/-- Five coefficients of a homogeneous polynomial of degree four. -/
structure Curve where
  /-- Coefficient of the fourth power of the left coordinate. -/
  u₀ : ℕ
  /-- Coefficient of the term linear in the right coordinate. -/
  u₁ : ℕ
  /-- Coefficient of the product of the squared coordinates. -/
  u₂ : ℕ
  /-- Coefficient of the term linear in the left coordinate. -/
  u₃ : ℕ
  /-- Coefficient of the fourth power of the right coordinate. -/
  u₄ : ℕ

variable {R : Type} [CommSemiring R]

/-- Evaluate the homogeneous quartic in a commutative semiring. -/
def Curve.eval (u : Curve) (x z : R) : R :=
  (((↑u.u₄*z + ↑u.u₃*x)*z + ↑u.u₂*x^2)*z + ↑u.u₁*x^3)*z + ↑u.u₀*x^4

/-- Endpoint clocks and a packed triangular table of degree profiles. -/
structure Slab where
  /-- Initial reading of the decreasing clock. -/
  a : ℕ
  /-- Final reading of the decreasing clock. -/
  b : ℕ
  /-- Initial reading of the increasing clock. -/
  y : ℕ
  /-- Final reading of the increasing clock. -/
  w : ℕ
  /-- Packed quartics in triangular order, with five 128-bit fields per entry. -/
  data : ℕ

/-- Decode a quartic, using an endpoint chord beyond the stored square. -/
def Slab.entry (s : Slab) (i j : ℕ) : Curve :=
  if max i j > 16 then
    let l := initial (poissonBase s.a) i j
    let r := initial (poissonBase s.b) i j
    ⟨l, 3*l+r, 3*l+3*r, l+3*r, r⟩
  else
    let k := max i j * (max i j - 1) / 2 + min i j - 1
    let word := s.data >>> (640 * k)
    let field := fun t => (word >>> (128 * t)) % (2 ^ 128)
    ⟨field 0, field 1, field 2, field 3, field 4⟩

/-- Homogeneous polynomial formed from the coefficientwise positive transport deficits. -/
def Slab.rate (s : Slab) (i j : ℕ) (x z : R) : R :=
  let u := s.entry i j
  let v := s.entry (i+1) j
  let w := s.entry i (j+1)
  let h := 2*(s.a-s.b)
  let c₀ := h*((i+1)*v.u₀+(j+1)*w.u₀)
  let c₁ := h*((i+1)*v.u₁+(j+1)*w.u₁)
  let c₂ := h*((i+1)*v.u₂+(j+1)*w.u₂)
  let c₃ := h*((i+1)*v.u₃+(j+1)*w.u₃)
  let c₄ := h*((i+1)*v.u₄+(j+1)*w.u₄)
  let D := clock^2
  let r₀ := s.a*c₀ + 4*u.u₀*D - u.u₁*D
  let r₁ := s.a*c₁+s.b*c₀+(8*u.u₀+3*u.u₁)*D - (2*u.u₁+2*u.u₂)*D
  let r₂ := s.a*c₂+s.b*c₁+(4*u.u₀+6*u.u₁+2*u.u₂)*D - (u.u₁+4*u.u₂+3*u.u₃)*D
  let r₃ := s.a*c₃+s.b*c₂+(3*u.u₁+4*u.u₂+u.u₃)*D - (2*u.u₂+6*u.u₃+4*u.u₄)*D
  let r₄ := s.a*c₄+s.b*c₃+(2*u.u₂+2*u.u₃)*D - (3*u.u₃+8*u.u₄)*D
  let r₅ := s.b*c₄ + u.u₃*D - 4*u.u₄*D
  ((((↑r₅*z+↑r₄*x)*z+↑r₃*x^2)*z+↑r₂*x^3)*z+↑r₁*x^4)*z+↑r₀*x^5

/-- Aggregated occurrence counts, pair counts and free action rates. -/
@[ext] structure Moments (R : Type) where
  /-- Total mixed occurrence weight. -/
  size : R
  /-- Same-sign ordered pair weight. -/
  same : R
  /-- Weight of pairs with one occurrence of each sign. -/
  mixed : R
  /-- Demand for true occurrences. -/
  pos : R
  /-- Demand for false occurrences. -/
  neg : R

/-- Add one degree type and its action rate to the running moments. -/
def addCell (v : Moments R) (i j : ℕ) (u r : R) : Moments R :=
  ⟨v.size + ↑(i+j)*u, v.same + ↑(i*(i-1)+j*(j-1))*u, v.mixed + ↑(i*j)*u,
    v.pos + ↑i*r, v.neg + ↑j*r⟩

/-- Accumulate the first entries of one constant-degree diagonal. -/
def diagonal (s : Slab) (x z : R) (d : ℕ) : ℕ → Moments R
  | 0 => ⟨0, 0, 0, 0, 0⟩
  | l + 1 =>
    let acc := diagonal s x z d l
    let j := l+1
    let i := d-j
    if i > 16 then acc else
      let m : R := if i = j then 1 else 2
      addCell acc i j (m * (s.entry i j).eval x z) (m * s.rate i j x z)

/-- Combine two weighted collections of moments coordinatewise. -/
def combine (v w : Moments R) (p r : R) : Moments R :=
  ⟨v.size*p+w.size*r, v.same*p+w.same*r, v.mixed*p+w.mixed*r,
    v.pos*p+w.pos*r, v.neg*p+w.neg*r⟩

/-- Evaluate the weighted diagonal sums by descending total degree. -/
def total (s : Slab) (x z p r : R) : ℕ → Moments R
  | 0 => diagonal s x z 32 16
  | k + 1 =>
    let d := 31-k
    combine (total s x z p r k) (diagonal s x z d (d/2)) p (r^(k+1))

/-- The two sides of a comparison after clearing denominators. -/
@[ext] structure Test (R : Type) where
  /-- Quantity to be bounded. -/
  lhs : R
  /-- Proposed upper bound. -/
  rhs : R

/-- Three interval constraints and one terminal constraint. -/
@[ext] structure Conditions (R : Type) where
  /-- Test for a nonempty reserve of pure occurrences. -/
  reserve : Test R
  /-- Test for available positive demand. -/
  positive : Test R
  /-- Test for available negative demand. -/
  negative : Test R
  /-- Endpoint branching test. -/
  terminal : Test R

/-- Equality of the five moments suffices for record equality. -/
add_decl_doc Moments.ext

/-- Two moment records agree precisely when their five components do. -/
add_decl_doc Moments.ext_iff

/-- Matching both sides identifies two comparisons. -/
add_decl_doc Test.ext

/-- Two comparisons are equal precisely when both sides agree. -/
add_decl_doc Test.ext_iff

/-- Matching all four comparisons identifies two test suites. -/
add_decl_doc Conditions.ext

/-- Two test suites coincide precisely when their individual comparisons coincide. -/
add_decl_doc Conditions.ext_iff

/-- Form the four homogeneous comparisons at the supplied arguments. -/
def conditions (s : Slab) (x z : R) : Conditions R :=
  let f := x+z
  let A := ↑s.a*x+↑s.b*z
  let Y := ↑s.y*x+↑s.w*z
  let X := ↑(s.a-s.y)*x+↑(s.b-s.w)*z
  let B := X*(A+Y)
  let r := (↑clock*f)^2
  let h : R := ↑(s.a-s.b)
  let t : R := ↑(s.w-s.y)
  let v := total s x z B r 30
  let extra := 38562 * poissonBase s.b * s.a^32 / clock^32 + 1
  let ts := (↑(176*extra/100000+1 : ℕ) : R)*r^30*f^4
  let td := (↑(243*extra/10000+1 : ℕ) : R)*r^30*f^4
  let th := (↑(715*extra/100000+1 : ℕ) : R)*r^30*f^4
  let D := v.same+td
  let H := v.mixed+th
  let Q := 264*↑scale*r^30*f^4
  let eps := 25*↑(scale/1000000)*r^30*f^4
  ⟨⟨25*(B*v.size+ts*r)+eps*r,X*↑clock*f*Q⟩,
   ⟨(50*Y*t*D+eps*h*↑clock*f)*r+25*v.pos*B,h*↑clock*f*Q*r⟩,
   ⟨(100*Y*t*H+eps*t*↑clock*f)*r+25*v.neg*B,t*↑clock*f*Q*r⟩,
   ⟨50*A*(D+2*H)+eps*↑clock*f,↑clock*f*Q⟩⟩

/-- Apply the digit test to the two evaluations of a comparison. -/
def checkPair (a b : Test ℕ) : Bool := checkPacked radix 68 a.lhs b.lhs a.rhs b.rhs

/-- Check the clock ordering and all three interval comparisons. -/
def checkSlab (s : Slab) : Bool :=
  let l := conditions s 1 1
  let r := conditions s 1 radix
  s.b < s.a && s.a ≤ clock && s.y < s.w && s.w < s.b &&
    checkPair l.reserve r.reserve && checkPair l.positive r.positive &&
      checkPair l.negative r.negative

/-- Test the final branching comparison at the right endpoint. -/
def checkEnd (s : Slab) : Bool :=
  let v := (conditions s 0 1).terminal
  v.lhs ≤ v.rhs

/-- Test the lower triangular part of the positive degree square. -/
def checkGrid (f : ℕ → ℕ → Bool) : Bool :=
  (List.range 16).all fun i => (List.range (i + 1)).all fun j => f (i+1) (j+1)

/-- Check the initial clocks and the initial lower bounds on the stored triangle. -/
def checkStart (s : Slab) : Bool :=
  s.a == clock && s.y == 0 &&
    checkGrid fun i j => initial (poissonBase clock) i j ≤ (s.entry i j).u₀

/-- Check clock agreement and domination on the stored triangle at a join. -/
def checkJoin (s t : Slab) : Bool :=
  s.b == t.a && s.w == t.y &&
    checkGrid fun i j => (s.entry i j).u₄ ≤ (t.entry i j).u₀

end Rates

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
