/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.List.GetD
public import Mathlib.Logic.Function.Iterate

/-!
# Khachiyan's ellipsoid method for rational linear feasibility: the algorithm

A total decision procedure for the feasibility of a system $A x \le b$ of $m$ linear inequalities
in $n$ unknowns with integer data, by the central-cut ellipsoid method in fixed-point arithmetic.
Every number the algorithm stores is an integer $q$, standing for the rational number
$q \cdot 2^{-p}$ for a fixed precision $p$; square roots are rounded down to integers and every
quotient is rounded down.

Each row is padded with two zero entries, so the ellipsoids live in dimension $d = n + 2 \ge 2$.
With $K$ one more than the largest magnitude of an input entry and $\beta$ the number of binary
digits of $K$, six exponents are explicit polynomials in $d$, $m$ and $\beta$: the radius
$2^{\sigma}$ of the initial ball (`boundExp`), the slack $2^{-e}$ of the relaxed system
(`slackExp`), the radius $2^{-\rho}$ of a ball inside the relaxed system (`radiusExp`), the
number $N$ of steps (`iterCount`), the box $2^{\tau}$ that bounds every stored number
(`boxExp`) and the precision $p$ (`precision`).

The method starts from the ball of radius $2^{\sigma}$ around the origin and performs $N$ steps.
A step tests whether the current centre $a$ satisfies the relaxed system $A a \le b + 2^{-e}$;
if it does, the method accepts. Otherwise it cuts with a violated row $c$, replacing the centre
$a$ and the matrix $A$ of the current ellipsoid by
$a' = a - \frac{1}{d+1} \frac{A c}{\sqrt{c^{\mathsf T} A c}}$ and
$A' = \frac{d^2}{d^2 - 1}\bigl(A - \frac{2}{d+1} \frac{A c c^{\mathsf T} A}
{c^{\mathsf T} A c}\bigr)$,
both rounded down to multiples of $2^{-p}$. A new centre or matrix with an entry outside
$[-2^{\tau}, 2^{\tau}]$ is discarded, which bounds the size of every stored number.

This follows the finite-precision central-cut ellipsoid method of Grötschel, Lovász and
Schrijver, which truncates an update of the same form after $p$ binary digits but with the factor
$\frac{2n^2+3}{2n^2}$ in place of $\frac{d^2}{d^2-1}$, enlarging each rounded ellipsoid. Here the
factor $\frac{d^2}{d^2-1}$ of the exact step is kept; the analysis (`Run`) instead follows a ball
whose radius shrinks slightly at each rounding. Grötschel, Lovász and Schrijver credit
L. G. Khachiyan (1979) with adapting the ellipsoid method to check the feasibility of a system of
linear inequalities in polynomial time.

## References

* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (§3.2, (3.2.2)–(3.2.7), pp. 87–88)][grotschel1988geometric]
* [M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*
  (introduction to Chapter 3, p. 64)][grotschel1988geometric]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LinearProgramming.Khachiyan

/-- **Signed integer from a magnitude–sign pair.** The pair $(k, s)$ of a natural number $k$ and a
boolean $s$ stands for the integer $k$ if $s$ is true and for $-k$ if $s$ is false. -/
def decodeInt (p : ℕ × Bool) : ℤ :=
  if p.2 then (p.1 : ℤ) else -(p.1 : ℤ)

/-- **Power of two.** For a natural number $k$, the integer $2^k$. -/
def pow2 (k : ℕ) : ℤ :=
  ((2 ^ k : ℕ) : ℤ)

/-- **Truncated dot product.** For finite sequences $u$ and $v$ of integers, the integer
$\sum_{j<d} u_j v_j$, where an entry beyond the end of a sequence counts as $0$. -/
def dotD (d : ℕ) (u v : List ℤ) : ℤ :=
  ((List.range d).map fun j => u.getD j 0 * v.getD j 0).sum

/-! ### Parameters -/

/-- **Largest magnitude of an instance.** For an instance given by a sequence of rows of
magnitude–sign pairs and a sequence of right-hand-side pairs, the largest magnitude $k$ among all
its pairs $(k, s)$, and $0$ if it has no pairs. -/
def maxMag (i : List (List (ℕ × Bool)) × List (ℕ × Bool)) : ℕ :=
  i.1.foldl (fun acc row => row.foldl (fun a x => max a x.1) acc)
    (i.2.foldl (fun a x => max a x.1) 0)

/-- **Exponent of the initial radius.** For $d$ unknowns, $m$ rows and size parameter $\beta$, the
number $\sigma = q (q + m + 2\beta + 1) + d + 1$ with $q = 2d + m$. The method starts from the ball
of radius $2^{\sigma}$ around the origin. -/
def boundExp (d m β : ℕ) : ℕ :=
  (2 * d + m) * ((2 * d + m) + m + 2 * β + 1) + d + 1

/-- **Exponent of the relaxation.** For $d$ unknowns, $m$ rows and size parameter $\beta$, the
number $e = m (m + d + 2\beta + 2) + m + 1$. The method accepts a centre $a$ when
$A a \le b + 2^{-e}$ holds row by row. -/
def slackExp (d m β : ℕ) : ℕ :=
  m * (m + d + 2 * β + 2) + m + 1

/-- **Exponent of the inner radius.** For $d$ unknowns, $m$ rows and size parameter $\beta$, the
number $\rho = e + d + \beta$, where $e$ is the exponent of the relaxation. When the entries of the
system have absolute value below $2^{\beta}$, the ball of radius $2^{-\rho}$ around any solution of
$A x \le b$ lies in the relaxed system $A x \le b + 2^{-e}$. -/
def radiusExp (d m β : ℕ) : ℕ :=
  slackExp d m β + d + β

/-- **Number of steps.** For $d$ unknowns, $m$ rows and size parameter $\beta$, the number
$N = 8 d^2 (\sigma + \rho + 1)$, where $\sigma$ and $\rho$ are the exponents of the initial and the
inner radius. -/
def iterCount (d m β : ℕ) : ℕ :=
  8 * d * d * (boundExp d m β + radiusExp d m β + 1)

/-- **Exponent of the box.** For $d$ unknowns, $m$ rows and size parameter $\beta$, the number
$\tau = 2N + 2\sigma + d + 2$, where $N$ is the number of steps and $\sigma$ the exponent of the
initial radius. Every entry of every centre and matrix the method keeps lies in
$[-2^{\tau}, 2^{\tau}]$. -/
def boxExp (d m β : ℕ) : ℕ :=
  2 * iterCount d m β + 2 * boundExp d m β + d + 2

/-- **Precision.** For $d$ unknowns, $m$ rows and size parameter $\beta$, the number
$p = 4 (\tau + \rho) + N + 2d + 20$, where $\tau$, $\rho$ and $N$ are the exponents of the box and
of the inner radius and the number of steps. A stored integer $q$ stands for $q \cdot 2^{-p}$. -/
def precision (d m β : ℕ) : ℕ :=
  4 * (boxExp d m β + radiusExp d m β) + iterCount d m β + 2 * d + 20

/-! ### One step -/

/-- **Violated relaxed row.** For integers $u_0, \dots, u_{d-1}$, standing for the centre
$a = 2^{-p} u$, an integer row $r$ and an integer right-hand side $b_r$, the test whether
$\sum_{j<d} r_j u_j > 2^p b_r + 2^{p-e}$. For $e \le p$ this says that $a$ violates the relaxed
inequality $\sum_{j<d} r_j a_j \le b_r + 2^{-e}$. -/
def violated (d p e : ℕ) (u row : List ℤ) (br : ℤ) : Bool :=
  decide (br * pow2 p + pow2 (p - e) < dotD d row u)

/-- **Separation.** For integer rows $A_0, \dots, A_{m-1}$, right-hand sides $b_0, \dots, b_{m-1}$
and a centre given by integers $u$, the pair of the flag true and the first row $A_r$ that the
violated-row test flags at $u$, or the pair of the flag false and the empty sequence if no row is
flagged. -/
def findCut (d p e : ℕ) (A : List (List ℤ)) (b u : List ℤ) : Bool × List ℤ :=
  (List.range A.length).foldl
    (fun acc r => if acc.1 then acc else
      if violated d p e u (A.getD r []) (b.getD r 0) then (true, A.getD r []) else acc)
    (false, [])

/-- **Matrix–vector product.** For an integer matrix $Q$, given by its rows, and an integer vector
$c$, the vector $\bigl(\sum_{j<d} Q_{ij} c_j\bigr)_{i<d}$, where missing entries count as $0$. -/
def mulVecD (d : ℕ) (Q : List (List ℤ)) (c : List ℤ) : List ℤ :=
  (List.range d).map fun i => dotD d (Q.getD i []) c

/-- **Rounded root of the cut norm.** For integer vectors $c$ and $w$, the integer
$\max\bigl(1, \lfloor \sqrt{g \cdot 2^p} \rfloor\bigr)$ with
$g = \max\bigl(0, \sum_{j<d} c_j w_j\bigr)$. In the method $w = Q c$ for the stored matrix
$Q = 2^p A$, and the result approximates $2^p \sqrt{c^{\mathsf T} A c}$. -/
def cutRoot (d p : ℕ) (c w : List ℤ) : ℤ :=
  ((max 1 (Nat.sqrt ((dotD d c w).toNat * 2 ^ p)) : ℕ) : ℤ)

/-- **Rounded cut direction.** For an integer vector $w$ and a positive integer $h$, the vector
$\bigl(\lfloor 2^p w_i / h \rfloor\bigr)_{i<d}$. With $w = Q c$, $Q = 2^p A$ and $h$ the rounded
root of the cut norm, it approximates $2^p A c / \sqrt{c^{\mathsf T} A c}$. -/
def cutDir (d p : ℕ) (w : List ℤ) (h : ℤ) : List ℤ :=
  (List.range d).map fun i => w.getD i 0 * pow2 p / h

/-- **Rounded centre update.** For integer vectors $u$ and $b$, the vector
$\bigl(u_i - \lfloor b_i / (d + 1) \rfloor\bigr)_{i<d}$. -/
def nextCenterD (d : ℕ) (u bv : List ℤ) : List ℤ :=
  (List.range d).map fun i => u.getD i 0 - bv.getD i 0 / ((d : ℤ) + 1)

/-- **Rounded matrix update.** For an integer matrix $Q$ and an integer vector $b$, the $d \times d$
matrix with entries $\bigl\lfloor d^2 \bigl((d + 1) 2^p Q_{ij} - 2 b_i b_j\bigr) / \bigl((d^2 - 1)(d
+ 1) 2^p\bigr) \bigr\rfloor$. In terms of $A = 2^{-p} Q$ and $\hat b = 2^{-p} b$ it is
$\frac{d^2}{d^2 - 1}\bigl(A - \frac{2}{d+1} \hat b \hat b^{\mathsf T}\bigr)$, rounded down to a
multiple of $2^{-p}$ and scaled by $2^p$. -/
def nextMatrixD (d p : ℕ) (Q : List (List ℤ)) (bv : List ℤ) : List (List ℤ) :=
  (List.range d).map fun i => (List.range d).map fun j =>
    (d : ℤ) ^ 2 *
        (((d : ℤ) + 1) * pow2 p * (Q.getD i []).getD j 0 - 2 * bv.getD i 0 * bv.getD j 0) /
      (((d : ℤ) ^ 2 - 1) * ((d : ℤ) + 1) * pow2 p)

/-- **Rounded central cut.** For a stored centre $u$, a stored matrix $Q$ and a cut vector $c$, the
pair of the rounded centre update of $u$ and the rounded matrix update of $Q$, both with the rounded
cut direction of $w = Q c$ and of the rounded root of the cut norm of $c$ and $w$. -/
def cutStep (d p : ℕ) (u : List ℤ) (Q : List (List ℤ)) (c : List ℤ) :
    List ℤ × List (List ℤ) :=
  (nextCenterD d u (cutDir d p (mulVecD d Q c) (cutRoot d p c (mulVecD d Q c))),
    nextMatrixD d p Q (cutDir d p (mulVecD d Q c) (cutRoot d p c (mulVecD d Q c))))

/-- **Box test.** For integers $B$ and $x$, the test whether $-B \le x \le B$. -/
def inBox (B x : ℤ) : Bool :=
  decide (x ≤ B) && decide (-B ≤ x)

/-- **State box test.** For a bound $B$, a stored centre $u$ and a stored matrix $Q$, the test
whether the entries $u_i$ and $Q_{ij}$ with $i, j < d$ all lie in $[-B, B]$, where missing entries
count as $0$. -/
def stateOK (d : ℕ) (B : ℤ) (u : List ℤ) (Q : List (List ℤ)) : Bool :=
  (List.range d).all (fun i => inBox B (u.getD i 0)) &&
    (List.range d).all fun i => (List.range d).all fun j => inBox B ((Q.getD i []).getD j 0)

/-- **One step of the method.** A state is a triple of a flag, which records acceptance, a stored
centre $u$ and a stored matrix $Q$. A state whose flag is set is kept. Otherwise, if no row is
violated at the centre (by the separation step), the flag is set. If a row $c$ is violated, the pair
$(u, Q)$ is replaced by the rounded central cut with $c$ when the new pair passes the state box test
with bound $B$, and the state is kept otherwise. -/
def step (d p e : ℕ) (B : ℤ) (A : List (List ℤ)) (b : List ℤ)
    (s : Bool × List ℤ × List (List ℤ)) : Bool × List ℤ × List (List ℤ) :=
  if s.1 then s else
    if (findCut d p e A b s.2.1).1 then
      (if stateOK d B (cutStep d p s.2.1 s.2.2 (findCut d p e A b s.2.1).2).1
          (cutStep d p s.2.1 s.2.2 (findCut d p e A b s.2.1).2).2 then
        (false, (cutStep d p s.2.1 s.2.2 (findCut d p e A b s.2.1).2).1,
          (cutStep d p s.2.1 s.2.2 (findCut d p e A b s.2.1).2).2)
      else s)
    else (true, s.2.1, s.2.2)

/-- **Initial state.** The flag unset, the zero centre with $d$ entries and the $d \times d$
diagonal matrix with diagonal entries $2^k$. -/
def initState (d k : ℕ) : Bool × List ℤ × List (List ℤ) :=
  (false, List.replicate d 0,
    (List.range d).map fun i => (List.range d).map fun j => if decide (i = j) then pow2 k else 0)

/-- **The ellipsoid method on a system.** For integer rows $A_0, \dots, A_{m-1}$ of length $d$, an
integer right-hand side $b$ and a size parameter $\beta$: the flag after $N$ steps of the method
with precision $p$, relaxation exponent $e$ and box bound $2^{\tau + p}$, from the initial state
whose matrix $2^{2\sigma + p} I$ stands for the ball of radius $2^{\sigma}$. Here $N$, $p$, $e$,
$\tau$ and $\sigma$ are the number of steps, the precision and the exponents of the relaxation, of
the box and of the initial radius at $(d, m, \beta)$. -/
def ellipsoidDecide (A : List (List ℤ)) (b : List ℤ) (d m β : ℕ) : Bool :=
  (Nat.iterate
    (step d (precision d m β) (slackExp d m β) (pow2 (boxExp d m β + precision d m β)) A b)
    (iterCount d m β)
    (initState d (2 * boundExp d m β + precision d m β))).1

/-- **Well-formedness of an instance.** For an instance given by a sequence of rows and a right-hand
side sequence, the test whether every row has the length of the first row and the right-hand side
has one entry per row. -/
def wellFormed (i : List (List (ℕ × Bool)) × List (ℕ × Bool)) : Bool :=
  i.1.all (fun row => decide (row.length = (i.1.getD 0 []).length)) &&
    decide (i.2.length = i.1.length)

/-- **Decision procedure for rational linear feasibility.** For an instance given by a sequence of
$m$ rows of magnitude–sign pairs and a sequence of right-hand-side pairs: accept exactly when the
instance is well formed and the ellipsoid method accepts the decoded system with every row padded by
two zero entries, in dimension $d = n + 2$, where $n$ is the length of the first row, with size
parameter $\beta$ the number of binary digits of one more than the largest magnitude of the
instance. -/
def lpAlgo (i : List (List (ℕ × Bool)) × List (ℕ × Bool)) : Bool :=
  wellFormed i &&
    ellipsoidDecide (i.1.map fun row => row.map decodeInt ++ [0, 0]) (i.2.map decodeInt)
      ((i.1.getD 0 []).length + 2) i.1.length (Nat.size (maxMag i + 1))

end Cslib.Algorithms.Lean.LinearProgramming.Khachiyan
