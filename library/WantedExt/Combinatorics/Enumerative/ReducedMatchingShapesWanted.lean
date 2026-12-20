/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.Enumerative.ReducedMatchingSeries
public import MathlibExt.Combinatorics.Enumerative.ReducedMatchingShapes
public import MathlibExt.RingTheory.PowerSeries.DFinite

/-!
# Enumeration of reduced shapes of noncrossing matchings

The matching and shape series use one power of the size variable per arc. The series for shapes
realized at fixed length instead uses one power per vertex of the original structure and counts
an image, not its preimages. The formal identities do not require the upper bounds on the
parameters used for the shape asymptotics. The declarations below are targets, not proofs.

## A separate derivation in the Catalan case

For $k=2$, the matching series is the Catalan series $C(y)=(1-\sqrt{1-4y})/(2y)$.
Write $t=x^{2\sigma}$ and $d=1+2t-tx$. Substituting in the formula for fixed length gives
$(1-x)L(x)=(1+t)C(t(1+t)/d^2)/d=(d-\sqrt{d^2-4t(1+t)})/(2t)$, with the square root
chosen to equal one at the origin. This explains why a zero of $d$ need not be a singularity
of $L$. For $2\le\sigma\le10$ there are such complex zeros inside $|x|<\zeta$. At those points
$t\ne0$ since $d(0)=1$. Also $t=-1$ would give $d=x-1$, so $d=0$ would imply $x=1$ and
$t=1$, a contradiction. The radicand therefore does not vanish at these zeros: they are removable
in the full generating function, even though the prefactor and substitution have poles.

## References

* [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
  (§2, Lemma 2.2; §3, Theorems 3.1–3.2)][reidys2009shapes]. Numbering refers to this version.
* [C. M. Reidys and R. R. Wang, *Shapes of RNA Pseudoknot Structures*][reidys2010shapes]
  (journal edition).
-/

@[expose] public section

set_option autoImplicit false

namespace ReducedMatchingShape

open PowerSeries
open scoped BigOperators

/-- **Matching series and its dominant singularity.** For $k\ge2$, let $a_n=f_k(2n,0)$ count
perfect matchings on $2n$ vertices without a $k$-crossing. Then $F_k(z)=\sum_{n\ge0}a_n z^n$
is D-finite and has unique dominant singularity $\rho_k^2$, where $\rho_k=1/(2k-2)$.
For some $c>0$, $a_n\sim c n^{-\alpha_k}(2k-2)^{2n}$, with $\alpha_k=(k-1)^2+(k-1)/2$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§2, differential equation and matching asymptotics following Table 1)][reidys2009shapes]. -/
theorem_wanted matchingSeries_properties (k : ℕ) (hk : 2 ≤ k) :
    PowerSeries.IsDFinite (ordinary (matchingCount k)) ∧
    UniqueDominant (ordinary (matchingCount k)) (rho k ^ 2) ∧
    HasShapeAsymptotic (matchingCount k) k (rho k ^ 2)

/-- **Recurrence for matchings with short arcs.** Let $g_k(n,m)$ count $k$-noncrossing perfect
matchings with $n$ arcs, exactly $m$ of length one. For $k\ge2$ and $0\le m\le n$,
$(m+1)g_k(n+1,m+1)=(m+1)g_k(n,m+1)+(2n+1-m)g_k(n,m)$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§2, Lemma 2.2)][reidys2009shapes]. -/
theorem_wanted markedMatching_recurrence (k n m : ℕ) (hk : 2 ≤ k) (hm : m ≤ n) :
    (m + 1) * markedMatchingCount k (n + 1) (m + 1) =
      (m + 1) * markedMatchingCount k n (m + 1) + (2 * n + 1 - m) * markedMatchingCount k n m

/-- **Bivariate matching series.** For $k\ge2$, let $G_k(x,u)=\sum_{n\ge0}\sum_{m=0}^n
g_k(n,m)x^n u^m$ mark arcs by $x$ and length-one arcs by $u$. With $D=1+x-ux$ and
$F_k(x)=\sum_{n\ge0} f_k(2n,0)x^n$, one has $G_k(x,u)=D^{-1}F_k(x/D^2)$ and
$G_k(x,1)=F_k(x)$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§2, Lemma 2.2 and its proof)][reidys2009shapes]. -/
theorem_wanted markedMatching_series (k : ℕ) (hk : 2 ≤ k) :
    let x : PowerSeries (Polynomial ℚ) := X
    let v := (1 + x - marker * x).invOfUnit 1
    marked (markedMatchingCount k) = v * subst (x * v ^ 2) (ordinary (matchingCount k)) ∧
      PowerSeries.map (Polynomial.evalRingHom 1) (marked (markedMatchingCount k)) =
        ordinary (matchingCount k)

/-- **Shape reduction preserves the crossing bound.** Let $k\ge2$ and start with any partial
matching on $n$ ordered vertices without $k$ mutually crossing arcs; length-one arcs are
permitted. Deleting isolates and then contracting stacks gives a perfect matching on its
remaining vertices with no $k$-crossing and every stack a singleton. The source starts with a
canonical structure; inserting an isolate in each length-one arc of a partial matching gives
such a structure for $\sigma=1$ without changing the diagram obtained after deleting isolates.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, level-five shape definition and matching projection)][reidys2009shapes]. -/
theorem_wanted shape_mem_shapes (k n : ℕ) (hk : 2 ≤ k) {a : Finset Arc}
    (ha : a ∈ diagrams k n 1) :
    let d := shape ⟨n, a⟩
    d.arcs ∈ shapes k d.size

/-- **Counting the fibres of matching reduction.** For $k\ge2$, $n\ge1$ and $0\le m\le n$,
$g_k(n,m)=\sum_{b=0}^{n-m}\binom{n-1}{b}i_k(n-b,m)$. Here $b$ counts the arcs lost in
contracting stacks, while $m$ counts the short arcs before and after contraction.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, proof of Theorem 3.1(a))][reidys2009shapes]. -/
theorem_wanted matching_core_fibres (k n m : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (hm : m ≤ n) :
    markedMatchingCount k n m = ∑ b ∈ Finset.range (n - m + 1),
      (n - 1).choose b * markedShapeCount k (n - b) m

/-- **Minimum length realizing a shape.** For $k\ge2$ and $\sigma\ge1$, let a reduced
$k$-noncrossing perfect matching have $s$ arcs, of which $m$ have length one. It is realized
by a canonical structure of length exactly $n$ if and only if $2\sigma s+m\le n$.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, proof of Theorem 3.2(a))][reidys2009shapes]. -/
theorem_wanted realized_iff_minLength (k σ n s : ℕ) (hk : 2 ≤ k) (hσ : 1 ≤ σ)
    {a : Finset Arc} (ha : a ∈ shapes k (2 * s)) :
    (⟨2 * s, a⟩ : Diagram) ∈ realized k σ n ↔ 2 * σ * s + shortArcs a ≤ n

/-- **Enumeration of level-five matching shapes.** Fix $k\ge2$ and write $F_k$ for the
ordinary series of perfect matchings by number of arcs. In $I_k(z,u)$, $z$ counts shape arcs
and $u$ counts short arcs. Put $d(z,u)=1+2z-zu$ and $h(z,u)=z(1+z)/d(z,u)^2$. Then
$I_k(z,u)=(1+z)F_k(h(z,u))/d(z,u)$ and $I_k(z)=I_k(z,1)=F_k(z/(1+z))$.
For $\sigma\ge1$ put $t=x^{2\sigma}$. The series counting distinct shapes by the length of
the realizing structures is $L(x)=(1+t)F_k(h(t,x))/((1-x)d(t,x))$.

Let $\rho_k=1/(2k-2)$ and $\alpha_k=(k-1)^2+(k-1)/2$. For $2\le k\le9$, the least positive
solution of $z/(1+z)=\rho_k^2$ is $\mu_k=\rho_k^2/(1-\rho_k^2)$, the unique dominant
singularity of $I_k(z)$, and $[z^n]I_k(z)\sim c_k n^{-\alpha_k}\mu_k^{-n}$ with $c_k>0$.
In that same range and for $1\le\sigma\le10$, the least positive solution $\zeta$ of
$h(t,x)=\rho_k^2$ with $d(t,x)\ne0$ is the unique dominant singularity of $L$, and
$[x^n]L(x)\sim c_{k,\sigma} n^{-\alpha_k}\zeta^{-n}$ with $c_{k,\sigma}>0$.

The singularities here are those of the full generating functions. The stated identities
and ratio asymptotics are in the theorems; uniqueness on the convergence circles is in the proofs.

Source: [C. M. Reidys and R. R. Wang, *Shapes of RNA pseudoknot structures*
(§3, Theorems 3.1–3.2 and their proofs, part (b) for uniqueness)][reidys2009shapes]. -/
theorem_wanted reducedMatchingShapeEnumeration (k : ℕ) (hk : 2 ≤ k) :
    let F := ordinary (matchingCount k)
    let I := marked (markedShapeCount k)
    let z : PowerSeries (Polynomial ℚ) := X
    let x : PowerSeries ℚ := X
    I = (1 + z) * denomInv z marker * subst (inner z marker) F ∧
    PowerSeries.map (Polynomial.evalRingHom 1) I = ordinary (shapeCount k) ∧
    ordinary (shapeCount k) = subst (x * (1 + x)⁻¹) F ∧
    (k ≤ 9 → IsLeast {r : ℝ | 0 < r ∧ r / (1 + r) = rho k ^ 2} (mu k) ∧
      UniqueDominant (ordinary (shapeCount k)) (mu k) ∧
      HasShapeAsymptotic (shapeCount k) k (mu k)) ∧
    ∀ σ : ℕ, 1 ≤ σ →
      let t := x ^ (2 * σ)
      ordinary (realizedCount k σ) =
        (1 - x)⁻¹ * (1 + t) * denomInv t x * subst (inner t x) F ∧
      (k ≤ 9 → σ ≤ 10 → ∃ ζ : ℝ, IsLeast (lengthRoots k σ) ζ ∧
        UniqueDominant (ordinary (realizedCount k σ)) ζ ∧
        HasShapeAsymptotic (realizedCount k σ) k ζ)

end ReducedMatchingShape
