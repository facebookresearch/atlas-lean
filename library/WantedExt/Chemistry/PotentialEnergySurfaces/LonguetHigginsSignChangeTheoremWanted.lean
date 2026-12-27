/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Homotopy.Path
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # Longuet-Higgins sign-change theorem -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Matrix

/-- **Normalized ground eigenvector.** A vector $u\in\mathbb R^n$ is a normalized ground
eigenvector of the real matrix $A$ when $u\cdot u=1$ and $Au=e\,u$ for a real $e$ that is at most
every real root of the characteristic polynomial of $A$.

Source: H. C. Longuet-Higgins, *The intersection of potential energy surfaces in polyatomic
molecules*, Proceedings of the Royal Society of London. A 344 (1975) (abstract, p. 147), where the
wave function of an electronic state is transported round a loop,
<https://doi.org/10.1098/rspa.1975.0095>. -/
def IsGroundEigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : Prop :=
  u ⬝ᵥ u = 1 ∧ ∃ e : ℝ, A *ᵥ u = e • u ∧ ∀ μ ∈ A.charpoly.roots, e ≤ μ

/-- **Degenerate ground level.** A real square matrix $A$ has a degenerate ground level when some
real $e$, at most every real root of its characteristic polynomial, is a root of multiplicity at
least $2$.

Source: H. C. Longuet-Higgins, *The intersection of potential energy surfaces in polyatomic
molecules*, Proceedings of the Royal Society of London. A 344 (1975) (abstract, p. 147), where the
state becomes degenerate with another one, <https://doi.org/10.1098/rspa.1975.0095>. -/
def IsGroundDegenerate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ e : ℝ, 2 ≤ Polynomial.rootMultiplicity e A.charpoly ∧ ∀ μ ∈ A.charpoly.roots, e ≤ μ

/-- **Ground-state sign of a loop.** For a family $H$ of real $n\times n$ matrices on $E$, the
curve $\gamma:[0,1]\to E$ has ground-state sign $w\in\{\pm1\}$ when some continuous
$u:[0,1]\to\mathbb R^n$ with $u(t)$ a normalized ground eigenvector of $H(\gamma(t))$ for every
$t$ satisfies $u(1)=w\,u(0)$.

Source: H. C. Longuet-Higgins, *The intersection of potential energy surfaces in polyatomic
molecules*, Proceedings of the Royal Society of London. A 344 (1975) (abstract, p. 147), where the
wave function changes sign when transported adiabatically round a loop,
<https://doi.org/10.1098/rspa.1975.0095>. -/
def HasGroundSign {E : Type*} {n : ℕ} (H : E → Fin n → Fin n → ℝ) (γ : unitInterval → E)
    (w : ℤˣ) : Prop :=
  ∃ u : unitInterval → Fin n → ℝ, Continuous u ∧
    (∀ t, IsGroundEigenvector (Matrix.of (H (γ t))) (u t)) ∧ u 1 = ((w : ℤ) : ℝ) • u 0

/-- **Longuet-Higgins theorem, sign of a loop.** As stated by Longuet-Higgins (1975, body of the
article), the target statement to prove here: let $n\ge2$, let $M\subseteq\mathbb R^m$ be open and
connected, and let $H:\mathbb R^m\to\mathbb R^{n\times n}$ be continuous on $M$ with $H(R)$
symmetric for $R\in M$. Let $\gamma:[0,1]\to\mathbb R^m$ be a continuous closed curve,
$\gamma(0)=\gamma(1)$, such that for every $t$, $\gamma(t)\in M$ and $H(\gamma(t))$ has no
degenerate ground level. Then some continuous $u:[0,1]\to\mathbb R^n$ has $u(t)$ a normalized ground
eigenvector of $H(\gamma(t))$ for every $t$, and there is exactly one $w\in\{\pm1\}$ with
$u(1)=w\,u(0)$ for every such $u$.

Source: H. C. Longuet-Higgins, *The intersection of potential energy surfaces in polyatomic
molecules*, Proceedings of the Royal Society of London. A 344 (1975) (abstract, p. 147),
<https://doi.org/10.1098/rspa.1975.0095>; the existence and uniqueness of the sign along a loop
are credited to the body of the same article (not read; unverified). -/
public theorem_wanted groundSign_existsUnique {m n : ℕ} (hn : 2 ≤ n)
    (M : Set (EuclideanSpace ℝ (Fin m))) (hM : IsOpen M) (hMc : IsConnected M)
    (H : EuclideanSpace ℝ (Fin m) → Fin n → Fin n → ℝ) (hH : ContinuousOn H M)
    (hsym : ∀ R ∈ M, ∀ i j, H R i j = H R j i)
    (γ : unitInterval → EuclideanSpace ℝ (Fin m)) (hγ : Continuous γ) (hloop : γ 0 = γ 1)
    (hγM : ∀ t, γ t ∈ M ∧ ¬ IsGroundDegenerate (Matrix.of (H (γ t)))) :
    (∃ u : unitInterval → Fin n → ℝ, Continuous u ∧
      ∀ t, IsGroundEigenvector (Matrix.of (H (γ t))) (u t)) ∧
    ∃! w : ℤˣ, ∀ u : unitInterval → Fin n → ℝ, Continuous u →
      (∀ t, IsGroundEigenvector (Matrix.of (H (γ t))) (u t)) → u 1 = ((w : ℤ) : ℝ) • u 0

/-- **Longuet-Higgins theorem, homotopy invariance and obstruction.** As stated by Longuet-Higgins
(1975, abstract p. 147 and body of the article), the target statement to prove here: with $n$, $M$
and $H$ as in the sign-of-a-loop statement, let $N$ be the set of points $R\in M$ at which $H(R)$
has no degenerate ground level. Then:

* for loops $p,q$ in $N$ based at the same point and homotopic in $N$ relative to their
  endpoints, if $p$ has ground-state sign $w$ then so does $q$;
* if $p$ and $q$ have ground-state signs $w_1$ and $w_2$, their concatenation has sign $w_1w_2$;
* if a closed curve $\gamma$ has ground-state sign $-1$ and $F:\mathbb C\to\mathbb R^m$ is
  continuous on the closed unit disc, maps it into $M$ and satisfies
  $\gamma(t)=F(e^{2\pi i t})$ for $t\in[0,1]$, then $H(F(z))$ has a degenerate ground level for
  some $z$ with $|z|\le1$.

Source: H. C. Longuet-Higgins, *The intersection of potential energy surfaces in polyatomic
molecules*, Proceedings of the Royal Society of London. A 344 (1975) (abstract, p. 147), which
states that a sign change round a loop forces a degeneracy at some point within the loop,
<https://doi.org/10.1098/rspa.1975.0095>; homotopy invariance and multiplicativity are credited to
the body of the same article (not read; unverified). -/
public theorem_wanted groundSign_homomorphism {m n : ℕ} (hn : 2 ≤ n)
    (M : Set (EuclideanSpace ℝ (Fin m))) (hM : IsOpen M) (hMc : IsConnected M)
    (H : EuclideanSpace ℝ (Fin m) → Fin n → Fin n → ℝ) (hH : ContinuousOn H M)
    (hsym : ∀ R ∈ M, ∀ i j, H R i j = H R j i) :
    (∀ (x : {R // R ∈ M ∧ ¬ IsGroundDegenerate (Matrix.of (H R))}) (p q : Path x x),
      p.Homotopic q → ∀ w : ℤˣ,
      HasGroundSign H (fun t => (p t : EuclideanSpace ℝ (Fin m))) w →
        HasGroundSign H (fun t => (q t : EuclideanSpace ℝ (Fin m))) w) ∧
    (∀ (x : {R // R ∈ M ∧ ¬ IsGroundDegenerate (Matrix.of (H R))}) (p q : Path x x)
      (w₁ w₂ : ℤˣ),
      HasGroundSign H (fun t => (p t : EuclideanSpace ℝ (Fin m))) w₁ →
        HasGroundSign H (fun t => (q t : EuclideanSpace ℝ (Fin m))) w₂ →
          HasGroundSign H (fun t => ((p.trans q) t : EuclideanSpace ℝ (Fin m))) (w₁ * w₂)) ∧
    ∀ (γ : unitInterval → EuclideanSpace ℝ (Fin m)) (F : ℂ → EuclideanSpace ℝ (Fin m)),
      ContinuousOn F (Metric.closedBall 0 1) → (∀ z ∈ Metric.closedBall (0 : ℂ) 1, F z ∈ M) →
      (∀ t : unitInterval,
        γ t = F (Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I))) →
      HasGroundSign H γ (-1) →
        ∃ z ∈ Metric.closedBall (0 : ℂ) 1, IsGroundDegenerate (Matrix.of (H (F z)))

/-- **Longuet-Higgins theorem, counting conical intersections.** As stated by Longuet-Higgins (1975,
body of the article), the target statement to prove here: with $n$ and $M$ as in the sign-of-a-loop
statement, let $H$ be of class $C^1$ on $M$ with symmetric values there, and let
$F:\mathbb C\to\mathbb R^m$ be of class $C^1$ on the closed unit disc, map it into $M$, and trace
the closed curve $\gamma(t)=F(e^{2\pi i t})$, $t\in[0,1]$. Suppose the points $z$ of the closed disc
at which $H(F(z))$ has a degenerate ground level form a finite set $P$ of points with $|z|<1$, and
that at each $z\in P$ the ground level $e$ of $H(F(z))$ is a root of multiplicity exactly $2$ of the
characteristic polynomial and the family $z\mapsto H(F(z))$ on $\mathbb C\cong\mathbb R^2$ has a
transverse conical intersection at $z$ for $e$. Then $\gamma$ has ground-state sign $(-1)^{|P|}$.

Source: H. C. Longuet-Higgins, *The intersection of potential energy surfaces in polyatomic
molecules*, Proceedings of the Royal Society of London. A 344 (1975) (abstract, p. 147),
<https://doi.org/10.1098/rspa.1975.0095>; the parity count of conical intersections inside the
loop is credited to the body of the same article (not read; unverified). -/
public theorem_wanted groundSign_eq_neg_one_pow_card {m n : ℕ} (hn : 2 ≤ n)
    (M : Set (EuclideanSpace ℝ (Fin m))) (hM : IsOpen M) (hMc : IsConnected M)
    (H : EuclideanSpace ℝ (Fin m) → Fin n → Fin n → ℝ) (hH : ContDiffOn ℝ 1 H M)
    (hsym : ∀ R ∈ M, ∀ i j, H R i j = H R j i)
    (F : ℂ → EuclideanSpace ℝ (Fin m)) (hF : ContDiffOn ℝ 1 F (Metric.closedBall 0 1))
    (hFM : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, F z ∈ M)
    (γ : unitInterval → EuclideanSpace ℝ (Fin m))
    (hγ : ∀ t : unitInterval, γ t = F (Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I)))
    (pts : Finset ℂ)
    (hpts : {z ∈ Metric.closedBall (0 : ℂ) 1 | IsGroundDegenerate (Matrix.of (H (F z)))} = ↑pts)
    (hint : ∀ p ∈ pts, ‖p‖ < 1)
    (hcone : ∀ p ∈ pts, ∃ e : ℝ,
      Polynomial.rootMultiplicity e (Matrix.of (H (F p))).charpoly = 2 ∧
      (∀ μ ∈ (Matrix.of (H (F p))).charpoly.roots, e ≤ μ) ∧
      IsTransverseConicalIntersectionAt (fun z => H (F z)) p e) :
    HasGroundSign H γ ((-1) ^ pts.card)

end WantedExt.Chemistry.PotentialEnergySurfaces
