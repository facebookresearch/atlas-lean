/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.Polynomial.RealRooted

@[expose] public section

open scoped BigOperators

namespace WantedExt.Algebra.DiscreteHyperbolicityPreserverWanted

/-- **Discrete hyperbolicity preserver.** A real-linear operator on $\mathbb R[x]$ of the form
$T(p)(x)=\sum_{j=0}^{k}q_j(x)p(x-j)$, with $k$ a nonnegative integer and $q_j\in\mathbb R[x]$,
is a discrete hyperbolicity preserver if and only if, for every nonzero real-rooted $p$ of mesh
at least $1$, either $T(p)=0$ or $T(p)$ is nonzero and real-rooted with mesh at least $1$.

Real-rooted means that all complex roots are real, with no restriction on their signs. For a
nonzero real-rooted polynomial of degree $n$, list its roots with multiplicity as
$r_1\le\cdots\le r_n$. Its mesh is $+\infty$ if $n\le 1$, and
$\min_{1\le i<n}(r_{i+1}-r_i)$ otherwise. A repeated root gives mesh zero. No mesh is assigned
to the zero polynomial.

Source: P. Brändén, I. Krasikov and B. Shapiro, *Elements of Pólya-Schur theory in the finite
difference setting*, Proc. Amer. Math. Soc. 144 (2016), 4831–4843; locations in
arXiv:1204.2963v2, §1, pp. 1–2, (1) and Definition 1. O. Katkova, M. Tyaglov and
A. Vishnyakova, *Hermite-Poulain theorems for linear finite difference operators*,
Constr. Approx. 52 (2020), 357–393; arXiv:1901.06398v1, §1, Definition 1.8, p. 4. -/
def_wanted isDiscreteHyperbolicityPreserver :
    let Operator :=
      {T : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ //
        ∃ (k : ℕ) (q : Fin (k + 1) → Polynomial ℝ), ∀ p : Polynomial ℝ,
          T p = ∑ j : Fin (k + 1), q j * p.comp (Polynomial.X - Polynomial.C (j.val : ℝ))}
    let mesh (r : List ℝ) : WithTop ℝ :=
      (List.zipWith (fun x y : ℝ => ((y - x : ℝ) : WithTop ℝ)) r (r.drop 1)).foldr min ⊤
    let admissible (p : Polynomial ℝ) : Prop :=
      let f := p.map Complex.ofRealHom
      p ≠ 0 ∧ f.IsRealRooted ∧
        ∃ r : List ℝ, (r : Multiset ℝ) = f.roots.map Complex.re ∧
          r.Pairwise (· ≤ ·) ∧ 1 ≤ mesh r
    {D : Operator → Prop // ∀ T : Operator, D T ↔
      ∀ p : Polynomial ℝ, admissible p → T.val p = 0 ∨ admissible (T.val p)}

end WantedExt.Algebra.DiscreteHyperbolicityPreserverWanted
