/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.LasserreHierarchy
public import Mathlib.Data.Fintype.EquivFin
public import MathlibExt.Combinatorics.SimpleGraph.PlantedClique

public section

namespace WantedExt.Logic.SosCliqueRelaxationWanted

open MvPolynomial Cslib.Logic.LasserreHierarchy
open scoped BigOperators

open scoped Classical in
/-- **The degree-$d$ SoS clique relaxation.** Let $G$ be a simple graph on $[n]$. For an
admissible total degree $d$, the relaxation value is the real maximum
$$
\mathrm{SoS}_d(G) =
  \max_{\tilde{\mathbb E}}\tilde{\mathbb E}\!\left[\sum_{i \in [n]} x_i\right]
$$
over degree-$d$ pseudo-expectations on $\{0,1\}^n$ satisfying the non-edge equations.
Each unordered non-edge contributes one equation $x_i x_j = 0$, indexed by $i < j$:
it requires $\tilde{\mathbb E}[(x_i x_j)r] = 0$ for every real polynomial $r$ with
$2 + \deg r \le d$. The objective and the constraint polynomials are multilinear of total
degree at most one and two, respectively, so admissibility here means $d \ge 2$.

The maximum is an attained objective value equal, in the extended reals, to the supremum
of the feasible objective values. The clique-number bound and the planted-clique detection
criterion are applications, not defining conditions.

Sources: R. Meka, A. Potechin and A. Wigderson, “Sum-of-squares lower bounds for planted
clique,” STOC (2015); B. Barak, S. B. Hopkins, J. Kelner, P. K. Kothari, A. Moitra and
A. Potechin, “A nearly tight sum-of-squares lower bound for the planted clique problem,”
FOCS (2016), SIAM Journal on Computing 48 (2019). -/
def_wanted sosCliqueRelaxation {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    let p : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, X i
    let N := {e : Fin n × Fin n // e.1 < e.2 ∧ ¬ G.Adj e.1 e.2}
    let q : Fin (Fintype.card N) → MvPolynomial (Fin n) ℝ := fun j =>
      let e := ((Fintype.equivFin N).symm j).1
      X e.1 * X e.2
    (hd : Admissible p q d) →
      {v : ℝ // (v : EReal) = sosValue p q d hd ∧
        ∃ E : PseudoExpectation (fun j => multilinearize (q j)) d,
          E.toLinearMap ⟨multilinearize p, hd.multilinearize_mem_restrictTotalDegree⟩ = v}

end WantedExt.Logic.SosCliqueRelaxationWanted
