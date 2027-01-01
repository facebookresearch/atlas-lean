/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.ConfigurationSpace
public import CSLibExt.Planning.MotionPlanning.RationalPolynomialPredicate
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import MathlibExt.AlgebraicGeometry.SemialgebraicSets

/-!
# Semi-algebraic motion planning queries

In the plane or in space, obstacles and finitely many rigid parts are finite unions of
intersections of finitely many polynomial sublevel sets. A rational polynomial predicate
specifies admissible configurations. On those configurations a second predicate detects
exactly obstacle contacts and contacts between forbidden pairs of parts. A query asks
whether a continuous path between two free configurations can stay free throughout.
-/

@[expose] public section

namespace Cslib.Planning.MotionPlanning

open scoped Matrix

/-- For a finite family $S$ of finite sets of real polynomials in $d$ variables, take the
union over $F \in S$ of the regions in $\mathbb R^d$ where every $f \in F$ satisfies
$f(x) \le 0$. An empty family gives the empty region; an empty piece imposes no constraints.

Source: [S. M. LaValle, *Planning Algorithms* (§3.1.2, (3.10) and (3.13))][lavalle2006planning]
(not read; unverified). -/
def solidRegion {d : ℕ} (S : Finset (Finset (MvPolynomial (Fin d) ℝ))) : Set (Fin d → ℝ) :=
  ⋃ F ∈ S, ⋂ f ∈ F, {x | MvPolynomial.eval x f ≤ 0}

/-- For a finite family $S$ of finite sets of real polynomials in $d$ variables, the union
of the intersections of their nonpositive regions is semialgebraic. -/
theorem isSemialgebraic_solidRegion {d : ℕ} (S : Finset (Finset (MvPolynomial (Fin d) ℝ))) :
    TauCeti.IsSemialgebraic (solidRegion S) :=
  .biUnion S.finite_toSet fun F _ =>
    .biInter F.finite_toSet fun f _ => TauCeti.isSemialgebraic_eval_nonpos f

/-- For placements $A_i(q)$ of parts indexed by $i$ in a workspace $W$, obstacles
$O \subseteq W$ and a simple graph $G$ of forbidden pairs, a configuration $q$ is blocked
if some part meets $O$ or if the parts at the ends of some edge of $G$ meet. Contact counts.

Source: [S. M. LaValle, *Planning Algorithms* (§4.3.1, (4.34)–(4.36))][lavalle2006planning]
(not read; unverified). -/
def linkObstacles {ι C W : Type*} (A : ι → C → Set W) (O : Set W) (G : SimpleGraph ι) : Set C :=
  {q | (∃ i, q ∈ cObs C W (A i) O) ∨ ∃ i j, G.Adj i j ∧ (A i q ∩ A j q).Nonempty}

/-- Given placements $A_i(q)$, obstacles $O$ and a simple graph $G$ of forbidden pairs,
$q$ is unblocked exactly when it is free for each part against $O$ and the two placed
parts on every edge of $G$ are disjoint. -/
theorem not_mem_linkObstacles_iff {ι C W : Type*} (A : ι → C → Set W) (O : Set W)
    (G : SimpleGraph ι) (q : C) :
    q ∉ linkObstacles A O G ↔
      (∀ i, q ∈ cFree C W (A i) O) ∧ ∀ i j, G.Adj i j → A i q ∩ A j q = ∅ := by
  simp only [linkObstacles, Set.mem_ofPred_eq, not_or, not_exists, not_and, cFree,
    Set.mem_compl_iff, Set.not_nonempty_iff_eq_empty]

/-- A semi-algebraic motion planning query in $\mathbb R^d$, $d=2$ or $3$, specifies
obstacles and $m$ parts by finite unions of finite intersections of real polynomial
sublevel sets $f \le 0$. A single rigid robot has $m=1$. A quantifier-free rational
polynomial predicate selects the admissible configurations $C \subseteq \mathbb R^n$.
Each $q \in C$ places each part by a rotation and translation. Another such predicate
$\varphi$ holds on $C$ exactly at contacts with obstacles or between parts in a specified
unordered pair of distinct links. The two endpoints $q_I,q_G \in C$ both falsify $\varphi$.

Source: [S. M. LaValle, *Planning Algorithms* (§§3.1.2, 4.3.1, 6.4.1 and 6.5.1,
Formulation 4.1)][lavalle2006planning] (not read; unverified). -/
structure SemialgebraicQuery where
  d : ℕ
  dimension : d = 2 ∨ d = 3
  obstacles : Finset (Finset (MvPolynomial (Fin d) ℝ))
  m : ℕ
  part : Fin m → Finset (Finset (MvPolynomial (Fin d) ℝ))
  forbidden : SimpleGraph (Fin m)
  n : ℕ
  admissible : RationalPolynomialPredicate n
  rotation : Fin m → {q // admissible.eval q} → Matrix.specialOrthogonalGroup (Fin d) ℝ
  translation : Fin m → {q // admissible.eval q} → Fin d → ℝ
  collision : RationalPolynomialPredicate n
  describes : ∀ q : {q // admissible.eval q},
    q ∈ linkObstacles
      (fun i r => (fun x => (rotation i r).val *ᵥ x + translation i r) '' solidRegion (part i))
      (solidRegion obstacles) forbidden ↔ collision.eval q.val
  qI : {q // admissible.eval q}
  qG : {q // admissible.eval q}
  qI_free : ¬ collision.eval qI.val
  qG_free : ¬ collision.eval qG.val

/-- The decision question for a semi-algebraic motion planning query with admissible
configurations $C \subseteq \mathbb R^n$, exact collision predicate $\varphi$ on $C$ and
free endpoints $q_I,q_G$ asks whether a continuous path $[0,1] \to C$ from $q_I$ to $q_G$
stays in $\{q \in C : \neg\varphi(q)\}$. The endpoints need not be distinct.

Source: [S. M. LaValle, *Planning Algorithms* (Formulation 4.1 and §6.5.1, pp. 299–300,
302)][lavalle2006planning] (not read; unverified). -/
def SemialgebraicQuery.Solvable (Q : SemialgebraicQuery) : Prop :=
  PathProblem.Solvable {q // Q.admissible.eval q}
    ⟨{q | ¬ Q.collision.eval q.val}, Q.qI, Q.qG, Q.qI_free, Q.qG_free⟩

end Cslib.Planning.MotionPlanning
