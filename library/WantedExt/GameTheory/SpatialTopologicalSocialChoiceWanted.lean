/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card

/-!
# Spatial and topological social choice

Statements of McKelvey's chaos theorem, Plott's symmetry condition for the majority core and
Chichilnisky's topological impossibility theorem. In the spatial results the policy space is
$\mathbb{R}^m$ with the Euclidean norm, and voters $1,\dots,n$ have Euclidean preferences with
ideal points $x_1,\dots,x_n\in\mathbb{R}^m$. In the topological result linear preferences on
$\mathbb{R}^m$ are identified with points of the unit sphere $S^{m-1}$.
-/

set_option autoImplicit false

namespace WantedExt.GameTheory.SpatialTopologicalSocialChoiceWanted

-- Strict majority relation of the Euclidean model with ideal points x: y beats z when more than
-- half of the voters are strictly closer to y than to z.
private def MajorityPrefers {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (y z : EuclideanSpace ℝ (Fin m)) : Prop :=
  n < 2 * (Finset.univ.filter (fun i => dist y (x i) < dist z (x i))).card

-- Majority core point: no point beats p by strict majority.
private def IsMajorityCorePoint {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ y, ¬ MajorityPrefers x y p

-- Majority agenda path: b is reached from a by finitely many strict-majority steps.
private def IsReachableByMajorityAgenda {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (a b : EuclideanSpace ℝ (Fin m)) : Prop :=
  Relation.ReflTransGen (fun z z' => MajorityPrefers x z' z) a b

/-- **McKelvey's multidimensional chaos theorem.** Let $m$ and $n$ be natural numbers, and let
voters $1,\dots,n$ have Euclidean preferences on $\mathbb{R}^m$ with ideal points
$x_1,\dots,x_n\in\mathbb{R}^m$. For $y,z\in\mathbb{R}^m$ write $y\,P\,z$ (strict majority) when more
than $n/2$ voters $i$ satisfy $\lVert y-x_i\rVert<\lVert z-x_i\rVert$, and call $p\in\mathbb{R}^m$ a
majority core point when no $y\in\mathbb{R}^m$ satisfies $y\,P\,p$.

McKelvey (1976; not read; unverified) states that, for majority rule with Euclidean preferences,
when there is no majority core point any point can be reached from any other by a finite sequence of
majority steps. The statement to prove here: assume that $n$ is odd and that no point of
$\mathbb{R}^m$ is a majority core point. Then for all $a,b\in\mathbb{R}^m$ there are an integer
$k\ge 0$ and points $a=z_0,z_1,\dots,z_k=b$ of $\mathbb{R}^m$ with $z_j\,P\,z_{j-1}$ for every
$j\in\{1,\dots,k\}$.

Source: Richard D. McKelvey, *Intransitivities in multidimensional voting models and some
implications for agenda control*, Journal of Economic Theory 12(3):472–482, 1976,
https://doi.org/10.1016/0022-0531(76)90040-5, main result on majority paths between any two
points when the majority core is empty (not read; unverified) -/
public theorem_wanted mckelvey_multidimensional_chaos {m n : ℕ} (hodd : Odd n)
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (hcore : ∀ p, ¬ IsMajorityCorePoint x p) (a b : EuclideanSpace ℝ (Fin m)) :
    IsReachableByMajorityAgenda x a b

-- Number of voters i other than i₀ whose ideal point satisfies x i - p = t • u for some t > 0.
open scoped Classical in
private noncomputable def rayCount {m n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (p u : EuclideanSpace ℝ (Fin m)) (i₀ : Fin n) : ℕ :=
  (Finset.univ.filter (fun i => i ≠ i₀ ∧ ∃ t : ℝ, 0 < t ∧ x i - p = t • u)).card

/-- **Plott's symmetry condition for the majority core.** Let $m$ and $n$ be natural numbers, and
let voters $1,\dots,n$ have Euclidean preferences on $\mathbb{R}^m$ with ideal points
$x_1,\dots,x_n\in\mathbb{R}^m$. For $y,z\in\mathbb{R}^m$ write $y\,P\,z$ when more than $n/2$ voters
$i$ satisfy $\lVert y-x_i\rVert<\lVert z-x_i\rVert$, and call $p\in\mathbb{R}^m$ a majority core
point when no $y\in\mathbb{R}^m$ satisfies $y\,P\,p$.

Plott (1967, p. 790 and Theorems 1 and 2, pp. 797–799; not read; unverified) states a symmetry
condition for a point to be a majority equilibrium with Euclidean preferences: the point is a
voter's ideal point, and the other voters' ideal points are paired in opposite directions about it.
The statement to prove here: assume that $n$ is odd and that the ideal points $x_1,\dots,x_n$ are
pairwise distinct. Then a point $p\in\mathbb{R}^m$ is a majority core point if and only if there is
a voter $i_0$ with $x_{i_0}=p$ such that, for every $u\in\mathbb{R}^m$ with $\lVert u\rVert=1$, the
number of voters $i\ne i_0$ with $x_i-p=t\,u$ for some real $t>0$ equals the number of voters
$i\ne i_0$ with $x_i-p=-t\,u$ for some real $t>0$.

Source: Charles R. Plott, *A Notion of Equilibrium and Its Possibility Under Majority Rule*,
The American Economic Review 57(4):787–806, 1967, p. 790 and Theorems 1 and 2 (pp. 797–799)
(not read; unverified) -/
public theorem_wanted plott_symmetry_majority_core {m n : ℕ} (hodd : Odd n)
    (x : Fin n → EuclideanSpace ℝ (Fin m)) (hx : Function.Injective x)
    (p : EuclideanSpace ℝ (Fin m)) :
    IsMajorityCorePoint x p ↔ ∃ i₀, x i₀ = p ∧ ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 →
      rayCount x p u i₀ = rayCount x p (-u) i₀

-- Anonymity of a rule on the unit sphere: permuting the voters does not change the outcome.
private def IsAnonymousRule {m n : ℕ}
    (F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (p : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1),
    F (fun i => p (σ i)) = F p

-- Respect of unanimity: the rule returns q when every voter reports q.
private def RespectsUnanimity {m n : ℕ}
    (F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : Prop :=
  ∀ q, F (fun _ => q) = q

/-- **Chichilnisky's topological impossibility theorem.** Let $m$ and $n$ be natural numbers, and
let $S^{m-1}=\{p\in\mathbb{R}^m:\lVert p\rVert=1\}$ be the unit sphere of $\mathbb{R}^m$ for the
Euclidean norm, whose points represent the linear preferences on $\mathbb{R}^m$.

Chichilnisky (1980; not read; unverified) states that no continuous rule aggregating such
preferences is anonymous and respects unanimity; Lauwers (2000, Sections 1 and 4; not read;
unverified) also states this result. The statement to prove here: assume that $m\ge 2$ and $n\ge 2$.
Then there is no map $F\colon(S^{m-1})^n\to S^{m-1}$ that is continuous for the product topology,
anonymous ($F(p_{\sigma(1)},\dots,p_{\sigma(n)})=F(p_1,\dots,p_n)$ for every permutation $\sigma$ of
$\{1,\dots,n\}$ and all $p_1,\dots,p_n\in S^{m-1}$) and respectful of unanimity ($F(q,\dots,q)=q$
for every $q\in S^{m-1}$).

Sources: Graciela Chichilnisky, *Social choice and the topology of spaces of preferences*,
Advances in Mathematics 37(2):165–176, 1980, https://doi.org/10.1016/0001-8708(80)90032-8,
impossibility result for continuous, anonymous and unanimous aggregation of preferences
(not read; unverified); Luc Lauwers, *Topological social choice*, Mathematical Social Sciences
40(1):1–39, 2000, https://doi.org/10.1016/s0165-4896(99)00036-0, Sections 1 and 4
(not read; unverified) -/
public theorem_wanted chichilnisky_topological_impossibility {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) :
    ¬ ∃ F : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      Continuous F ∧ IsAnonymousRule F ∧ RespectsUnanimity F

end WantedExt.GameTheory.SpatialTopologicalSocialChoiceWanted
