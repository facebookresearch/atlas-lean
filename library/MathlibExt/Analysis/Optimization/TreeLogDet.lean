/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TreeDirichletAverage
public import MathlibExt.Probability.Statistics.GraphicalLasso
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-!
# A log-determinant objective on a finite tree

At a leaf with matrix `A`, the reward is `(n / 2) (log det A - tr (S A))` minus `ρ` times
its off-diagonal entrywise ℓ¹ sum. A symmetric off-diagonal entry occurs twice. The other
term is minus a positive constant times the sum of squared Frobenius distances over **unordered**
edges. In a rooted tree these edges are indexed by the nonroot children, not by all vertices.

The feasible set is the product of `LeafField` and `InteriorField`: the datum `S` may be singular,
but each leaf variable is strictly positive definite. On the PSD cone this is precisely the
finite log-determinant domain: a singular determinant gives a logarithmic boundary value of
minus infinity for positive `n`, not the value of Lean's totalized `Real.log 0`. An interior
matrix need only be symmetric. Even with positive penalties, there need not be a joint maximizer:
a scalar singleton with zero covariance has unbounded logarithmic reward.

The edge formula works on any finite simple graph. On a tree with a nonempty boundary, the
fixed-boundary maximizers are exactly the Dirichlet minimizers. For the other block, each leaf
with a unique interior neighbor contributes only its own matrix and that neighbor's fixed value.
This applies to the childless vertices of a nontrivial rooted tree, not to the two endpoints
both treated as leaves of an unrooted two-vertex tree. A singleton has no edges. These are
identities of constrained objectives, not a convergence theorem.

The leaf and edge terms are the matrix criterion of Pierson et al. (2015), Materials and Methods,
“Optimization of Networks Given Hierarchy”, <https://doi.org/10.1371/journal.pcbi.1004220>.
-/

@[expose] public section

namespace MathlibExt.Analysis.Optimization.TreeLogDet

open Finset Matrix SimpleGraph
open MathlibExt.Probability.Statistics.GaussianGraphicalModel (gaussLogLik)
open MathlibExt.Probability.Statistics.GraphicalLasso (IsGraphicalLassoEstimate)

noncomputable section

variable {V ι : Type*}

/-- Fixed coefficients at one leaf: a PSD matrix, positive multiplicity and positive penalty. -/
structure LeafData (ι : Type*) where
  covariance : Matrix ι ι ℝ
  covariance_psd : covariance.PosSemidef
  multiplicity : ℕ
  multiplicity_pos : 0 < multiplicity
  penalty : ℝ
  penalty_pos : 0 < penalty

/-- An assignment of a real positive definite matrix to each vertex of `L`: the feasible boundary
variables. -/
abbrev LeafField (L : Finset V) (ι : Type*) := L → {M : Matrix ι ι ℝ // M.PosDef}

/-- An assignment of a real symmetric matrix to each vertex outside `L`: the feasible interior
variables. No definiteness condition is imposed. -/
abbrev InteriorField (L : Finset V) (ι : Type*) :=
  {u : V // u ∉ L} → {M : Matrix ι ι ℝ // M.IsSymm}

/-- The sum of `|M i j|` over the ordered pairs `(i, j)` with `i ≠ j`: each symmetric pair is
counted twice, with no diagonal contribution and no factor of one half. -/
def offDiagL1 [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else |M i j|

/-- For a positive definite matrix `A` at a leaf with datum `S`, multiplicity `n` and penalty `ρ`,
the reward `(n / 2) * (log det A - tr (S * A)) - ρ * ∑_{i ≠ j} |A i j|`. -/
def LeafData.score [Fintype ι] [DecidableEq ι] (D : LeafData ι)
    (A : {M : Matrix ι ι ℝ // M.PosDef}) : ℝ :=
  (D.multiplicity : ℝ) / 2 * gaussLogLik D.covariance A.val - D.penalty * offDiagL1 A.val

/-- At multiplicity two, maximizing one uncoupled leaf reward is precisely the graphical lasso
with zero diagonal weights and the leaf's penalty on every off-diagonal entry. -/
theorem LeafData.max_score_iff [Fintype ι] [DecidableEq ι] (D : LeafData ι)
    (hn : D.multiplicity = 2) (A : {M : Matrix ι ι ℝ // M.PosDef}) :
    (∀ B, D.score B ≤ D.score A) ↔
      IsGraphicalLassoEstimate (of fun i j => if i = j then 0 else D.penalty)
        D.covariance A.val := by
  have hp (M : Matrix ι ι ℝ) : (∑ i, ∑ j, (if i = j then 0 else D.penalty) * |M i j|) =
      D.penalty * offDiagL1 M := by
    simp only [offDiagL1, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [h]
  simp only [IsGraphicalLassoEstimate, of_apply, hp]
  constructor
  · intro h
    refine ⟨A.property, fun M hM => ?_⟩
    simpa [LeafData.score, hn] using h ⟨M, hM⟩
  · rintro ⟨_, h⟩ B
    simpa [LeafData.score, hn] using h B.val B.property

/-- Squared Frobenius distance, summing the squares of all entry differences. -/
def sqDist [Fintype ι] (M N : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, (M i j - N i j) ^ 2

/-- Squared matrix distance between the endpoints of an unordered pair. Swapping the
endpoints does not change the cost. -/
def edgeCost [Fintype ι] (F : V → Matrix ι ι ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => sqDist (F a) (F b), fun a b => by
    unfold sqDist
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring⟩

/-- The matrix Dirichlet energy: the sum, over the edges `{a, b}` of `G`, each counted once, of
the squared Frobenius distance between `F a` and `F b`. -/
def edgeEnergy [Fintype V] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → Matrix ι ι ℝ) : ℝ := ∑ e ∈ G.edgeFinset, edgeCost F e

/-- On a graph with just the edge `{a,b}`, the energy is one squared distance, not twice it. -/
theorem edgeEnergy_single_edge [Fintype V] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (he : G.edgeFinset = {s(a, b)}) (F : V → Matrix ι ι ℝ) :
    edgeEnergy G F = sqDist (F a) (F b) := by
  calc
    edgeEnergy G F = edgeCost F s(a, b) := by rw [edgeEnergy, he, sum_singleton]
    _ = sqDist (F a) (F b) := rfl

/-- Assemble boundary and interior values on their disjoint index sets. -/
def assemble [DecidableEq V] (L : Finset V) (A : L → Matrix ι ι ℝ)
    (X : {u // u ∉ L} → Matrix ι ι ℝ) (v : V) : Matrix ι ι ℝ :=
  if h : v ∈ L then A ⟨v, h⟩ else X ⟨v, h⟩

variable [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph V) [DecidableRel G.Adj] {L : Finset V}

/-- The leaf rewards less the positive coupling times the unordered-edge Dirichlet energy,
restricted to positive definite leaves and symmetric interior matrices. -/
def objective (D : L → LeafData ι) (κ : {r : ℝ // 0 < r}) (A : LeafField L ι)
    (X : InteriorField L ι) : ℝ :=
  (∑ l, (D l).score (A l)) - κ.val * edgeEnergy G (assemble L (fun l => (A l).val)
    (fun u => (X u).val))

/-- On a tree with a nonempty fixed boundary, maximizing the objective over symmetric interiors
is equivalent to minimizing the Dirichlet energy even among *all* real interior matrices. -/
theorem fixedLeaves_iff_minimizes (hG : G.IsTree) (hL : L.Nonempty) (D : L → LeafData ι)
    (κ : {r : ℝ // 0 < r}) (A : LeafField L ι) (X : InteriorField L ι) :
    (∀ Y, objective G D κ A Y ≤ objective G D κ A X) ↔
      ∀ Z : {u // u ∉ L} → Matrix ι ι ℝ,
        edgeEnergy G (assemble L (fun l => (A l).val) (fun u => (X u).val)) ≤
          edgeEnergy G (assemble L (fun l => (A l).val) Z) := by
  let E (Z : {u // u ∉ L} → Matrix ι ι ℝ) := edgeEnergy G (assemble L (fun l => (A l).val) Z)
  have cmp (Y : InteriorField L ι) : objective G D κ A Y ≤ objective G D κ A X ↔
      E (fun u => (X u).val) ≤ E (fun u => (Y u).val) := by
    unfold objective E
    rw [sub_le_sub_iff_left, mul_le_mul_iff_right₀ κ.property]
  have dir := hG.existsUnique_minimizer_eq_neighbor_average hL (fun l => (A l).val)
    (fun l => (A l).property.isHermitian.isSymm)
  constructor
  · intro h Z
    obtain ⟨M, hM, _⟩ := dir.1
    let Y : InteriorField L ι := fun u => ⟨M u, dir.2.2.1 M hM u⟩
    have hXM : E (fun u => (X u).val) ≤ E M := (cmp Y).1 (h Y)
    have hMZ : E M ≤ E Z := by
      simpa only [E, edgeEnergy, edgeCost, sqDist, assemble] using hM Z
    exact hXM.trans hMZ
  · exact fun h Y => (cmp Y).2 (h fun u => (Y u).val)

/-- With the interior `X` fixed, the value is a constant plus separate functions of the leaves.
The explicit incidence hypothesis says each leaf's only neighbor is its designated *interior*
parent. -/
theorem fixedInterior_eq_sum (D : L → LeafData ι) (κ : {r : ℝ // 0 < r}) (X : InteriorField L ι)
    (p : L → {u // u ∉ L}) (hp : ∀ (l : L) (v : V), G.Adj l v ↔ v = (p l).val) :
    ∃ c : ℝ, ∀ A : LeafField L ι, objective G D κ A X = c +
      ∑ l, ((D l).score (A l) - κ.val * sqDist (A l).val (X (p l)).val) := by
  classical
  let parentEdge (l : L) : Sym2 V := s(l.val, (p l).val)
  let P := univ.image parentEdge
  have hinj : Function.Injective parentEdge := by
    intro l k h
    rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · exact Subtype.ext h₁
    · exact ((p k).property (h₁ ▸ l.property)).elim
  have hsub : P ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨l, _, rfl⟩ := mem_image.mp he
    exact mem_edgeFinset.mpr ((mem_edgeSet (G := G)).mpr ((hp l _).2 rfl))
  have incident (a b : V) (ha : a ∈ L) (hab : G.Adj a b) : s(a, b) ∈ P := by
    let l : L := ⟨a, ha⟩
    exact mem_image.mpr ⟨l, mem_univ _, by
      change s(a, (p l).val) = s(a, b)
      rw [(hp l b).1 hab]⟩
  let Z := assemble L (fun _ => (0 : Matrix ι ι ℝ)) (fun u => (X u).val)
  refine ⟨-(κ.val * ∑ e ∈ G.edgeFinset \ P, edgeCost Z e), fun A => ?_⟩
  let F := assemble L (fun l => (A l).val) (fun u => (X u).val)
  have hrest : ∀ e ∈ G.edgeFinset \ P, edgeCost F e = edgeCost Z e := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      obtain ⟨he, hP⟩ := mem_sdiff.mp he
      have hab : G.Adj a b := (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)
      have ha : a ∉ L := fun ha => hP (incident a b ha hab)
      have hb : b ∉ L := by
        intro hb
        apply hP
        rw [Sym2.eq_swap (a := a) (b := b)]
        exact incident b a hb hab.symm
      simp [edgeCost, F, Z, assemble, ha, hb]
  have hpend : (∑ e ∈ P, edgeCost F e) = ∑ l, sqDist (A l).val (X (p l)).val := by
    unfold P
    rw [sum_image (fun l _ k _ h => hinj h)]
    exact sum_congr rfl fun l _ => by
      simp [parentEdge, edgeCost, F, assemble, l.property, (p l).property]
  have hsplit : edgeEnergy G F = (∑ e ∈ G.edgeFinset \ P, edgeCost F e) +
      ∑ e ∈ P, edgeCost F e := by
    have hdisj : Disjoint (G.edgeFinset \ P) P := by
      apply Finset.disjoint_left.mpr
      intro e he hP
      exact (mem_sdiff.mp he).2 hP
    have hcover : (G.edgeFinset \ P) ∪ P = G.edgeFinset := sdiff_union_of_subset hsub
    calc
      edgeEnergy G F = ∑ e ∈ (G.edgeFinset \ P) ∪ P, edgeCost F e := by rw [hcover, edgeEnergy]
      _ = _ := Finset.sum_union hdisj
  have hconst : (∑ e ∈ G.edgeFinset \ P, edgeCost F e) = ∑ e ∈ G.edgeFinset \ P, edgeCost Z e :=
    sum_congr rfl hrest
  have hleaf : (∑ l, ((D l).score (A l) - κ.val * sqDist (A l).val (X (p l)).val)) =
      (∑ l, (D l).score (A l)) - κ.val * ∑ l, sqDist (A l).val (X (p l)).val := by
    simp only [sum_sub_distrib, mul_sum]
  change (∑ l, (D l).score (A l)) - κ.val * edgeEnergy G F = _
  rw [hsplit, hconst, hpend, hleaf]
  ring

end

end MathlibExt.Analysis.Optimization.TreeLogDet
