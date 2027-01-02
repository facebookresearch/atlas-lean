/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.TwoTriples
import MathlibExt.Combinatorics.BoundedVCErdosHajnal.BoundedVC

/-!
# Erdős–Hajnal for the six-vertex tournament $T^*$

The backedge graph of a tournament avoiding $T^*$ has neighborhood VC-dimension at most 199.
A polynomial homogeneous set in that graph induces a transitive subtournament. The polynomial
bound for graphs is [T. Nguyen, A. Scott and P. Seymour,
*Induced subgraph density. VI. Bounded VC-dimension*
(Theorem 1.2)][nguyenScottSeymour2025boundedVC].
-/

@[expose] public section

namespace MathlibExt.Combinatorics.TournamentErdosHajnalSixVertexAIMCombinatoricsProblem55Wanted

open MathlibExt.Combinatorics.TournamentBackedge
open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
  (IsTournament IsTransitiveOn)

/-!
Source: AimPL: Graph Ramsey Theory, Problem 1.12 [Maria Chudnovsky], http://aimpl.org/graphramsey/1/
(the UnsolvedMath extraction of the workshop's Overleaf list,
https://www.overleaf.com/read/mnvcscjjysvg, has the same question and the remark that, by
Berger–Choromanski–Chudnovsky, `T*` is the smallest tournament for which the conclusion is not
known). UnsolvedMath record UM-20000930 (`AIM-COMBINATORICS-0055`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

Vertices `1, …, 6` of `T*` are relabelled `0, …, 5`. Tournaments on `Fin n` and transitive vertex
sets are `IsTournament` and `IsTransitiveOn` of the Erdős Problem 1216 module. "Containing `T*` as a
subtournament" is an injective map `Fin 6 → Fin n` preserving and reflecting arcs. The size bound
`n^ε` is the real power, so `n = 0` asks for nothing.
-/

/-- **The backward arcs of $T^*$.** The list of ordered pairs $(5, 0)$, $(5, 2)$, $(4, 1)$,
$(3, 0)$ of vertices in $\{0, \dots, 5\}$. These are the arcs of the six-vertex tournament $T^*$
that go from a larger to a smaller vertex: $6 \to 1$, $6 \to 3$, $5 \to 2$ and $4 \to 1$ in the
source's labelling $1, \dots, 6$, with every vertex lowered by one. -/
def tStarBackArcs : List (Fin 6 × Fin 6) :=
  [(5, 0), (5, 2), (4, 1), (3, 0)]

/-- **The six-vertex tournament $T^*$.** The tournament $T^*$ is the relation on the vertex set
$\{0, \dots, 5\}$ with an arc $i \to j$ if and only if either $(i, j)$ is one of the backward
arcs $(5, 0)$, $(5, 2)$, $(4, 1)$, $(3, 0)$, or $i < j$ and $(j, i)$ is not a backward arc. -/
def tStar (i j : Fin 6) : Prop :=
  (i, j) ∈ tStarBackArcs ∨ (i < j ∧ (j, i) ∉ tStarBackArcs)

/-- **Containing $T^*$ as a subtournament.** A relation $T$ on the vertex set
$\{0, \dots, n-1\}$ contains $T^*$ when there is an injective map $f$ from the vertex set
$\{0, \dots, 5\}$ of $T^*$ to $\{0, \dots, n-1\}$ such that for all vertices $i, j$ of $T^*$,
$i \to j$ in $T^*$ if and only if $T(f(i), f(j))$ holds. -/
def ContainsTStar {n : ℕ} (T : Fin n → Fin n → Prop) : Prop :=
  ∃ f : Fin 6 → Fin n, Function.Injective f ∧ ∀ i j, tStar i j ↔ T (f i) (f j)

/-- **The Erdős–Hajnal problem for the tournament $T^*$.** There is a real number
$\varepsilon > 0$ such that for every natural number $n$ and every tournament $T$ on the vertex
set $\{0, \dots, n-1\}$ that does not contain $T^*$ as a subtournament, there is a set $S$ of
vertices on which $T$ is transitive with $|S| \ge n^{\varepsilon}$.

This is Problem 1.12 of the AimPL problem list on graph Ramsey theory. -/
def tStarErdosHajnal : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (T : Fin n → Fin n → Prop), IsTournament T → ¬ ContainsTStar T →
    ∃ S : Finset (Fin n), IsTransitiveOn T S ∧ (n : ℝ) ^ ε ≤ S.card

private theorem star_left : ∀ {i j : Fin 3}, tStar (Fin.castAdd 3 i) (Fin.castAdd 3 j) ↔ i < j := by
  unfold tStar tStarBackArcs
  decide

private theorem star_right : ∀ {i j : Fin 3}, tStar (Fin.natAdd 3 i) (Fin.natAdd 3 j) ↔ i < j := by
  unfold tStar tStarBackArcs
  decide

private theorem star_cross : ∀ {i j : Fin 3},
    tStar (Fin.castAdd 3 i) (Fin.natAdd 3 j) ↔ ¬ tStar (Fin.natAdd 3 j) (Fin.castAdd 3 i) := by
  unfold tStar tStarBackArcs
  decide

/-- In a tournament containing no induced copy of $T^*$, the family of open neighborhoods of
its backedge graph has VC-dimension at most 199. -/
theorem backedge_vcDim_le_of_not_containsTStar {n : ℕ} {T : Fin n → Fin n → Prop}
    (ht : IsTournament T) (hfree : ¬ ContainsTStar T) : (neighborhoods (graph T)).vcDim ≤ 199 := by
  apply Finset.sup_le
  intro s hs
  by_contra! hc
  apply hfree
  obtain ⟨z, y, hz, hy, hdis, hcross⟩ := twoTriples_of_shatters ht (Finset.mem_shatterer.mp hs) hc
    (fun i j => tStar (Fin.natAdd 3 i) (Fin.castAdd 3 j))
  let f : Fin 6 → Fin n := Fin.addCases (m := 3) (n := 3) (⇑z) (⇑y)
  refine ⟨f, ?_, ?_⟩
  · intro a b
    induction a using Fin.addCases (m := 3) (n := 3) <;>
      induction b using Fin.addCases (m := 3) (n := 3) <;> simp only [f, Fin.addCases_left,
        Fin.addCases_right]
    · exact fun h => congrArg _ (z.injective h)
    · exact fun h => (hdis _ _ h.symm).elim
    · exact fun h => (hdis _ _ h).elim
    · exact fun h => congrArg _ (y.injective h)
  · intro a b
    induction a using Fin.addCases (m := 3) (n := 3) <;>
      induction b using Fin.addCases (m := 3) (n := 3) <;> simp only [f, Fin.addCases_left,
        Fin.addCases_right]
    · exact star_left.trans (hz _ _).symm
    · exact star_cross.trans ((not_congr (hcross _ _).symm).trans
        (ht.2 _ _ (hdis _ _).symm).symm)
    · exact (hcross _ _).symm
    · exact star_right.trans (hy _ _).symm

/-- A polynomial bound on cliques or independent sets for graphs of neighborhood VC-dimension
at most 199 implies the Erdős–Hajnal property for $T^*$. -/
theorem tStarErdosHajnal_of_vcDim_bound {ε : ℝ} (hε : 0 < ε)
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (neighborhoods G).vcDim ≤ 199 →
      ∃ s : Finset (Fin n), (G.IsClique s ∨ G.IsIndepSet s) ∧ (n : ℝ) ^ ε ≤ s.card) :
    tStarErdosHajnal := by
  refine ⟨ε, hε, fun n T ht hf => ?_⟩
  obtain ⟨s, hs, hcard⟩ := h n (graph T) (backedge_vcDim_le_of_not_containsTStar ht hf)
  exact ⟨s, transitiveOn_of_homogeneous ht hs, hcard⟩

/-- **Nguyen–Scott–Seymour: $T^*$ has the Erdős–Hajnal property.** There is a real number
$\varepsilon > 0$ such that for every natural number $n$ and every tournament $T$ on the vertex
set $\{0, \dots, n-1\}$ that does not contain $T^*$ as a subtournament, there is a set $S$ of
vertices on which $T$ is transitive with $|S| \ge n^{\varepsilon}$.

Resolved true: Nguyen, Scott and Seymour prove that every two-colourable tournament has the
Erdős–Hajnal property, "which completes the verification of the conjecture for six-vertex
tournaments"; Berger, Choromanski and Chudnovsky had proved it for every tournament on at most six
vertices except `T*` (the remark recorded with the problem), and `T*` is two-colourable (`{1, 2, 3}`
and `{4, 5, 6}` are transitive).

Source: AimPL: Graph Ramsey Theory, Problem 1.12 [Maria
Chudnovsky], http://aimpl.org/graphramsey/1/; resolution: T. Nguyen, A. Scott and P. Seymour,
Induced subgraph density. VI. Bounded VC-dimension, Adv. Math. 482 (2025), 110601, arXiv:2312.15572,
abstract and introduction, https://arxiv.org/abs/2312.15572.
-/
public theorem tStarErdosHajnal_holds : tStarErdosHajnal := by
  classical
  obtain ⟨a, ha, eh⟩ := PureBlocks.bounded_vc_erdos_hajnal 199
  have hpos : (0 : ℝ) < a := by exact_mod_cast ha
  apply tStarErdosHajnal_of_vcDim_bound (ε := (a : ℝ)⁻¹) (inv_pos.mpr hpos)
  intro n G hd
  let R (x y : Fin n) := decide (G.Adj x y)
  have sym (x y) : R x y = R y x := by simp only [R, G.adj_comm x y]
  have he : Finset.univ.image (PureBlocks.row R) = neighborhoods G := by
    apply Finset.image_congr
    intro x _
    ext y
    simp [PureBlocks.row, R]
  obtain ⟨U, c, hom, size⟩ := eh R sym (he ▸ hd)
  refine ⟨U, ?_, ?_⟩
  · cases c
    · right
      intro x hx y hy ne
      simpa [R] using hom x hx y hy ne
    · left
      intro x hx y hy ne
      simpa [R] using hom x hx y hy ne
  · rw [Fintype.card_fin] at size
    have h : (n : ℝ) ≤ (U.card : ℝ) ^ (a : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast size
    calc
      _ ≤ ((U.card : ℝ) ^ (a : ℝ)) ^ (a : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h (inv_nonneg.mpr hpos.le)
      _ = _ := by rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hpos.ne', Real.rpow_one]

end MathlibExt.Combinatorics.TournamentErdosHajnalSixVertexAIMCombinatoricsProblem55Wanted
