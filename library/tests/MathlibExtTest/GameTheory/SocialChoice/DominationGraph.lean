/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DominationGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype

/-!
# Tests for the domination graph of a candidate

The election of Figure 1 of Gkatzelis, Halpern and Shah: four voters $0, 1, 2, 3$ rank three
candidates $a = 0$, $b = 1$ and $c = 2$ as $a \succ b \succ c$, $c \succ a \succ b$,
$a \succ c \succ b$ and $b \succ a \succ c$.

* The top choices are $a$, $c$, $a$ and $b$.
* In the domination graph of $a$, voter $1$ on the left is not joined to voter $1$ on the right,
  since $c \succ_1 a$, while voter $1$ is joined to voter $2$, whose top choice is $a$.
* The bijection $0 \mapsto 1$, $1 \mapsto 3$, $2 \mapsto 2$, $3 \mapsto 0$ satisfies
  $a \succeq_v \mathrm{top}(\pi(v))$ for every voter $v$, so the domination graph of $a$ has a
  perfect matching.
* Conversely, every perfect matching of the domination graph of $a$ matches the voters by a
  bijection $\pi$, which sends voter $1$ to a voter other than $1$.
* So under every pseudometric consistent with the profile, the social cost of $a$ is at most three
  times that of every candidate.
-/

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortion

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile StrictTotalOrder)

-- The strict total order of three candidates ranked by an injective rank, lower ranks first.
private def byRank (r : Fin 3 → ℕ) (hr : Function.Injective r) : StrictTotalOrder (Fin 3) :=
  StrictTotalOrder.mk (fun x y => r x < r y) (fun x => lt_irrefl (r x))
    (fun h1 h2 => lt_trans h1 h2) (fun h => lt_or_gt_of_ne (hr.ne h))

-- The ranks of the candidates `a = 0`, `b = 1` and `c = 2` for each voter.
private def ranks : Fin 4 → Fin 3 → ℕ := ![![0, 1, 2], ![1, 2, 0], ![0, 2, 1], ![1, 0, 2]]

private theorem ranks_injective (v : Fin 4) : Function.Injective (ranks v) := by
  fin_cases v <;> decide

-- The profile of Figure 1.
private def figure : Profile (Fin 3) (Fin 4) := fun v => byRank (ranks v) (ranks_injective v)

private theorem lt_figure {v : Fin 4} {x y : Fin 3} :
    (figure v).lt x y ↔ ranks v x < ranks v y := Iff.rfl

-- The top choices of the four voters.
private theorem topChoice_figure : ∀ v, topChoice figure v = ![0, 2, 0, 1] v := by
  intro v
  refine (eq_topChoice_of_forall_ne_lt figure fun b hb => ?_).symm
  rw [lt_figure]
  fin_cases v <;> fin_cases b <;> simp_all [ranks]

/-- The top choices are $a$, $c$, $a$ and $b$. -/
example : topChoice figure 1 = 2 ∧ topChoice figure 3 = 1 :=
  ⟨topChoice_figure 1, topChoice_figure 3⟩

/-- Voter $1$ on the left is not joined to voter $1$ on the right, since $c \succ_1 a$. -/
example : ¬ (dominationGraph figure 0).Adj (.inl 1) (.inr 1) := by
  rw [dominationGraph_adj_inl_inr, topChoice_figure, lt_figure]
  decide

/-- Voter $1$ on the left is joined to voter $2$ on the right, whose top choice is $a$. -/
example : (dominationGraph figure 0).Adj (.inl 1) (.inr 2) := by
  rw [dominationGraph_adj_inl_inr, topChoice_figure]
  exact Or.inl rfl

-- The bijection `0 ↦ 1`, `1 ↦ 3`, `2 ↦ 2`, `3 ↦ 0`.
private noncomputable def π : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![1, 3, 2, 0] (by decide)

/-- The domination graph of $a$ has a perfect matching, given by the bijection $\pi$. -/
private theorem exists_isPerfectMatching_figure :
    ∃ M : (dominationGraph figure 0).Subgraph, M.IsPerfectMatching := by
  obtain ⟨M, hM, -⟩ :=
    (exists_equiv_of_isPerfectMatching_and_exists_isPerfectMatching figure 0).2 π fun v => by
      rw [topChoice_figure, lt_figure]
      fin_cases v <;> simp [π, ranks]
  exact ⟨M, hM⟩

/-- Every perfect matching of the domination graph of $a$ matches the voters by a bijection
$\pi$, which sends voter $1$ to a voter other than $1$. -/
example (M : (dominationGraph figure 0).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ π : Fin 4 ≃ Fin 4, π 1 ≠ 1 ∧ M.Adj (.inl 1) (.inr (π 1)) := by
  obtain ⟨π, hπ, hadj⟩ :=
    (exists_equiv_of_isPerfectMatching_and_exists_isPerfectMatching figure 0).1 M hM
  refine ⟨π, fun h => ?_, (hadj 1 (π 1)).2 rfl⟩
  have h1 := hπ 1
  rw [h, topChoice_figure, lt_figure] at h1
  exact absurd h1 (by decide)

/-- Under every pseudometric consistent with the profile, the social cost of $a$ is at most three
times that of every candidate. -/
example (d : PseudoMetric (Fin 4 ⊕ Fin 3) ℝ) (hd : IsConsistent figure d) (b : Fin 3) :
    socialCost d 0 ≤ 3 * socialCost d b := by
  obtain ⟨M, hM⟩ := exists_isPerfectMatching_figure
  exact socialCost_le_three_mul_of_isPerfectMatching hM hd b

end MathlibExt.GameTheory.SocialChoice.MetricDistortion
