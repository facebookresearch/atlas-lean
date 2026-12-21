/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueFormula
public import MathlibExt.GameTheory.ShapleyValueAxioms
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-!
# The games of the coalitions meeting a set, duality and group proportionality

The dual of a cooperative game `v` on a finite set `N` of players is the game
`v*(S) = v(N) - v(N \ S)`, the worth that a coalition adds to its complement. Duality is a linear
involution of the space of games. The dual of the unanimity game of a nonempty coalition `T` is
the game `g_T` that gives worth `1` to every coalition meeting `T` and `0` to the others
(`intersectionGame`).

Shapley's formula takes the same value on a game and on its dual. So it pays `1 / |T|` to each
member of a nonempty coalition `T` in the game `g_T` and `0` to every other player, as it does in
the unanimity game of `T`; and the games `g_T` of the nonempty coalitions are linearly
independent, as the unanimity games are.

For a linear subspace `L` of games, a map `Φ : L → ℝ^N` can be additive, Pareto efficient
(`∑_i Φ(v)(i) = v(N)`) and group proportional (`Φ(a g_T)` pays `a / |T|` to each member of `T` and
`0` to every other player, whenever `a g_T ∈ L`). These are the properties of Shapley's formula
used to characterize it on subspaces of games that do not contain every game.

## Main definitions

* `dualGame`: the dual game `v*`, as a linear map.
* `intersectionGame T`: the game `g_T` of the coalitions meeting `T`.
* `IsAdditiveValue`, `IsParetoEfficient`, `IsGroupProportional`: properties of a map from a linear
  subspace of games to payoff vectors.

## Main results

* `dualGame_dualGame`: duality is an involution.
* `dualGame_unanimity`: the dual of the unanimity game of a nonempty coalition `T` is `g_T`;
  `intersectionGame_empty`: `g_∅` is the zero game.
* `shapleyFormula_dualGame`: Shapley's formula is invariant under duality.
* `shapleyFormula_intersectionGame`: Shapley's formula pays `1 / |T|` to each member of a nonempty
  coalition `T` in `g_T`, and `0` to every other player.
* `linearIndependent_intersectionGame`: the games `g_T` of the nonempty coalitions are linearly
  independent.

## References

* V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
  Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103,
  <https://doi.org/10.1007/s11538-024-01332-x>: Section 2 (additivity (A)) and Section 4 (the game
  `g_C` of Eq. (9) and the proof of Lemma 4.1, Pareto efficiency (PE), group proportionality (GP)
  and the proof of Theorem 4.3). The preprint arXiv:2403.15842v1 (2024) has the same numbering.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ShapleyValue

open Finset

variable {Player : Type*}

/-- **Dual game.** For a cooperative game $v$ on a set $N$ of players, the game $v^*$ with
$v^*(S) = v(N) - v(N \setminus S)$ for every coalition $S \subseteq N$.

Source: derived here. -/
noncomputable def dualGame : CoopGame Player →ₗ[ℝ] CoopGame Player where
  toFun v := ⟨fun S => v.charFun Set.univ - v.charFun Sᶜ, by simp⟩
  map_add' v w := by
    ext S
    change v.charFun Set.univ + w.charFun Set.univ - (v.charFun Sᶜ + w.charFun Sᶜ) =
      (v.charFun Set.univ - v.charFun Sᶜ) + (w.charFun Set.univ - w.charFun Sᶜ)
    ring
  map_smul' c v := by
    ext S
    change c * v.charFun Set.univ - c * v.charFun Sᶜ = c * (v.charFun Set.univ - v.charFun Sᶜ)
    ring

-- The worth of a coalition `S` in the dual game is `v(N) - v(N \ S)`.
theorem dualGame_charFun (v : CoopGame Player) (S : Set Player) :
    (dualGame v).charFun S = v.charFun Set.univ - v.charFun Sᶜ :=
  rfl

/-- **Duality is an involution.** For every cooperative game $v$, the dual (`dualGame`) of the
dual of $v$ is $v$.

Source: derived here. -/
theorem dualGame_dualGame (v : CoopGame Player) : dualGame (dualGame v) = v := by
  ext S
  rw [dualGame_charFun, dualGame_charFun, dualGame_charFun, Set.compl_univ, v.empty, compl_compl]
  ring

/-- **Duality is injective.** Two cooperative games with the same dual game (`dualGame`) are
equal.

Source: derived here. -/
theorem dualGame_injective : Function.Injective (dualGame (Player := Player)) :=
  Function.LeftInverse.injective dualGame_dualGame

open Classical in
/-- **Game of the coalitions meeting a set.** For a finite set $T$ of players, the game $g_T$ that
gives worth $1$ to every coalition $S$ that meets $T$, that is with $S \cap T$ nonempty, and
worth $0$ to every other coalition.

Source: introduced here, for the game $g_C$ of V. Moulton, A. Spillner and K. Wicke, "Phylogenetic
Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical Biology 86
(2024), 103, Eq. (9) in the proof of Lemma 4.1, which is defined there for every subset $C$ of a
nonempty finite set $X$ as a game on the subsets of $X$. -/
noncomputable def intersectionGame (T : Finset Player) : CoopGame Player :=
  ⟨fun S => if ((T : Set Player) ∩ S).Nonempty then 1 else 0, by simp⟩

open Classical in
-- The worth of a coalition `S` in `g_T` is `1` if `S ∩ T` is nonempty and `0` otherwise.
theorem intersectionGame_charFun (T : Finset Player) (S : Set Player) :
    (intersectionGame T).charFun S = if ((T : Set Player) ∩ S).Nonempty then 1 else 0 :=
  rfl

/-- **The game of the coalitions meeting the empty set.** The game $g_\emptyset$ of the
coalitions meeting the empty set (`intersectionGame`) is the zero game.

Source: derived here. -/
theorem intersectionGame_empty : intersectionGame (∅ : Finset Player) = 0 := by
  ext S
  simp [intersectionGame_charFun, charFun_zero]

/-! ### Values on a subspace of games -/

/-- **Additive value.** For a linear subspace $L$ of the cooperative games on a set $N$ of players,
a map $\Phi : L \to \mathbb{R}^N$ with $\Phi(v + w) = \Phi(v) + \Phi(w)$ for all $v, w \in L$.

Source: introduced here, for the additivity (A) of V. Moulton, A. Spillner and K. Wicke,
"Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical
Biology 86 (2024), 103, Section 2, which is stated there for an index on the weightings
$\mathbb{L}(\mathcal{C})$ of a cluster system $\mathcal{C}$ and used in Theorem 4.3 for an index on
the space $\mathbb{PD}(\mathcal{C})$ of games. -/
def IsAdditiveValue {L : Submodule ℝ (CoopGame Player)} (Φ : L → Player → ℝ) : Prop :=
  ∀ v w : L, Φ (v + w) = Φ v + Φ w

/-- **Pareto efficient value.** For a linear subspace $L$ of the cooperative games on a finite set
$N$ of players, a map $\Phi : L \to \mathbb{R}^N$ with $\sum_{i \in N} \Phi(v)(i) = v(N)$ for every
$v \in L$.

Source: introduced here, for the Pareto efficiency (PE) of V. Moulton, A. Spillner and K. Wicke,
"Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical
Biology 86 (2024), 103, Section 4, which is stated there for an index on a linear subspace $L$ of
the games on the subsets of a nonempty finite set $X$. -/
def IsParetoEfficient [Fintype Player] {L : Submodule ℝ (CoopGame Player)}
    (Φ : L → Player → ℝ) : Prop :=
  ∀ v : L, ∑ i, Φ v i = (v : CoopGame Player).charFun Set.univ

/-- **Group proportional value.** For a linear subspace $L$ of the cooperative games on a set $N$
of players, a map $\Phi : L \to \mathbb{R}^N$ such that $\Phi(a g_T)(i) = a / |T|$ for $i \in T$
and $\Phi(a g_T)(i) = 0$ for $i \notin T$, for every nonempty finite $T \subseteq N$ and every
$a \in \mathbb{R}$ with $a g_T \in L$, where $g_T$ is the game of the coalitions meeting $T$
(`intersectionGame`).

Source: introduced here, for the group proportionality (GP) of V. Moulton, A. Spillner and K. Wicke,
"Phylogenetic Diversity Indices from an Affine and Projective Viewpoint", Bulletin of Mathematical
Biology 86 (2024), 103, Section 4, which is stated there for an index on a linear subspace $L$ of
the games on the subsets of a nonempty finite set $X$, for every nonempty $C \subseteq X$ and every
$a \in \mathbb{R}$, with a reference to Haake et al. (2008). -/
def IsGroupProportional [DecidableEq Player] {L : Submodule ℝ (CoopGame Player)}
    (Φ : L → Player → ℝ) : Prop :=
  ∀ (T : Finset Player), T.Nonempty → ∀ (a : ℝ) (h : a • intersectionGame T ∈ L) (i : Player),
    Φ ⟨a • intersectionGame T, h⟩ i = if i ∈ T then a / (T.card : ℝ) else 0

variable [DecidableEq Player]

/-- **The dual of a unanimity game.** For a nonempty finite coalition $T$, the dual
(`dualGame`) of the unanimity game of $T$ (`unanimity`) is the game $g_T$ of the coalitions
meeting $T$ (`intersectionGame`).

Source: derived here. -/
theorem dualGame_unanimity {T : Finset Player} (hT : T.Nonempty) :
    dualGame (unanimity T) = intersectionGame T := by
  classical
  ext S
  rw [dualGame_charFun, unanimity_charFun hT.ne_empty, unanimity_charFun hT.ne_empty,
    intersectionGame_charFun]
  have huniv : (T : Set Player) ⊆ Set.univ := Set.subset_univ _
  have hiff : (T : Set Player) ⊆ Sᶜ ↔ ¬ ((T : Set Player) ∩ S).Nonempty := by
    rw [Set.subset_compl_iff_disjoint_right, Set.not_nonempty_iff_eq_empty,
      Set.disjoint_iff_inter_eq_empty]
  by_cases h : ((T : Set Player) ∩ S).Nonempty
  · have h' : ¬ (T : Set Player) ⊆ Sᶜ := fun h'' => hiff.1 h'' h
    simp only [huniv, h', h, ite_true, ite_false, sub_zero]
  · have h' : (T : Set Player) ⊆ Sᶜ := hiff.2 h
    simp only [huniv, h', h, ite_true, ite_false, sub_self]

variable [Fintype Player]

-- The coalitions `S ∋ i` correspond to the coalitions `(S \ {i})ᶜ ∋ i`.
private theorem compl_erase_compl_erase {i : Player} {S : Finset Player} (hi : i ∈ S) :
    ((S.erase i)ᶜ.erase i)ᶜ = S := by
  ext x
  by_cases hx : x = i
  · subst hx
    simp [hi]
  · simp [hx]

-- The Shapley weight of a coalition `S ∋ i` equals that of `(S \ {i})ᶜ`.
private theorem shapleyWeight_card_compl_erase {i : Player} {S : Finset Player} (hi : i ∈ S) :
    shapleyWeight (Fintype.card Player) (S.erase i)ᶜ.card =
      shapleyWeight (Fintype.card Player) S.card := by
  have hS : 1 ≤ S.card := Finset.card_pos.2 ⟨i, hi⟩
  have hSn : S.card ≤ Fintype.card Player := Finset.card_le_univ S
  have hc : (S.erase i)ᶜ.card = Fintype.card Player - S.card + 1 := by
    rw [Finset.card_compl, Finset.card_erase_of_mem hi]
    omega
  have h1 : (S.erase i)ᶜ.card - 1 = Fintype.card Player - S.card := by omega
  have h2 : Fintype.card Player - (S.erase i)ᶜ.card = S.card - 1 := by omega
  unfold shapleyWeight
  rw [h1, h2, mul_comm ((Fintype.card Player - S.card).factorial : ℝ)]

/-- **Shapley's formula is invariant under duality.** On a finite set of players, Shapley's
formula (`shapleyFormula`) pays every player the same in a cooperative game $v$ as in its dual
game (`dualGame`).

Source: derived here. -/
theorem shapleyFormula_dualGame (v : CoopGame Player) :
    shapleyFormula (dualGame v) = shapleyFormula v := by
  funext i
  rw [shapleyFormula_apply, shapleyFormula_apply]
  refine Finset.sum_nbij' (fun S => (S.erase i)ᶜ) (fun S => (S.erase i)ᶜ) ?_ ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro S _
    simp
  · intro S hS
    exact compl_erase_compl_erase (Finset.mem_filter.1 hS).2
  · intro S hS
    exact compl_erase_compl_erase (Finset.mem_filter.1 hS).2
  · intro S hS
    have hi := (Finset.mem_filter.1 hS).2
    have herase : (S.erase i)ᶜ.erase i = Sᶜ := by
      ext x
      by_cases hx : x = i
      · subst hx
        simp [hi]
      · simp [hx]
    rw [shapleyWeight_card_compl_erase hi, herase, dualGame_charFun, dualGame_charFun,
      Finset.coe_compl, Finset.coe_compl]
    ring

/-- **Shapley's formula on the game of the coalitions meeting a set.** On a finite set of
players, Shapley's formula (`shapleyFormula`) pays $1 / |T|$ to each member of a nonempty
coalition $T$ in the game $g_T$ of the coalitions meeting $T$ (`intersectionGame`), and $0$ to
every other player.

Source: V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, proof of Theorem 4.3, where
the Shapley value of $a g_C$ is computed for every $a \in \mathbb{R}$. -/
theorem shapleyFormula_intersectionGame {T : Finset Player} (hT : T.Nonempty) (i : Player) :
    shapleyFormula (intersectionGame T) i = if i ∈ T then 1 / (T.card : ℝ) else 0 := by
  rw [← dualGame_unanimity hT, shapleyFormula_dualGame, shapleyFormula_unanimity hT]

omit [DecidableEq Player] [Fintype Player] in
/-- **The games of the coalitions meeting a set are linearly independent.** On a finite set of
players, the games $g_T$ of the coalitions meeting $T$ (`intersectionGame`), for the nonempty
coalitions $T$, are linearly independent.

Source: V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, proof of Lemma 4.1, where
this follows from the full rank of the intersection matrix of the nonempty subsets of $X$, quoted
there from Jukna (2011, p. 216). -/
theorem linearIndependent_intersectionGame [Finite Player] :
    LinearIndependent ℝ
      (fun T : {T : Finset Player // T ≠ ∅} => intersectionGame (T : Finset Player)) := by
  classical
  have h := (linearIndependent_unanimity (Player := Player)).map' dualGame
    (LinearMap.ker_eq_bot.2 dualGame_injective)
  convert h using 1
  funext T
  exact (dualGame_unanimity (Finset.nonempty_iff_ne_empty.2 T.2)).symm

end MathlibExt.GameTheory.ShapleyValue
