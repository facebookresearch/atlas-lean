/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.Convex.FirstOrderCondition
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Monotone games and their variational-inequality characterization

A continuous game has finitely many players `i : ι`; player `i` chooses an action in a set
`X i` of a real Hilbert space `E i` and pays the cost `f i x`, a function of the action profile
`x : ∀ i, E i`. Its gradient operator `F x = (∇_{x_i} f_i(x))_i` collects, for each player, the
gradient of the player's cost in the player's own action; it takes values in the Euclidean
product `PiLp 2 E`, whose inner product is the sum of the players' inner products. Action
profiles in `Set.univ.pi X` are the joint actions `𝒵 = ∏ i, X i`.

## Main definitions

* `IsContinuousGame X f`: the action sets are nonempty, compact and convex, the costs are
  continuously differentiable, and each cost is convex in the player's own action.
* `gradientOperator f x`: the gradient operator `F`.
* `IsMonotone X f`: `⟨F x - F y, x - y⟩ ≥ 0` for all joint actions `x`, `y`.
* `IsSmooth X f L`: `‖F x - F y‖ ≤ L ‖x - y‖` for all joint actions `x`, `y`.
* `IsNashEquilibrium X f x`: no player lowers its cost by changing its own action.
* `SolvesVariationalInequality X f x`: `⟨F x, y - x⟩ ≥ 0` for all joint actions `y`.

## Main results

* `isNashEquilibrium_iff_solvesVariationalInequality`: for convex action sets, costs convex in
  the player's own action and differentiable in it at `x`, `x` is a Nash equilibrium if and only
  if it solves the variational inequality.
* `isMonotone_of_zeroSum`: a two-player zero-sum game whose payoff is convex in the first
  player's action and concave in the second's, and differentiable in each player's own action at
  every joint action, is monotone.

## Implementation notes

Cai, Oikonomou and Zheng (NeurIPS 2022, Section 2; full version, Appendix A) define a continuous
game with players `1, …, N`, closed convex action sets `Z_i ⊆ ℝ^{n_i}` and costs
`f_i : ∏ Z_j → ℝ`; a Nash equilibrium is a profile `z*` with `f_i(z*) ≤ f_i(z_i', z*_{-i})` for
every player `i` and action `z_i'`; the operator is `F(z) = (∇_{z_1} f_1(z), …, ∇_{z_N} f_N(z))`,
and the game is `L`-smooth and monotone (their Definition 1) when `F` is `L`-Lipschitz and
`⟨F(z) - F(z'), z - z'⟩ ≥ 0` on `∏ Z_j`. Their Remark 1 notes that monotonicity makes each cost
convex in the player's own action, and their Lemma 1, citing Facchinei and Pang (Proposition
1.4.2) without proof, states that for a monotone game `z*` is a Nash equilibrium if and only if
`⟨F(z*), z* - z⟩ ≤ 0` for every joint action `z`.

Here the players form any finite type and their action spaces are real Hilbert spaces. Costs and
`gradientOperator` are defined on the whole product. The monotonicity, smoothness and equilibrium
predicates test feasible profiles; `IsContinuousGame` requires each cost to be continuously
differentiable on the whole product. An own-action gradient is zero where its section is not
differentiable.
`IsContinuousGame` follows the page rather than the source: besides allowing more general spaces,
it asks for nonempty compact action sets, continuously differentiable costs and convexity of each
cost in the player's own action, where the source asks for closed convex action sets and nothing
of the costs. A cost that is continuously differentiable on an open neighbourhood of the compact
set `∏ X_j` agrees there with a continuously differentiable function on the whole product, by a
smooth cutoff.

Neither theorem uses compactness or nonemptiness of the action sets, which matter for the
existence of equilibria. The characterization assumes, at the point `x`, only that each cost is
convex in the player's own action and differentiable in it; the game need not be monotone. For
the zero-sum game, the full version (Appendix A) states that
`F(x, y) = (∇_x f(x, y), -∇_y f(x, y))` is monotone and Lipschitz for smooth `f` convex in `x`
and concave in `y`, citing Facchinei and Pang (2007). Monotonicity is proved here from the
first-order inequalities of convex and concave functions, using only differentiability of `f` in
each player's own action at the joint actions; the Lipschitz part is not proved.

## References

* Y. Cai, A. Oikonomou and W. Zheng, *Finite-time last-iterate convergence for learning in
  multi-player games*, NeurIPS 2022: Section 2 (continuous games, Definition 1, Remark 1 and
  Lemma 1); full version arXiv:2204.09228v3: Section 2 (the variational inequality (3), monotone
  and `L`-Lipschitz operators) and Appendix A ("Min-Max Saddle Points", "Equilibria of Monotone
  Games").
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace MathlibExt.GameTheory.MonotoneGame

open MathlibExt.Analysis.Convex.FirstOrderCondition (add_fderiv_le_of_convexOn
  isMinOn_iff_forall_fderiv_nonneg)

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- **Continuous game with convex costs.** The action sets `X i` and costs `f i` of the players
`i : ι` form a continuous game when every `X i` is nonempty, compact and convex, every cost
`f i : (∀ j, E j) → ℝ` is continuously differentiable, and at every joint action `x`, with
`x j ∈ X j` for all `j`, the cost `a ↦ f i (x with x i replaced by a)` is convex on `X i`.

Source: introduced here, for the continuous games of Y. Cai, A. Oikonomou and W. Zheng,
NeurIPS 2022, Section 2 (full version arXiv:2204.09228v3, Appendix A), which are stated there for
players `1, …, N` with closed convex action sets in `ℝ^{n_i}` and arbitrary costs. -/
structure IsContinuousGame (X : ∀ i, Set (E i)) (f : ι → (∀ i, E i) → ℝ) : Prop where
  /-- Every action set is nonempty. -/
  nonempty : ∀ i, (X i).Nonempty
  /-- Every action set is compact. -/
  isCompact : ∀ i, IsCompact (X i)
  /-- Every action set is convex. -/
  convex : ∀ i, Convex ℝ (X i)
  /-- Every cost is continuously differentiable. -/
  contDiff : ∀ i, ContDiff ℝ 1 (f i)
  /-- Every cost is convex in the player's own action. -/
  convexOn : ∀ i, ∀ x ∈ univ.pi X, ConvexOn ℝ (X i) fun a => f i (Function.update x i a)

/-- **Gradient operator of a game.** For costs `f i : (∀ j, E j) → ℝ`, the operator
`F x = (∇_{x_i} f_i(x))_i` in the Euclidean product `PiLp 2 E`, whose component `i` is the
gradient at `x i` of `a ↦ f i (x with x i replaced by a)`, taken to be `0` where that function is
not differentiable.

Source: introduced here, for the operator `F_G` of Y. Cai, A. Oikonomou and W. Zheng,
NeurIPS 2022, Section 2 (full version arXiv:2204.09228v3, Appendix A), which is stated there for
players `1, …, N` with action sets in `ℝ^{n_i}` as `(∇_{z_1} f_1(z), …, ∇_{z_N} f_N(z))`. -/
noncomputable def gradientOperator (f : ι → (∀ i, E i) → ℝ) (x : ∀ i, E i) : PiLp 2 E :=
  WithLp.toLp 2 fun i => gradient (fun a => f i (Function.update x i a)) (x i)

/-- **Monotone game.** The game with action sets `X i` and costs `f i` is monotone when
`0 ≤ ⟪F x - F y, x - y⟫` for all `x`, `y` with `x i, y i ∈ X i` for every `i`, where `F` is the
gradient operator (its component `i` read as `0` where the cost is not differentiable in player
`i`'s action) and the inner product is that of `PiLp 2 E`, the sum of the players' inner
products.

Source: introduced here, for the monotone games of Y. Cai, A. Oikonomou and W. Zheng,
NeurIPS 2022, Section 2, Definition 1 (full version arXiv:2204.09228v3, Appendix A), which are
stated there for players `1, …, N` with closed convex action sets in `ℝ^{n_i}` and the inner
product of `ℝ^n`. -/
def IsMonotone (X : ∀ i, Set (E i)) (f : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ x ∈ univ.pi X, ∀ y ∈ univ.pi X,
    0 ≤ ⟪gradientOperator f x - gradientOperator f y, WithLp.toLp 2 x - WithLp.toLp 2 y⟫_ℝ

/-- **Smooth game.** The game with action sets `X i` and costs `f i` is `L`-smooth when
`‖F x - F y‖ ≤ L ‖x - y‖` for all `x`, `y` with `x i, y i ∈ X i` for every `i`, where `F` is the
gradient operator (its component `i` read as `0` where the cost is not differentiable in player
`i`'s action) and both norms are those of `PiLp 2 E`.

Source: introduced here, for the `L`-smooth games of Y. Cai, A. Oikonomou and W. Zheng,
NeurIPS 2022, Section 2, Definition 1 (`L`-Lipschitz operators in the full version
arXiv:2204.09228v3, Section 2), which are stated there for players `1, …, N` with closed convex
action sets in `ℝ^{n_i}` and the Euclidean norm of `ℝ^n`. -/
def IsSmooth (X : ∀ i, Set (E i)) (f : ι → (∀ i, E i) → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ univ.pi X, ∀ y ∈ univ.pi X,
    ‖gradientOperator f x - gradientOperator f y‖ ≤ L * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖

/-- **Nash equilibrium of a continuous game.** A joint action `x`, with `x i ∈ X i` for every
`i`, is a Nash equilibrium when `f i x ≤ f i (x with x i replaced by a)` for every player `i` and
every `a ∈ X i`.

Source: introduced here, for the Nash equilibria of Y. Cai, A. Oikonomou and W. Zheng,
NeurIPS 2022, Section 2 (full version arXiv:2204.09228v3, Appendix A), which are stated there for
players `1, …, N` with closed convex action sets in `ℝ^{n_i}`. -/
def IsNashEquilibrium (X : ∀ i, Set (E i)) (f : ι → (∀ i, E i) → ℝ) (x : ∀ i, E i) : Prop :=
  x ∈ univ.pi X ∧ ∀ i, ∀ a ∈ X i, f i x ≤ f i (Function.update x i a)

/-- **Variational inequality of a game.** A joint action `x`, with `x i ∈ X i` for every `i`,
solves the variational inequality of the game when `0 ≤ ⟪F x, y - x⟫` for every `y` with
`y i ∈ X i` for every `i`, where `F` is the gradient operator (its component `i` read as `0` where
the cost is not differentiable in player `i`'s action) and the inner product is that of
`PiLp 2 E`.

Source: introduced here, for the variational inequality of Y. Cai, A. Oikonomou and W. Zheng,
NeurIPS 2022, Section 2, Lemma 1 (full version arXiv:2204.09228v3, Section 2, inequality (3)),
which is stated there as `⟨F(z*), z* - z⟩ ≤ 0` for every `z` in a closed convex set of `ℝ^n`. -/
def SolvesVariationalInequality (X : ∀ i, Set (E i)) (f : ι → (∀ i, E i) → ℝ)
    (x : ∀ i, E i) : Prop :=
  x ∈ univ.pi X ∧ ∀ y ∈ univ.pi X, 0 ≤ ⟪gradientOperator f x, WithLp.toLp 2 y - WithLp.toLp 2 x⟫_ℝ

-- The inner product of the gradient operator with a deviation of player `i` alone is player
-- `i`'s directional derivative.
private theorem inner_gradientOperator_update (f : ι → (∀ i, E i) → ℝ) (x : ∀ i, E i) (i : ι)
    (a : E i) :
    ⟪gradientOperator f x, WithLp.toLp 2 (Function.update x i a) - WithLp.toLp 2 x⟫_ℝ =
      fderiv ℝ (fun b => f i (Function.update x i b)) (x i) (a - x i) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp only [gradientOperator, PiLp.sub_apply, PiLp.toLp_apply, Function.update_self]
    exact inner_gradient_left
  · intro j _ hj
    simp [PiLp.sub_apply, Function.update_of_ne hj]
  · simp

/-- **Nash equilibria and the variational inequality.** Consider finitely many players with convex
action sets $X_i$ in real Hilbert spaces and costs $f_i$ on the ambient product. Fix a profile
$x$. With the other actions fixed at $x_{-i}$, suppose each cost is convex on $X_i$ and
differentiable at $x_i$. Then $x$ is a Nash equilibrium if and only if it is feasible and
$\langle F(x), y-x\rangle \ge 0$ for every feasible profile $y$. Here $F$ collects the players'
own-action gradients, and the pairing is the sum of the players' inner products.

Source: Y. Cai, A. Oikonomou and W. Zheng, NeurIPS 2022, §2, Lemma 1, citing Facchinei and Pang,
Proposition 1.4.2, for monotone games on closed convex Euclidean action sets. The version for
real Hilbert action spaces under own-action convexity and differentiability at the profile,
without assuming monotonicity, is derived here. -/
theorem isNashEquilibrium_iff_solvesVariationalInequality {X : ∀ i, Set (E i)}
    {f : ι → (∀ i, E i) → ℝ} {x : ∀ i, E i}
    (hcvx : ∀ i, ConvexOn ℝ (X i) fun a => f i (Function.update x i a))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun a => f i (Function.update x i a)) (x i)) :
    IsNashEquilibrium X f x ↔ SolvesVariationalInequality X f x := by
  -- Player `i`'s cost, as a function of its own action, is minimized at `x i` exactly when its
  -- derivative there is nonnegative towards every action.
  have hiff (i) (hxi : x i ∈ X i) :=
    isMinOn_iff_forall_fderiv_nonneg (hcvx i) hxi (hdiff i).hasFDerivAt
  constructor
  · rintro ⟨hx, hne⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    have hmin : IsMinOn (fun a => f i (Function.update x i a)) (X i) (x i) := fun a ha => by
      simpa only [Set.mem_ofPred_eq, Function.update_eq_self] using hne i a ha
    simpa only [gradientOperator, PiLp.sub_apply, PiLp.toLp_apply, inner_gradient_left] using
      (hiff i (hx i (mem_univ i))).1 hmin (y i) (hy i (mem_univ i))
  · rintro ⟨hx, hvi⟩
    refine ⟨hx, fun i a ha => ?_⟩
    have hmin := (hiff i (hx i (mem_univ i))).2 fun b hb => by
      have hupd : Function.update x i b ∈ univ.pi X := fun j _ => by
        rcases eq_or_ne j i with rfl | hj
        · simpa using hb
        · simpa [Function.update_of_ne hj] using hx j (mem_univ j)
      simpa only [inner_gradientOperator_update] using hvi _ hupd
    simpa only [Function.update_eq_self] using isMinOn_iff.1 hmin a ha

end General

section ZeroSum

variable {E : Fin 2 → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]

/-- **Monotonicity of a two-player zero-sum game.** Let the players have action sets $X$ and $Y$
in real Hilbert spaces, and opposite costs $g$ and $-g$ on the ambient product. At each feasible
profile $(x,y)$, suppose $g(\cdot,y)$ is convex on $X$ and differentiable at $x$, and
$g(x,\cdot)$ is concave on $Y$ and differentiable at $y$. Then the game is monotone: for all
feasible profiles $z,w$, $\langle F(z)-F(w), z-w\rangle \ge 0$, where $F$ collects the two
players' own-action cost gradients.

Source: Y. Cai, A. Oikonomou and W. Zheng, NeurIPS 2022, supplementary material, Appendix D,
“Min-Max Saddle Points”, citing Facchinei and Pang (2007), for a smooth convex-concave payoff
on closed convex Euclidean sets. Monotonicity for real Hilbert action spaces under the stated
partial differentiability assumptions is derived here. -/
theorem isMonotone_of_zeroSum {X : ∀ i, Set (E i)} {f : Fin 2 → (∀ i, E i) → ℝ}
    (hzs : ∀ z, f 1 z = -f 0 z)
    (hconv : ∀ z ∈ univ.pi X, ConvexOn ℝ (X 0) fun a => f 0 (Function.update z 0 a))
    (hconc : ∀ z ∈ univ.pi X, ConcaveOn ℝ (X 1) fun b => f 0 (Function.update z 1 b))
    (hdiff : ∀ z ∈ univ.pi X, ∀ i,
      DifferentiableAt ℝ (fun a => f 0 (Function.update z i a)) (z i)) :
    IsMonotone X f := by
  intro z hz w hw
  -- First-order inequalities of the convex and concave sections of the payoff.
  have hcx : ∀ u ∈ univ.pi X, ∀ v ∈ univ.pi X,
      f 0 u + fderiv ℝ (fun a => f 0 (Function.update u 0 a)) (u 0) (v 0 - u 0) ≤
        f 0 (Function.update u 0 (v 0)) := fun u hu v hv => by
    simpa only [Function.update_eq_self] using add_fderiv_le_of_convexOn (hconv u hu)
      (hu 0 (mem_univ 0)) (hv 0 (mem_univ 0)) (hdiff u hu 0).hasFDerivAt
  have hcc : ∀ u ∈ univ.pi X, ∀ v ∈ univ.pi X,
      f 0 (Function.update u 1 (v 1)) ≤
        f 0 u + fderiv ℝ (fun b => f 0 (Function.update u 1 b)) (u 1) (v 1 - u 1) :=
    fun u hu v hv => by
      have h := add_fderiv_le_of_convexOn (hconc u hu).neg (hu 1 (mem_univ 1))
        (hv 1 (mem_univ 1)) (hdiff u hu 1).hasFDerivAt.neg
      simp only [Pi.neg_apply, Function.update_eq_self, neg_apply] at h
      linarith
  -- For two players, changing one player's action in `z` to that of `w` is changing the other
  -- player's action in `w` to that of `z`.
  have h01 : Function.update z 0 (w 0) = Function.update w 1 (z 1) := by
    funext j
    fin_cases j <;> simp
  have h10 : Function.update z 1 (w 1) = Function.update w 0 (z 0) := by
    funext j
    fin_cases j <;> simp
  have h1 := hcx z hz w hw
  have h2 := hcx w hw z hz
  have h3 := hcc z hz w hw
  have h4 := hcc w hw z hz
  rw [h01] at h1
  rw [h10] at h3
  simp only [gradientOperator, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    inner_sub_left, inner_gradient_left, hzs, fderiv_fun_neg, neg_apply, map_sub] at h1 h2 h3 h4 ⊢
  linarith

end ZeroSum

end MathlibExt.GameTheory.MonotoneGame
