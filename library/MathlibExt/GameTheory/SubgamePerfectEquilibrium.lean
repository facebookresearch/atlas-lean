/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BackwardInductionNormalForm
public import MathlibExt.GameTheory.NormalForm
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Subgame-perfect equilibria of perfect-information games with chance nodes

A finite perfect-information game tree with chance nodes has leaves carrying a real payoff for
every player, decision nodes where one player chooses among finitely many, at least one, actions,
and chance nodes that draw a child with a probability mass function. A pure strategy of a player
chooses an action at each of the player's decision nodes, including nodes that are never reached.
A pure profile gives every player the expected payoff over chance moves, which defines the
strategic form of the tree.

Every node is the root of a subgame, so, for finitely many players, a pure profile is a
subgame-perfect equilibrium when its restriction to the subtree rooted at each node is a pure Nash
equilibrium (`IsPureNash`) of that subtree's strategic form.

## Main results

* `PerfectInfoChanceGame.exists_isSubgamePerfect`: for finitely many players, backward induction
  gives every finite perfect-information game tree with chance nodes a pure subgame-perfect
  equilibrium.

## Further results

* `PerfectInfoChanceGame.isSubgamePerfect_iff_isBackwardInduction`: for finitely many players, a
  pure profile is subgame perfect exactly when it is a backward-induction profile: at each decision
  node the chosen action is optimal for the mover given the profile below (the one-shot deviation
  principle).
* `PerfectInfoGame.Profile.isSubgamePerfect_iff_isBackwardInduction`: on a tree without chance
  nodes, for any player type, a pure profile is subgame perfect exactly when it is a
  backward-induction profile (the one-shot deviation principle).
* `PerfectInfoChanceGame.isSubgamePerfect_ofPerfectInfoGame_iff`: for finitely many players, on a
  tree without chance nodes (`MathlibExt.GameTheory.PerfectInfoGame`), subgame perfection agrees
  with `PerfectInfoGame.Profile.IsSubgamePerfect`; there the pure strategies are those of
  `PerfectInfoGame.Strategy` (`PerfectInfoChanceGame.strategyEquiv`), and the strategic form has
  the payoffs and the Nash equilibria of `PerfectInfoGame.inducedGame`.

## References

* B. von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive Form",
  in *Algorithmic Game Theory*, Cambridge University Press, 2007, §3.7 (extensive games with
  chance moves, perfect information, pure strategies and the strategic form) and §3.8 (subgames,
  subgame-perfect equilibria and Algorithm 3.9, backward induction for perfect information).
-/

@[expose] public section

namespace MathlibExt.GameTheory

universe u

/-- **Perfect-information game tree with chance nodes.** A finite game tree with players `ι`: a
leaf carries a real payoff for each player, a decision node of `player` has one child for each of
its `n + 1` actions, and a chance node draws one of its `n` children with the probabilities `law`.

Source: B. von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive
Form", in *Algorithmic Game Theory*, Cambridge University Press, 2007, §3.7. -/
inductive PerfectInfoChanceGame (ι : Type u) where
  /-- A leaf with payoff `payoff j` to each player `j`. -/
  | leaf (payoff : ι → ℝ) : PerfectInfoChanceGame ι
  /-- A decision node where `player` chooses one of `n + 1` actions. -/
  | node (player : ι) {n : ℕ} (child : Fin (n + 1) → PerfectInfoChanceGame ι) :
      PerfectInfoChanceGame ι
  /-- A chance node that draws child `k` with probability `law k`. -/
  | chance {n : ℕ} (law : PMF (Fin n)) (child : Fin n → PerfectInfoChanceGame ι) :
      PerfectInfoChanceGame ι

namespace PerfectInfoChanceGame

variable {ι : Type u}

/-- **Pure strategy in a perfect-information game tree with chance nodes.** A pure strategy of
player `i` in `t` chooses an action at every decision node of `t` that `i` owns, reached or not.
At a leaf it holds nothing; at a decision node of `j` with `n + 1` actions it holds a component of
type `i = j → Fin (n + 1)`, which is an action when `i` is the owner `j` and holds no choice
otherwise, and a pure strategy in every subtree; at a chance node it holds a pure strategy in every
subtree.

Source: B. von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive
Form", in *Algorithmic Game Theory*, Cambridge University Press, 2007, §3.7. -/
def Strategy : PerfectInfoChanceGame ι → ι → Type
  | leaf _, _ => Unit
  | node j (n := n) child, i => (i = j → Fin (n + 1)) × ∀ k, Strategy (child k) i
  | chance _ child, i => ∀ k, Strategy (child k) i

instance instFiniteStrategy (t : PerfectInfoChanceGame ι) (i : ι) : Finite (Strategy t i) := by
  induction t with
  | leaf => exact inferInstanceAs (Finite Unit)
  | node j child ih => exact inferInstanceAs (Finite ((i = j → Fin _) × ∀ k, Strategy (child k) i))
  | chance law child ih => exact inferInstanceAs (Finite (∀ k, Strategy (child k) i))

instance instNonemptyStrategy (t : PerfectInfoChanceGame ι) (i : ι) :
    Nonempty (Strategy t i) := by
  induction t with
  | leaf => exact ⟨()⟩
  | node j child ih => exact ⟨(fun _ => 0, fun k => Classical.choice (ih k))⟩
  | chance law child ih => exact ⟨fun k => Classical.choice (ih k)⟩

noncomputable instance instFintypeStrategy (t : PerfectInfoChanceGame ι) (i : ι) :
    Fintype (Strategy t i) :=
  Fintype.ofFinite _

-- The payoff vector of a pure profile: the leaf's payoff; at a decision node, that of the child of
-- the mover's chosen action under the profile's strategies there; at a chance node, the sum over
-- the children of the child's probability times the child's payoff.
noncomputable def outcome : (t : PerfectInfoChanceGame ι) → (∀ i, Strategy t i) → ι → ℝ
  | leaf payoff, _ => payoff
  | node j child, σ => outcome (child ((σ j).1 rfl)) fun i => (σ i).2 ((σ j).1 rfl)
  | chance law child, σ => fun p => ∑ k, (law k).toReal * outcome (child k) (fun i => σ i k) p

@[simp]
theorem outcome_leaf (payoff : ι → ℝ) (σ : ∀ i, Strategy (leaf payoff) i) :
    (leaf payoff).outcome σ = payoff :=
  rfl

theorem outcome_node (j : ι) {n : ℕ} (child : Fin (n + 1) → PerfectInfoChanceGame ι)
    (σ : ∀ i, Strategy (node j child) i) :
    (node j child).outcome σ =
      (child ((σ j).1 rfl)).outcome fun i => (σ i).2 ((σ j).1 rfl) :=
  rfl

theorem outcome_chance {n : ℕ} (law : PMF (Fin n)) (child : Fin n → PerfectInfoChanceGame ι)
    (σ : ∀ i, Strategy (chance law child) i) (p : ι) :
    (chance law child).outcome σ p = ∑ k, (law k).toReal * (child k).outcome (fun i => σ i k) p :=
  rfl

/-- **Strategic form of a perfect-information game tree with chance nodes.** The strategic game
with players `ι`, strategy set `Strategy t i` for player `i`, and payoff `t.outcome σ i` to player
`i` at the pure profile `σ`: at a leaf its payoff; at a decision node the payoff, under the
profile, of the subtree of the action its owner chooses; at a chance node the sum over the
children of each child's probability times its payoff.

Source: B. von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive
Form", in *Algorithmic Game Theory*, Cambridge University Press, 2007, §3.7. -/
noncomputable def strategicForm (t : PerfectInfoChanceGame ι) : StrategicGame ι (Strategy t) where
  payoff i σ := t.outcome σ i
  strategy_nonempty _ := inferInstance

-- The nodes of a tree: its root, or a node of the subtree of one of the root's children.
inductive Node : PerfectInfoChanceGame ι → Type u
  -- The root of the tree.
  | root {t : PerfectInfoChanceGame ι} : Node t
  -- A node of the subtree of action `k` at a root decision node.
  | underChoice {j : ι} {n : ℕ} {child : Fin (n + 1) → PerfectInfoChanceGame ι} (k : Fin (n + 1))
      (u : Node (child k)) : Node (node j child)
  -- A node of the subtree of outcome `k` at a root chance node.
  | underChance {n : ℕ} {law : PMF (Fin n)} {child : Fin n → PerfectInfoChanceGame ι} (k : Fin n)
      (u : Node (child k)) : Node (chance law child)

-- The subtree rooted at a node.
def Node.subtree : {t : PerfectInfoChanceGame ι} → Node t → PerfectInfoChanceGame ι
  | t, .root => t
  | _, .underChoice _ u => u.subtree
  | _, .underChance _ u => u.subtree

-- The restriction of a pure profile to the subtree rooted at a node.
def Node.restrict : {t : PerfectInfoChanceGame ι} → (u : Node t) → (∀ i, Strategy t i) →
    ∀ i, Strategy u.subtree i
  | _, .root, σ => σ
  | _, .underChoice k u, σ => u.restrict fun i => (σ i).2 k
  | _, .underChance k u, σ => u.restrict fun i => σ i k

/-- **Subgame-perfect equilibrium of a perfect-information game.** For finitely many players `ι`,
a pure profile `σ` of the perfect-information game tree with chance nodes `t` is a subgame-perfect
equilibrium when for every node `u` of `t`, the root and every decision node, chance node and leaf,
the restriction of `σ` to the subtree rooted at `u` is a pure Nash equilibrium (`IsPureNash`) of
that subtree's strategic form with costs `-payoff`: no player lowers their cost by changing only
their own strategy.

Source: B. von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive
Form", in *Algorithmic Game Theory*, Cambridge University Press, 2007, §3.8. -/
def IsSubgamePerfect [Fintype ι] [DecidableEq ι] (t : PerfectInfoChanceGame ι)
    (σ : ∀ i, Strategy t i) : Prop :=
  ∀ u : Node t, _root_.IsPureNash (strategicForm u.subtree).cost (u.restrict σ)

/-- **Backward-induction profile of a perfect-information game tree with chance nodes.** A pure
profile `σ` of `t` is a backward-induction profile when at every decision node, reached or not, no
action gives the node's owner a larger payoff than the chosen one, each action valued by the
payoff of its subtree under `σ`.

Source: B. von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive
Form", in *Algorithmic Game Theory*, Cambridge University Press, 2007, §3.8, Algorithm 3.9. -/
def IsBackwardInduction : (t : PerfectInfoChanceGame ι) → (∀ i, Strategy t i) → Prop
  | leaf _, _ => True
  | node j child, σ =>
      (∀ k, (child k).outcome (fun i => (σ i).2 k) j ≤ (node j child).outcome σ j) ∧
        ∀ k, IsBackwardInduction (child k) fun i => (σ i).2 k
  | chance _ child, σ => ∀ k, IsBackwardInduction (child k) fun i => σ i k

section Equilibrium

variable [DecidableEq ι]

private theorem update_restrict_node {j : ι} {n : ℕ} {child : Fin (n + 1) → PerfectInfoChanceGame ι}
    (σ : ∀ i, Strategy (node j child) i) (i : ι) (s : Strategy (node j child) i)
    (k : Fin (n + 1)) :
    (fun p => (Function.update σ i s p).2 k) = Function.update (fun p => (σ p).2 k) i (s.2 k) :=
  funext fun p => Function.apply_update (fun _ x => x.2 k) σ i s p

private theorem update_restrict_chance {n : ℕ} {law : PMF (Fin n)}
    {child : Fin n → PerfectInfoChanceGame ι} (σ : ∀ i, Strategy (chance law child) i) (i : ι)
    (s : Strategy (chance law child) i) (k : Fin n) :
    (fun p => Function.update σ i s p k) = Function.update (fun p => σ p k) i (s k) :=
  funext fun p => Function.apply_update (fun _ x => x k) σ i s p

private theorem outcome_update_node_self {j : ι} {n : ℕ}
    {child : Fin (n + 1) → PerfectInfoChanceGame ι} (σ : ∀ i, Strategy (node j child) i)
    (s : Strategy (node j child) j) :
    (node j child).outcome (Function.update σ j s) =
      (child (s.1 rfl)).outcome
        (Function.update (fun p => (σ p).2 (s.1 rfl)) j (s.2 (s.1 rfl))) := by
  have hs : Function.update σ j s j = s := Function.update_self j s σ
  change (child ((Function.update σ j s j).1 rfl)).outcome
      (fun p => (Function.update σ j s p).2 ((Function.update σ j s j).1 rfl)) = _
  rw [hs, update_restrict_node]

private theorem outcome_update_node_of_ne {j : ι} {n : ℕ}
    {child : Fin (n + 1) → PerfectInfoChanceGame ι} (σ : ∀ i, Strategy (node j child) i)
    {i : ι} (hij : i ≠ j) (s : Strategy (node j child) i) :
    (node j child).outcome (Function.update σ i s) =
      (child ((σ j).1 rfl)).outcome
        (Function.update (fun p => (σ p).2 ((σ j).1 rfl)) i (s.2 ((σ j).1 rfl))) := by
  have hs : Function.update σ i s j = σ j := Function.update_of_ne (Ne.symm hij) s σ
  change (child ((Function.update σ i s j).1 rfl)).outcome
      (fun p => (Function.update σ i s p).2 ((Function.update σ i s j).1 rfl)) = _
  rw [hs, update_restrict_node]

private theorem outcome_update_chance {n : ℕ} {law : PMF (Fin n)}
    {child : Fin n → PerfectInfoChanceGame ι} (σ : ∀ i, Strategy (chance law child) i) (i : ι)
    (s : Strategy (chance law child) i) (p : ι) :
    (chance law child).outcome (Function.update σ i s) p =
      ∑ k, (law k).toReal * (child k).outcome (Function.update (fun q => σ q k) i (s k)) p := by
  change ∑ k, (law k).toReal * (child k).outcome (fun q => Function.update σ i s q k) p = _
  simp only [update_restrict_chance]

-- A backward-induction profile admits no profitable unilateral deviation.
theorem IsBackwardInduction.outcome_update_le {t : PerfectInfoChanceGame ι}
    {σ : ∀ i, Strategy t i} (h : IsBackwardInduction t σ) (i : ι) (s : Strategy t i) :
    t.outcome (Function.update σ i s) i ≤ t.outcome σ i := by
  induction t with
  | leaf payoff => exact le_rfl
  | node j child ih =>
    obtain ⟨hopt, hsub⟩ := h
    by_cases hij : i = j
    · subst hij
      rw [outcome_update_node_self]
      exact (ih (s.1 rfl) (hsub (s.1 rfl)) (s.2 (s.1 rfl))).trans (hopt (s.1 rfl))
    · rw [outcome_update_node_of_ne σ hij]
      exact ih _ (hsub _) _
  | chance law child ih =>
    rw [outcome_update_chance]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (ih k (h k) (s k)) ENNReal.toReal_nonneg

variable [Fintype ι]

-- A pure Nash equilibrium of a strategic form, in payoffs.
theorem isPureNash_strategicForm_iff (t : PerfectInfoChanceGame ι) (σ : ∀ i, Strategy t i) :
    _root_.IsPureNash (strategicForm t).cost σ ↔
      ∀ (i : ι) (s : Strategy t i), t.outcome (Function.update σ i s) i ≤ t.outcome σ i := by
  simp only [_root_.IsPureNash, StrategicGame.cost, strategicForm, neg_le_neg_iff]

-- Every pure profile of a leaf is subgame perfect.
theorem isSubgamePerfect_leaf (payoff : ι → ℝ) (σ : ∀ i, Strategy (leaf payoff) i) :
    IsSubgamePerfect (leaf payoff) σ := by
  intro u
  cases u with
  | root => exact (isPureNash_strategicForm_iff _ σ).2 fun _ _ => le_rfl

-- Subgame perfection at a decision node: a pure Nash equilibrium there, and subgame perfect below.
theorem isSubgamePerfect_node_iff {j : ι} {n : ℕ} {child : Fin (n + 1) → PerfectInfoChanceGame ι}
    (σ : ∀ i, Strategy (node j child) i) :
    IsSubgamePerfect (node j child) σ ↔
      _root_.IsPureNash (strategicForm (node j child)).cost σ ∧
        ∀ k, IsSubgamePerfect (child k) fun i => (σ i).2 k := by
  constructor
  · intro h
    exact ⟨h .root, fun k u => h (.underChoice k u)⟩
  · rintro ⟨hroot, hsub⟩ u
    cases u with
    | root => exact hroot
    | underChoice k u => exact hsub k u

-- Subgame perfection at a chance node: a pure Nash equilibrium there, and subgame perfect below.
theorem isSubgamePerfect_chance_iff {n : ℕ} {law : PMF (Fin n)}
    {child : Fin n → PerfectInfoChanceGame ι} (σ : ∀ i, Strategy (chance law child) i) :
    IsSubgamePerfect (chance law child) σ ↔
      _root_.IsPureNash (strategicForm (chance law child)).cost σ ∧
        ∀ k, IsSubgamePerfect (child k) fun i => σ i k := by
  constructor
  · intro h
    exact ⟨h .root, fun k u => h (.underChance k u)⟩
  · rintro ⟨hroot, hsub⟩ u
    cases u with
    | root => exact hroot
    | underChance k u => exact hsub k u

-- A subgame-perfect equilibrium is a pure Nash equilibrium of the whole tree.
theorem IsSubgamePerfect.isPureNash {t : PerfectInfoChanceGame ι} {σ : ∀ i, Strategy t i}
    (h : IsSubgamePerfect t σ) : _root_.IsPureNash (strategicForm t).cost σ :=
  h .root

-- A subgame-perfect equilibrium is a Nash equilibrium of the whole tree's strategic form.
theorem IsSubgamePerfect.isNash {t : PerfectInfoChanceGame ι} {σ : ∀ i, Strategy t i}
    (h : IsSubgamePerfect t σ) : (strategicForm t).IsNash σ :=
  ((strategicForm t).isNash_iff_isPureNash_cost σ).2 h.isPureNash

-- Subgame perfection passes to the subtree rooted at every node.
theorem IsSubgamePerfect.restrict {t : PerfectInfoChanceGame ι} {σ : ∀ i, Strategy t i}
    (h : IsSubgamePerfect t σ) (u : Node t) : IsSubgamePerfect u.subtree (u.restrict σ) := by
  induction u with
  | root => exact h
  | underChoice k u ih => exact ih ((isSubgamePerfect_node_iff σ).1 h |>.2 k)
  | underChance k u ih => exact ih ((isSubgamePerfect_chance_iff σ).1 h |>.2 k)

-- A backward-induction profile is subgame perfect.
theorem IsBackwardInduction.isSubgamePerfect {t : PerfectInfoChanceGame ι}
    {σ : ∀ i, Strategy t i} (h : IsBackwardInduction t σ) : IsSubgamePerfect t σ := by
  induction t with
  | leaf payoff => exact isSubgamePerfect_leaf payoff σ
  | node j child ih =>
    exact (isSubgamePerfect_node_iff σ).2
      ⟨(isPureNash_strategicForm_iff _ σ).2 h.outcome_update_le, fun k => ih k (h.2 k)⟩
  | chance law child ih =>
    exact (isSubgamePerfect_chance_iff σ).2
      ⟨(isPureNash_strategicForm_iff _ σ).2 h.outcome_update_le, fun k => ih k (h k)⟩

-- A subgame-perfect equilibrium is a backward-induction profile.
theorem IsSubgamePerfect.isBackwardInduction {t : PerfectInfoChanceGame ι}
    {σ : ∀ i, Strategy t i} (h : IsSubgamePerfect t σ) : IsBackwardInduction t σ := by
  induction t with
  | leaf payoff => trivial
  | node j child ih =>
    obtain ⟨hroot, hsub⟩ := (isSubgamePerfect_node_iff σ).1 h
    refine ⟨fun k => ?_, fun k => ih k (hsub k)⟩
    have hle := (congrFun (outcome_update_node_self σ (fun _ => k, (σ j).2)) j).symm.trans_le
      ((isPureNash_strategicForm_iff _ σ).1 hroot j (fun _ => k, (σ j).2))
    change (child k).outcome (Function.update (fun p => (σ p).2 k) j ((σ j).2 k)) j ≤ _ at hle
    have hself : Function.update (fun p => (σ p).2 k) j ((σ j).2 k) = fun p => (σ p).2 k :=
      Function.update_eq_self j _
    rwa [hself] at hle
  | chance law child ih =>
    exact fun k => ih k ((isSubgamePerfect_chance_iff σ).1 h |>.2 k)

-- The one-shot deviation principle with chance nodes: a pure profile is subgame perfect exactly
-- when at every decision node, reached or not, the chosen action is optimal for the node's owner
-- given the profile below it.
theorem isSubgamePerfect_iff_isBackwardInduction (t : PerfectInfoChanceGame ι)
    (σ : ∀ i, Strategy t i) : IsSubgamePerfect t σ ↔ IsBackwardInduction t σ :=
  ⟨IsSubgamePerfect.isBackwardInduction, IsBackwardInduction.isSubgamePerfect⟩

end Equilibrium

-- Backward induction: every tree has a backward-induction profile.
theorem exists_isBackwardInduction (t : PerfectInfoChanceGame ι) :
    ∃ σ : ∀ i, Strategy t i, IsBackwardInduction t σ := by
  induction t with
  | leaf payoff => exact ⟨fun _ => (), trivial⟩
  | node j child ih =>
    choose τ hτ using ih
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
      (fun k => (child k).outcome (τ k) j) Finset.univ_nonempty
    exact ⟨fun i => (fun _ => a, fun k => τ k i), fun k => ha k (Finset.mem_univ k), hτ⟩
  | chance law child ih =>
    choose τ hτ using ih
    exact ⟨fun i k => τ k i, hτ⟩

/-- **Existence of a pure subgame-perfect equilibrium with chance nodes.** For finitely many
players, every finite perfect-information game tree with chance nodes has a pure profile that is a
backward-induction profile and a subgame-perfect equilibrium.

Source: B. von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive
Form", in *Algorithmic Game Theory*, Cambridge University Press, 2007, §3.8, Algorithm 3.9. -/
theorem exists_isSubgamePerfect [Fintype ι] [DecidableEq ι] (t : PerfectInfoChanceGame ι) :
    ∃ σ : ∀ i, Strategy t i, IsBackwardInduction t σ ∧ IsSubgamePerfect t σ := by
  obtain ⟨σ, hσ⟩ := exists_isBackwardInduction t
  exact ⟨σ, hσ, hσ.isSubgamePerfect⟩

/-! ### Trees without chance nodes -/

-- A perfect-information game tree without chance nodes as a tree with chance nodes.
def ofPerfectInfoGame : PerfectInfoGame ι → PerfectInfoChanceGame ι
  | .leaf payoff => leaf payoff
  | .node j child => node j fun k => ofPerfectInfoGame (child k)

-- The tree profile of a pure profile of a tree without chance nodes.
def toProfile : {t : PerfectInfoGame ι} → (∀ i, Strategy (ofPerfectInfoGame t) i) →
    PerfectInfoGame.Profile t
  | .leaf payoff, _ => .leaf payoff
  | .node j child, σ => .node j child ((σ j).1 rfl) fun k => toProfile fun i => (σ i).2 k

-- The pure profile of a tree profile of a tree without chance nodes.
def ofProfile : {t : PerfectInfoGame ι} → PerfectInfoGame.Profile t →
    ∀ i, Strategy (ofPerfectInfoGame t) i
  | _, .leaf _ => fun _ => ()
  | _, .node _ _ a sub => fun i => (fun _ => a, fun k => ofProfile (sub k) i)

-- `ofProfile` is a right inverse of `toProfile`.
theorem toProfile_ofProfile {t : PerfectInfoGame ι} (τ : PerfectInfoGame.Profile t) :
    toProfile (ofProfile τ) = τ := by
  induction τ with
  | leaf payoff => rfl
  | node j child a sub ih =>
    change PerfectInfoGame.Profile.node j child a (fun k => toProfile (ofProfile (sub k))) = _
    simp only [ih]

-- `ofProfile` is a left inverse of `toProfile`.
theorem ofProfile_toProfile {t : PerfectInfoGame ι} (σ : ∀ i, Strategy (ofPerfectInfoGame t) i) :
    ofProfile (toProfile σ) = σ := by
  induction t with
  | leaf payoff => rfl
  | node j child ih =>
    funext i
    refine Prod.ext ?_ ?_
    · funext h
      subst h
      rfl
    · funext k
      exact congrFun (ih k fun i => (σ i).2 k) i

-- Pure profiles of a tree without chance nodes are its tree profiles.
def profileEquiv (t : PerfectInfoGame ι) :
    (∀ i, Strategy (ofPerfectInfoGame t) i) ≃ PerfectInfoGame.Profile t where
  toFun := toProfile
  invFun := ofProfile
  left_inv := ofProfile_toProfile
  right_inv := toProfile_ofProfile

-- Payoffs on a tree without chance nodes are the outcomes of the tree profile.
theorem outcome_ofPerfectInfoGame {t : PerfectInfoGame ι}
    (σ : ∀ i, Strategy (ofPerfectInfoGame t) i) :
    (ofPerfectInfoGame t).outcome σ = (toProfile σ).outcome := by
  induction t with
  | leaf payoff => rfl
  | node j child ih => exact ih _ _

-- Backward induction on a tree without chance nodes is that of the tree profile.
theorem isBackwardInduction_ofPerfectInfoGame_iff {t : PerfectInfoGame ι}
    (σ : ∀ i, Strategy (ofPerfectInfoGame t) i) :
    IsBackwardInduction (ofPerfectInfoGame t) σ ↔ (toProfile σ).IsBackwardInduction := by
  induction t with
  | leaf payoff => exact ⟨fun _ => .leaf payoff, fun _ => trivial⟩
  | node j child ih =>
    change ((∀ k, (ofPerfectInfoGame (child k)).outcome (fun i => (σ i).2 k) j ≤
        (ofPerfectInfoGame (child ((σ j).1 rfl))).outcome
          (fun i => (σ i).2 ((σ j).1 rfl)) j) ∧
        ∀ k, IsBackwardInduction (ofPerfectInfoGame (child k)) fun i => (σ i).2 k) ↔
      (PerfectInfoGame.Profile.node j child ((σ j).1 rfl)
        fun k => toProfile fun i => (σ i).2 k).IsBackwardInduction
    simp only [outcome_ofPerfectInfoGame, ih]
    constructor
    · rintro ⟨hopt, hsub⟩
      exact .node hopt hsub
    · intro h
      cases h with
      | node hopt hsub => exact ⟨hopt, hsub⟩

private theorem deviation_refl (j : ι) {t : PerfectInfoGame ι} (τ : PerfectInfoGame.Profile t) :
    PerfectInfoGame.Profile.Deviation j τ τ := by
  induction τ with
  | leaf payoff => exact .leaf payoff
  | node i child a sub ih =>
    by_cases h : i = j
    · subst h
      exact .self child a a sub sub ih
    · exact .other child h a sub sub ih

private theorem isBackwardInduction_of_isSubgamePerfect {t : PerfectInfoGame ι}
    {τ : PerfectInfoGame.Profile t} (h : τ.IsSubgamePerfect) : τ.IsBackwardInduction := by
  induction h with
  | leaf payoff => exact .leaf payoff
  | @node i n child a sub hnash hsub ih =>
    refine .node (fun k => ?_) ih
    exact hnash i (.node i child k sub) (.self child a k sub sub fun k => deviation_refl i (sub k))

-- On a tree without chance nodes, a pure profile is subgame perfect exactly when its tree profile,
-- which corresponds to it under the bijection `profileEquiv t`, satisfies
-- `PerfectInfoGame.Profile.IsSubgamePerfect`.
theorem isSubgamePerfect_ofPerfectInfoGame_iff [Fintype ι] [DecidableEq ι] {t : PerfectInfoGame ι}
    (σ : ∀ i, Strategy (ofPerfectInfoGame t) i) :
    IsSubgamePerfect (ofPerfectInfoGame t) σ ↔ (toProfile σ).IsSubgamePerfect := by
  rw [isSubgamePerfect_iff_isBackwardInduction, isBackwardInduction_ofPerfectInfoGame_iff]
  exact ⟨fun h => h.isSubgamePerfect, isBackwardInduction_of_isSubgamePerfect⟩

section NormalForm

variable [DecidableEq ι]

-- A player's pure strategy on a tree without chance nodes, as `PerfectInfoGame.Strategy` stores it.
def toStrategy : {t : PerfectInfoGame ι} → (i : ι) → Strategy (ofPerfectInfoGame t) i →
    PerfectInfoGame.Strategy.{u, 0} t i
  | .leaf _, _, _ => PUnit.unit
  | .node j _, i, s =>
    (if h : i = j then cast (ite_eq_left h).symm (s.1 h) else cast (ite_eq_right h).symm PUnit.unit,
      fun k => toStrategy i (s.2 k))

-- A player's pure strategy on a tree without chance nodes, from `PerfectInfoGame.Strategy`.
def ofStrategy : {t : PerfectInfoGame ι} → (i : ι) → PerfectInfoGame.Strategy.{u, 0} t i →
    Strategy (ofPerfectInfoGame t) i
  | .leaf _, _, _ => ()
  | .node _ _, i, s => (fun h => cast (ite_eq_left h) s.1, fun k => ofStrategy i (s.2 k))

-- `ofStrategy` is a left inverse of `toStrategy`.
theorem ofStrategy_toStrategy {t : PerfectInfoGame ι} (i : ι)
    (s : Strategy (ofPerfectInfoGame t) i) : ofStrategy i (toStrategy i s) = s := by
  induction t with
  | leaf payoff => rfl
  | node j child ih =>
    refine Prod.ext ?_ ?_
    · funext h
      change cast (ite_eq_left h) (if h' : i = j then cast (ite_eq_left h').symm (s.1 h')
        else cast (ite_eq_right h').symm PUnit.unit) = s.1 h
      rw [dite_eq_left h, cast_cast, cast_eq]
    · funext k
      exact ih k (s.2 k)

-- `ofStrategy` is a right inverse of `toStrategy`.
theorem toStrategy_ofStrategy {t : PerfectInfoGame ι} (i : ι)
    (s : PerfectInfoGame.Strategy.{u, 0} t i) : toStrategy i (ofStrategy i s) = s := by
  induction t with
  | leaf payoff => rfl
  | node j child ih =>
    rename_i n
    refine Prod.ext ?_ ?_
    · change (if h : i = j then cast (ite_eq_left h).symm (cast (ite_eq_left h) s.1)
        else cast (ite_eq_right h).symm PUnit.unit) = s.1
      by_cases h : i = j
      · rw [dite_eq_left h, cast_cast, cast_eq]
      · rw [dite_eq_right h]
        have : Subsingleton (if i = j then Fin (n + 1) else PUnit) := by
          rw [ite_eq_right h]
          infer_instance
        exact Subsingleton.elim _ _
    · funext k
      exact ih k (s.2 k)

-- Pure strategies of a tree without chance nodes are those of `PerfectInfoGame.Strategy`.
def strategyEquiv (t : PerfectInfoGame ι) (i : ι) :
    Strategy (ofPerfectInfoGame t) i ≃ PerfectInfoGame.Strategy.{u, 0} t i where
  toFun := toStrategy i
  invFun := ofStrategy i
  left_inv := ofStrategy_toStrategy i
  right_inv := toStrategy_ofStrategy i

-- Assembling the converted strategies gives the tree profile.
theorem assemble_toStrategy {t : PerfectInfoGame ι} (σ : ∀ i, Strategy (ofPerfectInfoGame t) i) :
    PerfectInfoGame.assemble (fun i => toStrategy i (σ i)) = toProfile σ := by
  induction t with
  | leaf payoff => rfl
  | node j child ih =>
    change PerfectInfoGame.Profile.node j child
        (Eq.mp (ite_eq_left rfl) (if h : j = j then cast (ite_eq_left h).symm ((σ j).1 h)
          else cast (ite_eq_right h).symm PUnit.unit))
        (fun k => PerfectInfoGame.assemble (fun i => toStrategy i ((σ i).2 k))) =
      PerfectInfoGame.Profile.node j child ((σ j).1 rfl) fun k => toProfile fun i => (σ i).2 k
    rw [dite_eq_left rfl]
    congr 1
    · exact cast_cast _ _ _ |>.trans (cast_eq _ _)
    · funext k
      exact ih k _

-- The induced normal form pays what the strategic form pays.
theorem inducedGame_payoff_toStrategy {t : PerfectInfoGame ι}
    (σ : ∀ i, Strategy (ofPerfectInfoGame t) i) (i : ι) :
    (PerfectInfoGame.inducedGame t).payoff i (fun p => toStrategy p (σ p)) =
      (strategicForm (ofPerfectInfoGame t)).payoff i σ := by
  change (PerfectInfoGame.assemble (fun p => toStrategy p (σ p))).outcome i =
    (ofPerfectInfoGame t).outcome σ i
  rw [assemble_toStrategy, outcome_ofPerfectInfoGame]

-- Nash equilibria of the strategic form are those of the induced normal form.
theorem isNash_strategicForm_ofPerfectInfoGame_iff {t : PerfectInfoGame ι}
    (σ : ∀ i, Strategy (ofPerfectInfoGame t) i) :
    (strategicForm (ofPerfectInfoGame t)).IsNash σ ↔
      (PerfectInfoGame.inducedGame t).IsNash (fun i => strategyEquiv t i (σ i)) := by
  simp only [StrategicGame.isNash_iff_update_le]
  have key : ∀ (i : ι) (s : Strategy (ofPerfectInfoGame t) i),
      (fun p => strategyEquiv t p (Function.update σ i s p)) =
        Function.update (fun p => strategyEquiv t p (σ p)) i (strategyEquiv t i s) := by
    intro i s
    funext p
    exact Function.apply_update (fun p => strategyEquiv t p) σ i s p
  constructor
  · intro h i s'
    obtain ⟨s, rfl⟩ := (strategyEquiv t i).surjective s'
    have := h i s
    rw [← key]
    simpa only [strategyEquiv, Equiv.coe_fn_mk, inducedGame_payoff_toStrategy] using this
  · intro h i s
    have := h i (strategyEquiv t i s)
    rw [← key] at this
    simpa only [strategyEquiv, Equiv.coe_fn_mk, inducedGame_payoff_toStrategy] using this

end NormalForm

end PerfectInfoChanceGame

namespace PerfectInfoGame.Profile

variable {ι : Type u}

/-- **One-shot deviation principle for finite perfect-information games.** A pure profile of a
finite perfect-information game tree without chance nodes is a subgame-perfect equilibrium if
and only if at every decision node the prescribed action maximizes the mover's payoff among all
actions there, assuming the profile is followed in every subtree below. Finiteness is encoded in
the tree type `PerfectInfoGame` (finite depth, `Fin (n + 1)` actions per node); no hypotheses on
the player type are needed.

Sources: M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Lemma 98.2;
M. J. Osborne, *An Introduction to Game Theory*, Oxford University Press, 2004, §5.5,
Proposition 172.1. For two-player background only, see B. von Stengel, "Equilibrium Computation
for Two-Player Games in Strategic and Extensive Form", in *Algorithmic Game Theory*, Cambridge
University Press, 2007. -/
theorem isSubgamePerfect_iff_isBackwardInduction {t : PerfectInfoGame ι} (τ : Profile t) :
    τ.IsSubgamePerfect ↔ τ.IsBackwardInduction :=
  ⟨PerfectInfoChanceGame.isBackwardInduction_of_isSubgamePerfect, fun h => h.isSubgamePerfect⟩

end PerfectInfoGame.Profile

end MathlibExt.GameTheory
