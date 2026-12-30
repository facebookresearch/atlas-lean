/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.UtilityGame
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-!
# The closed-neighborhood location game: the factor 2 for monotone valid utility games is tight

In a monotone valid utility game every pure Nash equilibrium has at least half the greatest social
value. Can the factor $2$ be improved? It cannot, as a location game on a graph shows.

On a nonempty finite simple graph, each of finitely many players selects a vertex. A vertex $x$ is
near $v$ when $x = v$ or $x$ is adjacent to $v$, so the vertices near $v$ form its closed
neighborhood $N[v]$ (`IsNear`). Each vertex $v$ splits one unit equally among the players located in
$N[v]$ (`nearCount`, `share`), and the social value of a set $X$ of chosen vertices is the number of
vertices $v$ with some element of $X$ in $N[v]$ (`coverValue`). This is a utility game (`game`).

* `isMonotone`: the game is monotone: choosing more vertices never lowers the social value.
* `isValid`: the game is a valid utility game: the social value has diminishing returns, the
  payoffs add up to at most the social value, and each player receives at least its marginal
  contribution.
* `starGraph`, `atHub`, `spread`, `isNash_atHub`, `profileValue_atHub`, `profileValue_spread`:
  on the star with a hub and $m$ leaves, together with $m$ vertices without neighbors, the
  $m + 1$ players all at the hub form a pure Nash equilibrium of social value $m + 1$, while one
  player at the hub and the others on the $m$ vertices without neighbors reach $2m + 1$.
* `exists_two_sub_mul_lt`: for every $\varepsilon > 0$ some such game has a pure Nash
  equilibrium $s$ of positive social value and a profile $o$ with
  $(2 - \varepsilon) V(s) < V(o)$. Since these games are monotone and valid, the factor $2$
  cannot be improved.

**Reading.** With $9$ leaves and $10$ players, the players crowded at the hub cover $10$
vertices, while spreading them covers $19$.
-/

@[expose] public section

namespace Cslib.GameTheory.NeighborhoodLocation

open Finset MathlibExt.GameTheory

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Closed neighborhoods.** On a simple graph, a vertex $x$ is near the vertex $v$ when $x = v$ or
$x$ is adjacent to $v$: the vertices near $v$ form its closed neighborhood $N[v]$.

Source: introduced here, as notation. -/
def IsNear (v x : V) : Prop := x = v ∨ G.Adj v x

/-- **Nearness is decidable** on a graph with decidable equality of vertices and decidable
adjacency.

Source: introduced here, as notation. -/
instance instDecidableIsNear (v x : V) : Decidable (IsNear G v x) := by
  unfold IsNear
  infer_instance

/-- **The players near a vertex.** For a choice of vertices $s$ by the players, the number of
players whose vertex lies in the closed neighborhood of $v$.

Source: introduced here, as notation. -/
def nearCount (s : ι → V) (v : V) : ℕ := (univ.filter fun j => IsNear G v (s j)).card

/-- **Payoffs of the location game.** The payoff of player $i$ is $\sum_v 1/n_v$, the sum over the
vertices $v$ with $s_i \in N[v]$, where $n_v$ is the number of players in $N[v]$: each vertex splits
one unit equally among the players near it. Vertices near no player contribute nothing.

Source: in substance, É. Tardos and T. Wexler, Network formation games and the potential function
method, in Algorithmic Game Theory, Cambridge University Press (2007). -/
noncomputable def share (s : ι → V) (i : ι) : ℝ :=
  ∑ v, if IsNear G v (s i) then 1 / (nearCount G s v : ℝ) else 0

/-- **Social value of the location game.** For a finite set $X$ of vertices, the number of vertices
$v$ with some element of $X$ in the closed neighborhood $N[v]$.

Source: in substance, É. Tardos and T. Wexler, Network formation games and the potential function
method, in Algorithmic Game Theory, Cambridge University Press (2007). -/
def coverValue (X : Finset V) : ℝ := (univ.filter fun v => ∃ x ∈ X, IsNear G v x).card

/-- **The closed-neighborhood location game.** On a finite simple graph with at least one vertex,
the utility game in which every player may select any vertex, the payoffs are the shares of the
vertices near the players, and the social value is the number of vertices near a chosen vertex.

Source: in substance, É. Tardos and T. Wexler, Network formation games and the potential function
method, in Algorithmic Game Theory, Cambridge University Press (2007). -/
noncomputable def game [Nonempty V] : UtilityGame ι V where
  actions _ := univ
  toStrategicGame :=
    { payoff := fun i s => share G (fun j => (s j).val) i
      strategy_nonempty := fun _ => ⟨⟨Nonempty.some ‹_›, mem_univ _⟩⟩ }
  socialValue := coverValue G

omit [Fintype ι] [DecidableEq ι] in
-- The value of a set of chosen elements is the number of vertices near one of them.
private theorem coverValue_eq_sum (X : Finset V) :
    coverValue G X = ∑ v, if ∃ x ∈ X, IsNear G v x then (1 : ℝ) else 0 := by
  rw [coverValue, Finset.natCast_card_filter]

omit [Fintype V] [DecidableEq ι] in
-- A player near `v` is counted at `v`.
private theorem nearCount_pos {s : ι → V} {v : V} {i : ι} (h : IsNear G v (s i)) :
    0 < nearCount G s v :=
  Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨mem_univ _, h⟩⟩

omit [Fintype ι] [DecidableEq ι] in
-- The value of the image of a finite set under an injective map is a coverage function.
private theorem coverValue_map_eq {B : Type*} (φ : B ↪ V) :
    (fun S : Finset B => coverValue G (S.map φ)) =
      Cslib.Algorithms.Lean.MaxNTimesCoverage.nCoverage (fun _ : V => (1 : ℝ))
        (fun j v => if IsNear G v (φ j) then 1 else 0) 1 := by
  funext S
  simp only [coverValue_eq_sum, Cslib.Algorithms.Lean.MaxNTimesCoverage.nCoverage,
    Cslib.Algorithms.Lean.MaxNTimesCoverage.coverCount]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  apply propext
  rw [Finset.sum_boole, Nat.cast_id, Finset.one_le_card]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨j, hj, hx⟩
  · rintro ⟨j, hj, hx⟩
    exact ⟨φ j, ⟨j, hj, rfl⟩, hx⟩

omit [Fintype ι] [DecidableEq ι] in
-- The value of the images of finite sets under an injective map has diminishing returns.
private theorem isSubmodular_coverValue_map {B : Type*} [DecidableEq B] (φ : B ↪ V) :
    Cslib.Algorithms.Lean.MaxNTimesCoverage.IsSubmodular fun S : Finset B =>
      coverValue G (S.map φ) := by
  rw [coverValue_map_eq]
  exact Cslib.Algorithms.Lean.MaxNTimesCoverage.isSubmodular_nCoverage_one
    (fun _ => zero_le_one) _

variable [Nonempty V]

omit [DecidableEq ι] in
open Cslib.Algorithms.Lean.MaxNTimesCoverage in
/-- **The closed-neighborhood location game on a nonempty finite simple graph is monotone.** Adding
chosen vertices never lowers the number of vertices near a chosen vertex.

Source: in substance, É. Tardos and T. Wexler, Network formation games and the potential function
method, in Algorithmic Game Theory, Cambridge University Press (2007). -/
theorem isMonotone : (game G (ι := ι)).IsMonotone := fun S T h => by
  change coverValue G (S.map _) ≤ coverValue G (T.map _)
  exact (congrFun (coverValue_map_eq G _) S).trans_le
    ((nCoverage_mono (fun _ => zero_le_one) _ 1 h).trans_eq
      (congrFun (coverValue_map_eq G _) T).symm)

/-- **The closed-neighborhood location game on a nonempty finite simple graph with finitely many
players is a valid utility game.** Its social value has diminishing returns on the finite sets of
vertices, at every profile the payoffs add up to at most the social value, and each player receives
at least its marginal contribution, the social value minus that of the vertices chosen by the other
players.

Source: in substance, É. Tardos and T. Wexler, Network formation games and the potential function
method, in Algorithmic Game Theory, Cambridge University Press (2007). -/
theorem isValid : (game G (ι := ι)).IsValid where
  submodular := isSubmodular_coverValue_map G ⟨Subtype.val, Subtype.val_injective⟩
  sum_payoff_le := by
    intro s
    apply le_of_eq
    change ∑ i, share G (fun j => (s j).val) i = coverValue G (univ.image fun i => (s i).val)
    rw [coverValue_eq_sum]
    simp only [share]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (nearCount G (fun j => (s j).val) v : ℝ) * _ = _
    by_cases hv : ∃ x ∈ univ.image fun i => (s i).val, IsNear G v x
    · obtain ⟨x, hx, hnear⟩ := hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      have hpos := nearCount_pos G (s := fun j => (s j).val) hnear
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨_, hx, hnear⟩)]
      field_simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
      have : nearCount G (fun j => (s j).val) v = 0 := by
        rw [nearCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun j _ hj => hv ⟨_, Finset.mem_image_of_mem _ (mem_univ j), hj⟩
      rw [this]
      simp
  marginal_le_payoff := by
    intro s i
    change coverValue G (univ.image fun j => (s j).val) -
      coverValue G ((univ.erase i).image fun j => (s j).val) ≤ share G (fun j => (s j).val) i
    -- the vertices near the choice of `i` and near no other choice
    let U := univ.filter fun v => IsNear G v (s i).val ∧ ∀ j ≠ i, ¬IsNear G v (s j).val
    have hU : (U.card : ℝ) ≤ share G (fun j => (s j).val) i := by
      rw [share, Finset.natCast_card_filter]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : IsNear G v (s i).val ∧ ∀ j ≠ i, ¬IsNear G v (s j).val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hv), ite_eq_left_of_eq_true _ _ (eq_true hv.1)]
        have : nearCount G (fun j => (s j).val) v = 1 := by
          rw [nearCount, Finset.card_eq_one]
          refine ⟨i, Finset.ext fun j => ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj => by_contra fun hji => hv.2 j hji hj, fun h => h ▸ hv.1⟩
        rw [this]
        simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
        split_ifs <;> positivity
    have key : ∀ A B : Finset V, A ⊆ B ∪ U → (A.card : ℝ) - B.card ≤
        share G (fun j => (s j).val) i := fun A B h => by
      have h' : (A.card : ℝ) ≤ B.card + U.card := by
        exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)
      linarith
    refine key _ _ fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_union, Finset.mem_erase, and_true, U] at hv ⊢
    obtain ⟨x, ⟨j, rfl⟩, hj⟩ := hv
    by_cases hji : j = i
    · subst hji
      by_cases hother : ∃ k ≠ j, IsNear G v (s k).val
      · obtain ⟨k, hk, hkn⟩ := hother
        exact Or.inl ⟨_, ⟨k, hk, rfl⟩, hkn⟩
      · push Not at hother
        exact Or.inr ⟨hj, hother⟩
    · exact Or.inl ⟨_, ⟨j, hji, rfl⟩, hj⟩

omit [Nonempty V] in
-- The payoff of a player at `a` when every other player is at `h`.
private theorem share_update_const (h a : V) (i : ι) :
    share G (Function.update (fun _ => h) i a) i =
      ∑ v, if IsNear G v a then
        1 / (((Fintype.card ι - 1 : ℕ) : ℝ) * (if IsNear G v h then 1 else 0) + 1) else 0 := by
  unfold share
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Function.update_self]
  by_cases hva : IsNear G v a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hva), ite_eq_left_of_eq_true _ _ (eq_true hva)]
    congr 1
    have hcount : nearCount G (Function.update (fun _ => h) i a) v =
        1 + (Fintype.card ι - 1) * (if IsNear G v h then 1 else 0) := by
      rw [nearCount, Finset.card_filter, ← Finset.add_sum_erase _ _ (mem_univ i),
        Function.update_self, ite_eq_left_of_eq_true _ _ (eq_true hva)]
      congr 1
      rw [Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], Finset.sum_const,
        Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, smul_eq_mul]
    rw [hcount]
    push_cast
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hva), ite_eq_right_of_eq_false _ _ (eq_false hva)]

omit [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty V] in
-- Payoffs of a profile of subtypes are those of the underlying choices.
private theorem val_update {T : ι → Finset V} {s : ∀ i, {a : V // a ∈ T i}} (i : ι)
    (a : {a : V // a ∈ T i}) :
    (fun j => (Function.update s i a j).val) = Function.update (fun j => (s j).val) i a.val := by
  exact funext (Function.apply_update (α := fun j => {x : V // x ∈ T j})
    (β := fun _ => V) (fun _ => Subtype.val) s i a)

/-! ### A star with lone vertices -/

/-- **Vertices of the star with lone vertices.** For $m \ge 0$, a hub, $m$ leaves and $m$ lone
vertices.

Source: introduced here, as notation. -/
abbrev StarVertex (m : ℕ) := Option (Fin m) ⊕ Fin m

/-- **Adjacency of the star with lone vertices.** The hub is adjacent to each leaf, and there are no
other edges.

Source: introduced here, as notation. -/
def starAdj (m : ℕ) : StarVertex m → StarVertex m → Bool
  | .inl none, .inl (some _) => true
  | .inl (some _), .inl none => true
  | _, _ => false

/-- **The star with lone vertices.** For $m \ge 0$, the simple graph on a hub, $m$ leaves and $m$
lone vertices whose edges join the hub to each leaf.

Source: derived here. -/
def starGraph (m : ℕ) : SimpleGraph (StarVertex m) where
  Adj x y := starAdj m x y = true
  symm := ⟨fun x y h => by
    rcases x with (_ | _) | _ <;> rcases y with (_ | _) | _ <;> simp_all [starAdj]⟩
  loopless := ⟨fun x h => by
    rcases x with (_ | _) | _ <;> simp_all [starAdj]⟩

/-- **Adjacency is decidable in the star graph** with $m$ leaves and $m$ vertices without neighbors.

Source: introduced here, as notation. -/
instance instDecidableRelStarGraphAdj (m : ℕ) : DecidableRel (starGraph m).Adj := fun x y =>
  decidable_of_iff (starAdj m x y = true) Iff.rfl

/-- **All players at the hub.** In the location game on the star with $m$ leaves and $m$ lone
vertices, with $m + 1$ players, the profile in which every player selects the hub.

Source: derived here. -/
def atHub (m : ℕ) : (game (starGraph m) (ι := Fin (m + 1))).Profile :=
  fun _ => ⟨.inl none, mem_univ _⟩

/-- **The spread profile.** In the location game on the star with $m$ leaves and $m$ lone vertices,
with $m + 1$ players, player $0$ selects the hub and player $k + 1$ selects the $k$-th lone vertex.

Source: derived here. -/
def spread (m : ℕ) : (game (starGraph m) (ι := Fin (m + 1))).Profile :=
  fun i => Fin.cases (motive := fun _ => {a : StarVertex m // a ∈ (univ : Finset _)})
    ⟨.inl none, mem_univ _⟩ (fun k => ⟨.inr k, mem_univ _⟩) i

-- Nearness in the star.
private theorem isNear_star (m : ℕ) (v x : StarVertex m) :
    IsNear (starGraph m) v x ↔ x = v ∨ starAdj m v x = true := Iff.rfl

-- The payoff of a deviation from the hub, other players staying at the hub.
private theorem share_deviation (m : ℕ) (i : Fin (m + 1)) (a : StarVertex m) :
    share (starGraph m) (Function.update (fun _ => (.inl none : StarVertex m)) i a) i ≤ 1 := by
  rw [share_update_const, Fintype.card_fin, Nat.add_sub_cancel]
  rcases a with (_ | k) | z
  · simp only [Fintype.sum_sum_type, Fintype.sum_option, isNear_star, starAdj]
    simp
    field_simp
    exact le_of_eq (by ring)
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ k).elim0
    simp only [Fintype.sum_sum_type, Fintype.sum_option, isNear_star, starAdj]
    simp only [Sum.inl.injEq, reduceCtorEq, or_true, ↓reduceIte, Bool.false_eq_true, or_false,
      mul_one, one_div, Option.some.injEq, sum_ite_eq, mem_univ, or_self, sum_const_zero, add_zero,
      ge_iff_le]
    rw [← two_mul, ← div_eq_mul_inv, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · simp only [Fintype.sum_sum_type, Fintype.sum_option, isNear_star, starAdj]
    simp

/-- **For $m \ge 0$, in the location game on the star with $m$ leaves and $m$ lone vertices with
$m + 1$ players, all players at the hub form a pure Nash equilibrium.** Each player then receives
$1$; a player who moves to a leaf receives $2/(m + 1)$, and one who moves to a lone vertex receives
$1$.

Source: derived here. -/
theorem isNash_atHub (m : ℕ) :
    (game (starGraph m) (ι := Fin (m + 1))).toStrategicGame.IsNash (atHub m) := by
  rw [StrategicGame.isNash_iff_update_le]
  intro i a
  change share (starGraph m) (fun j => (Function.update (atHub m) i a j).val) i ≤
    share (starGraph m) (fun j => (atHub m j).val) i
  rw [val_update]
  have hconst : (fun j => (atHub m j).val) =
      Function.update (fun _ => (.inl none : StarVertex m)) i (.inl none) := by
    funext j
    simp [atHub]
  have hhub : share (starGraph m) (fun j => (atHub m j).val) i = 1 := by
    rw [hconst, share_update_const, Fintype.card_fin, Nat.add_sub_cancel]
    simp only [Fintype.sum_sum_type, Fintype.sum_option, isNear_star, starAdj]
    simp
    field_simp
    ring
  rw [hhub]
  exact share_deviation m i a.val

/-- **For $m \ge 0$, in the location game on the star with $m$ leaves and $m$ lone vertices with
$m + 1$ players, the social value of all players at the hub is $m + 1$.**

Source: derived here. -/
theorem profileValue_atHub (m : ℕ) :
    (game (starGraph m) (ι := Fin (m + 1))).profileValue (atHub m) = m + 1 := by
  change coverValue (starGraph m) (univ.image fun i => (atHub m i).val) = m + 1
  rw [coverValue_eq_sum]
  simp only [atHub, Finset.image_const Finset.univ_nonempty, Finset.mem_singleton,
    exists_eq_left, Fintype.sum_sum_type, Fintype.sum_option, isNear_star, starAdj]
  simp
  ring

/-- **For $m \ge 0$, in the location game on the star with $m$ leaves and $m$ lone vertices with
$m + 1$ players, the social value of the spread profile is $2m + 1$.** Every vertex is then near a
chosen vertex.

Source: derived here. -/
theorem profileValue_spread (m : ℕ) :
    (game (starGraph m) (ι := Fin (m + 1))).profileValue (spread m) = 2 * m + 1 := by
  change coverValue (starGraph m) (univ.image fun i => (spread m i).val) = 2 * m + 1
  have hall : ∀ v : StarVertex m, ∃ x ∈ univ.image fun i => (spread m i).val,
      IsNear (starGraph m) v x := by
    rintro ((_ | k) | z)
    · exact ⟨.inl none, Finset.mem_image.2 ⟨0, mem_univ _, rfl⟩, Or.inl rfl⟩
    · exact ⟨.inl none, Finset.mem_image.2 ⟨0, mem_univ _, rfl⟩, Or.inr rfl⟩
    · exact ⟨.inr z, Finset.mem_image.2 ⟨z.succ, mem_univ _, rfl⟩, Or.inl rfl⟩
  rw [coverValue, Finset.filter_true_of_mem fun v _ => hall v, Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
  push_cast
  ring

/-- **The factor $2$ for monotone valid utility games cannot be improved: for every
$\varepsilon > 0$ there is a closed-neighborhood location game with finitely many players on a
finite nonempty simple graph, a pure Nash equilibrium $s$ and a profile $o$ with $V(s) > 0$ and
$(2 - \varepsilon) V(s) < V(o)$.** The game is that of the star with $m$ leaves and $m$ lone
vertices with $m + 1$ players, for $m > 1/\varepsilon$; $s$ puts all players at the hub and $o$ is
the spread profile. The game is monotone and valid.

Source: in substance, É. Tardos and T. Wexler, Network formation games and the potential function
method, in Algorithmic Game Theory, Cambridge University Press (2007); the graph is derived here. -/
theorem exists_two_sub_mul_lt {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ,
    (game (starGraph m) (ι := Fin (m + 1))).toStrategicGame.IsNash (atHub m) ∧
      0 < (game (starGraph m) (ι := Fin (m + 1))).profileValue (atHub m) ∧
      (2 - ε) * (game (starGraph m) (ι := Fin (m + 1))).profileValue (atHub m) <
        (game (starGraph m) (ι := Fin (m + 1))).profileValue (spread m) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨m, isNash_atHub m, ?_, ?_⟩
  · rw [profileValue_atHub]
    positivity
  · rw [profileValue_atHub, profileValue_spread]
    have : 1 < ε * m := by
      rwa [div_lt_iff₀ hε, mul_comm] at hm
    nlinarith

end Cslib.GameTheory.NeighborhoodLocation
