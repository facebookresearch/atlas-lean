/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.IterativeDeepening
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Sym.Card
import MathlibExt.InformationTheory.MethodOfTypes
import MathlibExt.Probability.Distributions.MultinomialFactorialMoment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Searching with a table of positions when moves commute

A search tree has one node per order of the moves. When the order of the moves does not matter,
how much does a search gain that remembers the positions it has already seen?

There are $K$ moves, the move $a$ acting on positions by a map $f_a$; the counting results assume
that the maps commute pairwise, while the description of the levels holds for any maps. A word $w =
(w_1, \dots, w_H)$ of moves leads from a start $s$ to the position $s \cdot w = f_{w_H}(\cdots
f_{w_1}(s) \cdots)$. A search level by level with a table keeps every position of a level once:
$L_0 = \{s\}$ and $L_{h+1} = \{f_a(x) : x \in L_h,\ a \in I\}$, where $I$ is the set of moves.

* `positionAfter`: the position after a word of moves.
* `positions`: the set of the positions after the words of exactly $H$ moves.
* `level`: the levels of a search level by level with a table of positions.
* `movesProblem`: the deterministic search problem whose actions at every position are the moves.
* `stonePositions`: the sets of places of two players after an order of stones on a board.
* `position_depends_on_counts`: when the moves commute pairwise, the position after a word depends
  only on how often each move occurs in it.
* `card_positions_le`: when the $K$ moves commute pairwise, at most $\binom{H + K - 1}{H}$
  positions are reached by the $K^H$ words of exactly $H$ moves, at most $\binom{H + K}{K}$ by the
  words of at most $H$ moves, and $\binom{H + K - 1}{H} \le (H + 1)^{K - 1}$ for $K \ge 1$.
* `card_positions_counts`: when the position is the vector of the numbers of moves, both bounds
  are equalities.
* `level_search`: the level $L_h$ is the set of the positions after exactly $h$ moves and the set
  of the end states of the plans with $h$ actions, so every function of the final position takes
  the same values on $L_H$ as on the words of $H$ moves; when the $K$ moves commute pairwise,
  building the levels $L_1, \dots, L_H$ applies a move at most $K \binom{H + K - 1}{K}$ times.
* `stones_in_turn`: when two players put stones in turn on $b$ places, each place at most once,
  each position after $d$ moves comes from exactly $\lceil d/2 \rceil!\,\lfloor d/2 \rfloor!$ of the
  $b(b-1)\cdots(b-d+1)$ orders, and there are
  $\binom{b}{\lceil d/2 \rceil}\binom{b - \lceil d/2 \rceil}{\lfloor d/2 \rfloor}$ positions.

**Reading.** When the $K \ge 1$ moves commute, a table of positions turns the $K^H$ nodes of depth
$H$ of the tree into at most $(H + 1)^{K - 1}$ positions, a polynomial in $H$ for a fixed number of
moves: for $K = 2$ and $H = 20$ the last level has at most $21$ positions, against $2^{20} =
1048576$ words of $20$ moves, and building the levels applies a move at most $420$ times, with
equality when the position is the vector of the numbers of moves, as the tests check. On a board
with $9$ places, each of the $756$ positions after $4$ moves comes from exactly $4$ orders.

Nothing is claimed for moves that commute only in some positions, for the cost of the table, for
pruning, or on which of these positions a given game allows, for instance when it stops after a win.

## References

* Csiszár, "The method of types", IEEE Trans. Inform. Theory 44 (1998), Lemma II.1 (not read;
  unverified), for the number of types
-/

@[expose] public section

namespace Cslib.Planning.CommutingMoves

open Finset
open Cslib.Planning.DeterministicSearch
open scoped Nat

variable {ι α : Type*}

/-- **Position after a word of moves.** Let each move $a$ of a set $I$ act on a set $X$ of positions
by a map $f_a : X \to X$, and let $s \in X$ be a start. The position after a word
$w = (w_1, \dots, w_H)$ of moves is

$$s \cdot w = f_{w_H}(\cdots f_{w_2}(f_{w_1}(s)) \cdots),$$

the moves being applied in the order of the word; the empty word leaves $s$.

Source: introduced here. -/
def positionAfter (f : ι → α → α) (s : α) {H : ℕ} (w : Fin H → ι) : α :=
  (List.ofFn w).foldl (fun x a => f a x) s

/-- **Positions after exactly $H$ moves.** Let each move $a$ of a finite set $I$ of $K$ moves act on
a set $X$ of positions by a map $f_a : X \to X$, and let $s \in X$ be a start. The set $P_H$ of the
positions after exactly $H$ moves is the set of the positions $f_{w_H}(\cdots f_{w_1}(s) \cdots)$
for the $K^H$ words $w = (w_1, \dots, w_H)$ of $H$ moves; $P_0 = \{s\}$.

Source: introduced here. -/
def positions [Fintype ι] [DecidableEq α] (f : ι → α → α) (s : α) (H : ℕ) : Finset α :=
  univ.image fun w : Fin H → ι => positionAfter f s w

/-- **Levels of a search with a table of positions.** Let each move $a$ of a finite set $I$ of moves
act on a set $X$ of positions by a map $f_a : X \to X$, and let $s \in X$ be a start. The levels are
$L_0 = \{s\}$ and

$$L_{h+1} = \{f_a(x) : x \in L_h,\ a \in I\},$$

each position of a level being kept once.

Source: introduced here. -/
def level [Fintype ι] [DecidableEq α] (f : ι → α → α) (s : α) : ℕ → Finset α
  | 0 => {s}
  | h + 1 => (level f s h).biUnion fun x => univ.image fun a => f a x

/-- **Search problem of the moves.** Let each move $a$ of a set $I$ act on a set $X$ of positions by
a map $f_a : X \to X$, and let $s \in X$. The search problem of the moves has the initial state $s$;
at every position $x$ its actions are the moves $a \in I$, the successor of $x$ by $a$ is $f_a(x)$
and every step costs $1$; every position is a goal.

Source: introduced here. -/
def movesProblem (f : ι → α → α) (s : α) : Problem α where
  initial := s
  Action := fun _ => ι
  step x a := f a x
  goal := fun _ => True
  goalDecidable := fun _ => instDecidableTrue
  stepCost := fun _ _ => 1

/-- **Position after an order of stones.** Two players put stones in turn on the places
$0, \dots, b - 1$, each place at most once, the first player at the times $0, 2, 4, \dots$ and the
second at the times $1, 3, 5, \dots$. An order of $d$ moves is an injective map $e$ from the times
$0, \dots, d - 1$ to the places. Its position is the pair $(A, B)$ of the set
$A = \{e(t) : t \text{ even}\}$ of the places of the first player and the set
$B = \{e(t) : t \text{ odd}\}$ of the places of the second.

Source: introduced here. -/
def stonePositions {b d : ℕ} (e : Fin d ↪ Fin b) : Finset (Fin b) × Finset (Fin b) :=
  ((univ.filter fun t : Fin d => t.val % 2 = 0).map e,
    (univ.filter fun t : Fin d => t.val % 2 = 1).map e)

/-! ### Positions after a word -/

-- The empty word leaves the start.
private theorem positionAfter_zero (f : ι → α → α) (s : α) (w : Fin 0 → ι) :
    positionAfter f s w = s := by
  simp [positionAfter]

-- The last move of a word is applied last.
private theorem positionAfter_succ (f : ι → α → α) (s : α) {H : ℕ} (w : Fin (H + 1) → ι) :
    positionAfter f s w = f (w (Fin.last H)) (positionAfter f s fun i => w i.castSucc) := by
  unfold positionAfter
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl

-- The first move of a word is applied first.
private theorem positionAfter_cons (f : ι → α → α) (s : α) {H : ℕ} (w : Fin (H + 1) → ι) :
    positionAfter f s w = positionAfter f (f (w 0) s) fun i => w i.succ := by
  simp [positionAfter, List.ofFn_succ]

-- The number of occurrences of a move in a word is its count in the list of the word.
private theorem count_ofFn [DecidableEq ι] {H : ℕ} (w : Fin H → ι) (a : ι) :
    (List.ofFn w).count a = #{i | w i = a} := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.card_filter_univ_succ]
    by_cases h : w 0 = a
    · simp [h]
    · simp [h]

/-! ### The order of commuting moves does not matter -/

/-- **When moves act on a set by maps that commute pairwise, two words of moves in which every move
occurs the same number of times lead from a start to the same position.** Let each move $a$ of a set
$I$ act on a set $X$ of positions by a map $f_a : X \to X$, with $f_a(f_b(x)) = f_b(f_a(x))$ for all
moves $a, b$ and positions $x$, and let $s \in X$. For a word $w = (w_1, \dots, w_H)$ of moves let
$s \cdot w = f_{w_H}(\cdots f_{w_1}(s) \cdots)$. If two words $w$ and $w'$ of $H$ moves satisfy

$$|\{i : w_i = a\}| = |\{i : w'_i = a\}| \quad \text{for every move } a,$$

then $s \cdot w = s \cdot w'$.

Source: derived here. -/
theorem position_depends_on_counts [DecidableEq ι] {f : ι → α → α}
    (hf : ∀ a b, Function.Commute (f a) (f b)) (s : α) {H : ℕ} (w w' : Fin H → ι)
    (hw : ∀ a, #{j | w j = a} = #{j | w' j = a}) :
    positionAfter f s w = positionAfter f s w' := by
  have hperm : (List.ofFn w).Perm (List.ofFn w') := by
    rw [List.perm_iff_count]
    intro a
    rw [count_ofFn, count_ofFn, hw]
  have : RightCommutative fun (x : α) (a : ι) => f a x := ⟨fun x a b => hf b a x⟩
  exact hperm.foldl_eq s

/-! ### Counting the positions -/

open MathlibExt.InformationTheory.MethodOfTypes in
-- The number of occurrences of a move in a word is its count in the type of the word.
private theorem card_filter_eq_count_seqType [DecidableEq ι] {H : ℕ}
    (w : Fin H → ι) (a : ι) : #{i | w i = a} = ((seqType w : Multiset ι)).count a := by
  rw [count_seqType, Fintype.card_subtype]

open MathlibExt.InformationTheory.MethodOfTypes in
-- With commuting moves, the position after a word is a function of the type of the word.
private theorem exists_eq_comp_seqType {f : ι → α → α}
    (hf : ∀ a b, Function.Commute (f a) (f b)) (s : α) (H : ℕ) :
    ∃ g : Sym ι H → α, ∀ w : Fin H → ι, positionAfter f s w = g (seqType w) := by
  let : DecidableEq ι := Classical.decEq ι
  choose v hv using fun m : Sym ι H => exists_seqType_eq m
  refine ⟨fun m => positionAfter f s (v m), fun w => ?_⟩
  refine position_depends_on_counts hf s w (v (seqType w)) fun a => ?_
  rw [card_filter_eq_count_seqType, card_filter_eq_count_seqType, hv]

-- Positions after exactly `H` commuting moves are at most as many as the types of words.
private theorem card_positions_le_card_sym [Fintype ι] [DecidableEq α]
    {f : ι → α → α} (hf : ∀ a b, Function.Commute (f a) (f b)) (s : α) (H : ℕ) :
    (positions f s H).card ≤ (H + Fintype.card ι - 1).choose H := by
  classical
  obtain ⟨g, hg⟩ := exists_eq_comp_seqType hf s H
  have hsub : positions f s H ⊆ (univ : Finset (Sym ι H)).image g := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := mem_image.1 hx
    exact mem_image.2 ⟨_, mem_univ _, (hg w).symm⟩
  calc (positions f s H).card ≤ ((univ : Finset (Sym ι H)).image g).card := card_le_card hsub
    _ ≤ (univ : Finset (Sym ι H)).card := card_image_le
    _ = (H + Fintype.card ι - 1).choose H := by
        rw [card_univ, Sym.card_sym_eq_choose, add_comm (Fintype.card ι)]

-- Hockey stick: `∑_{h < H} C(h + k, k) = C(H + k, k + 1)`.
private theorem sum_range_choose_add (k H : ℕ) :
    ∑ h ∈ range H, (h + k).choose k = (H + k).choose (k + 1) := by
  rcases H with _ | H
  · simp
  · rw [Nat.sum_range_add_choose, show H + 1 + k = H + k + 1 by ring]

-- The sum of the bounds over the levels `0, …, H`: `∑_{h ≤ H} C(h + K - 1, h) = C(H + K, K)`.
private theorem sum_range_succ_choose (K H : ℕ) :
    ∑ h ∈ range (H + 1), (h + K - 1).choose h = (H + K).choose K := by
  rcases K with _ | k
  · rw [sum_range_succ']
    simp only [add_zero, Nat.choose_zero_right, Nat.zero_sub, Nat.choose_self]
    rw [sum_eq_zero fun h _ => Nat.choose_eq_zero_of_lt (by omega)]
  · have h1 : ∀ h, (h + (k + 1) - 1).choose h = (h + k).choose k := fun h => by
      rw [show h + (k + 1) - 1 = h + k by omega, Nat.choose_symm_add]
    simp only [h1]
    rw [sum_range_choose_add, show H + 1 + k = H + (k + 1) by ring]

-- The sum of the bounds over the levels `0, …, H - 1`, for `K ≥ 1`.
private theorem sum_range_choose_lt (k H : ℕ) :
    ∑ h ∈ range H, (h + (k + 1) - 1).choose h = (H + (k + 1) - 1).choose (k + 1) := by
  have h1 : ∀ h, (h + (k + 1) - 1).choose h = (h + k).choose k := fun h => by
    rw [show h + (k + 1) - 1 = h + k by omega, Nat.choose_symm_add]
  simp only [h1]
  rw [sum_range_choose_add, show H + (k + 1) - 1 = H + k by omega]

-- `C(H + k, k) ≤ (H + 1)^k`.
private theorem choose_add_le_pow (H k : ℕ) : (H + k).choose k ≤ (H + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Nat.add_one_mul_choose_eq (H + k) k
    have h2 : (H + (k + 1)).choose (k + 1) * (k + 1) ≤ (H + 1) ^ (k + 1) * (k + 1) := by
      rw [show H + (k + 1) = H + k + 1 by ring, ← h1, pow_succ]
      calc (H + k + 1) * (H + k).choose k ≤ (H + k + 1) * (H + 1) ^ k :=
            Nat.mul_le_mul_left _ ih
        _ ≤ (H + 1) ^ k * (H + 1) * (k + 1) := by
            rw [mul_comm (H + k + 1), mul_assoc]
            exact Nat.mul_le_mul_left _ (by nlinarith)
    exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos k)

/-- **When $K$ moves act on a set by maps that commute pairwise, at most $\binom{H + K - 1}{H}$
positions are reached from a start by the words of exactly $H$ moves and at most $\binom{H + K}{K}$
by the words of at most $H$ moves, and $\binom{H + K - 1}{H} \le (H + 1)^{K - 1}$ when $K \ge 1$.**
Let $I$ be a finite set of $K$ moves, each move $a \in I$ acting on a set $X$ of positions by a map
$f_a : X \to X$, and let $s \in X$ be a start. A word of $H$ moves is a sequence
$w = (w_1, \dots, w_H)$ of moves, and $s \cdot w = f_{w_H}(\cdots f_{w_1}(s) \cdots)$ is the
position after it, the moves being applied in the order of the word ($s \cdot w = s$ for the empty
word). Let $P_h$ be the set of the positions $s \cdot w$ after the words $w$ of exactly $h$ moves.
Assume $f_a(f_b(x)) = f_b(f_a(x))$ for all moves $a, b$ and positions $x$. Here $\binom{n}{k}$ is
the binomial coefficient, $0$ for $k > n$, and $H + K - 1$ is read as $0$ when $H = K = 0$. Then:

1. $|P_H| \le \binom{H + K - 1}{H}$;
2. $|P_0 \cup P_1 \cup \dots \cup P_H| \le \binom{H + K}{K}$;
3. if $K \ge 1$, then $\binom{H + K - 1}{H} \le (H + 1)^{K - 1}$.

Source: derived here. -/
theorem card_positions_le [Fintype ι] [DecidableEq α] {f : ι → α → α}
    (hf : ∀ a b, Function.Commute (f a) (f b)) (s : α) (H : ℕ) :
    (positions f s H).card ≤ (H + Fintype.card ι - 1).choose H ∧
      ((range (H + 1)).biUnion (positions f s)).card ≤ (H + Fintype.card ι).choose
        (Fintype.card ι) ∧
      (0 < Fintype.card ι → (H + Fintype.card ι - 1).choose H ≤ (H + 1) ^ (Fintype.card ι - 1)) :=
  by
  refine ⟨card_positions_le_card_sym hf s H, ?_, fun hK => ?_⟩
  · calc ((range (H + 1)).biUnion (positions f s)).card
        ≤ ∑ h ∈ range (H + 1), (positions f s h).card := card_biUnion_le
      _ ≤ ∑ h ∈ range (H + 1), (h + Fintype.card ι - 1).choose h :=
          sum_le_sum fun h _ => card_positions_le_card_sym hf s h
      _ = (H + Fintype.card ι).choose (Fintype.card ι) := sum_range_succ_choose _ _
  · obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 := ⟨Fintype.card ι - 1, by omega⟩
    rw [hk, show H + (k + 1) - 1 = H + k by omega, show k + 1 - 1 = k by omega,
      Nat.choose_symm_add]
    exact choose_add_le_pow H k

/-! ### Positions that are the numbers of moves -/

-- With moves that add one to a coordinate, the position is the start plus the counts.
private theorem positionAfter_counts [DecidableEq ι] (s : ι → ℕ) {H : ℕ} (w : Fin H → ι) :
    positionAfter (fun a x => x + Pi.single a 1) s w = s + fun a => #{i | w i = a} := by
  induction H generalizing s with
  | zero =>
    rw [positionAfter_zero]
    funext a
    simp
  | succ H ih =>
    rw [positionAfter_cons, ih]
    funext a
    simp only [Pi.add_apply, Fin.card_filter_univ_succ]
    by_cases h : w 0 = a
    · subst h
      simp
      ring
    · simp [h, Ne.symm h]

open MathlibExt.InformationTheory.MethodOfTypes in
-- The positions after exactly `H` moves that add one to a coordinate, as counts of types.
private theorem positions_counts_eq [Fintype ι] [DecidableEq ι] (H : ℕ) :
    positions (fun a (x : ι → ℕ) => x + Pi.single a 1) 0 H =
      (univ : Finset (Sym ι H)).image fun (m : Sym ι H) a => (m : Multiset ι).count a := by
  ext x
  simp only [positions, mem_image, mem_univ, true_and, positionAfter_counts, zero_add]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨seqType w, funext fun a => (card_filter_eq_count_seqType w a).symm⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨w, rfl⟩ := exists_seqType_eq m
    exact ⟨w, funext fun a => card_filter_eq_count_seqType w a⟩

-- The counts determine the type.
private theorem count_injective (H : ℕ) [DecidableEq ι] :
    Function.Injective fun (m : Sym ι H) (a : ι) => (m : Multiset ι).count a := by
  intro m m' h
  exact Sym.coe_injective (Multiset.ext.2 fun a => congrFun h a)

/-- **When the position is the vector of the numbers of each of $K$ moves, starting from the zero
vector, $\binom{H + K - 1}{H}$ positions are reached by the words of exactly $H$ moves and
$\binom{H + K}{K}$ by the words of at most $H$ moves.** Let $I$ be a finite set of $K$ moves and let
the positions be the vectors $x = (x_a)_{a \in I}$ of natural numbers, the move $a$ adding $1$ to
the coordinate $x_a$, from the start $0$. Let $P_h$ be the set of the positions after the words of
exactly $h$ moves. Here $\binom{n}{k}$ is the binomial coefficient, $0$ for $k > n$, and $H + K - 1$
is read as $0$ when $H = K = 0$. Then:

1. $|P_H| = \binom{H + K - 1}{H}$;
2. $|P_0 \cup P_1 \cup \dots \cup P_H| = \binom{H + K}{K}$.

Source: derived here, except that item 1 is the exact number of types of words of length $H$, a type
being the vector of the numbers of occurrences of the letters: Csiszár, "The method of types", IEEE
Trans. Inform. Theory 44 (1998), Lemma II.1 (not read; unverified). -/
theorem card_positions_counts [Fintype ι] [DecidableEq ι] (H : ℕ) :
    (positions (fun a (x : ι → ℕ) => x + Pi.single a 1) 0 H).card =
        (H + Fintype.card ι - 1).choose H ∧
      ((range (H + 1)).biUnion (positions (fun a (x : ι → ℕ) => x + Pi.single a 1) 0)).card =
        (H + Fintype.card ι).choose (Fintype.card ι) := by
  have hcard : ∀ h, (positions (fun a (x : ι → ℕ) => x + Pi.single a 1) 0 h).card =
      (h + Fintype.card ι - 1).choose h := fun h => by
    rw [positions_counts_eq, card_image_of_injective _ (count_injective h), card_univ,
      Sym.card_sym_eq_choose, add_comm (Fintype.card ι)]
  refine ⟨hcard H, ?_⟩
  rw [card_biUnion, sum_congr rfl fun h _ => hcard h, sum_range_succ_choose]
  -- positions after different numbers of moves have different sums of coordinates
  intro h _ h' _ hne
  refine disjoint_left.2 fun x hx hx' => hne ?_
  rw [positions_counts_eq] at hx hx'
  obtain ⟨m, -, rfl⟩ := mem_image.1 hx
  obtain ⟨m', -, hm⟩ := mem_image.1 hx'
  have h1 := MathlibExt.InformationTheory.MethodOfTypes.sum_count m
  have h2 := MathlibExt.InformationTheory.MethodOfTypes.sum_count m'
  rw [← h1, ← h2]
  exact Finset.sum_congr rfl fun a _ => (congrFun hm a).symm

/-! ### A search level by level with a table -/

-- The levels are the positions after exactly `h` moves.
private theorem level_eq_positions [Fintype ι] [DecidableEq α] (f : ι → α → α) (s : α) (h : ℕ) :
    level f s h = positions f s h := by
  induction h with
  | zero =>
    ext x
    simp only [level, mem_singleton, positions, mem_image, mem_univ, true_and]
    constructor
    · intro hx
      rw [hx]
      exact ⟨Fin.elim0, positionAfter_zero f s _⟩
    · rintro ⟨w, rfl⟩
      exact (positionAfter_zero f s w).symm
  | succ h ih =>
    ext x
    simp only [level, ih, positions, mem_biUnion, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨w, rfl⟩, a, rfl⟩
      refine ⟨Fin.snoc (α := fun _ => ι) w a, ?_⟩
      rw [positionAfter_succ]
      simp
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨fun i => w i.castSucc, rfl⟩, w (Fin.last h), (positionAfter_succ f s w).symm⟩

-- The end states of the plans with `h` actions from `t` are the positions after `h` moves.
private theorem exists_plan_iff (f : ι → α → α) (s : α) (h : ℕ) (t x : α) :
    (∃ p : (movesProblem f s).Plan t, p.length = h ∧ p.endState = x) ↔
      ∃ w : Fin h → ι, positionAfter f t w = x := by
  induction h generalizing t with
  | zero =>
    constructor
    · rintro ⟨p, hp, rfl⟩
      cases p with
      | nil => exact ⟨Fin.elim0, positionAfter_zero f t _⟩
      | cons a tail => simp [Problem.Plan.length] at hp
    · rintro ⟨w, rfl⟩
      exact ⟨.nil t, rfl, (positionAfter_zero f t w).symm⟩
  | succ h ih =>
    constructor
    · rintro ⟨p, hp, rfl⟩
      cases p with
      | nil => simp [Problem.Plan.length] at hp
      | cons a tail =>
        simp only [Problem.Plan.length, Nat.add_right_cancel_iff] at hp
        obtain ⟨w, hw⟩ := (ih (f a t)).1 ⟨tail, hp, rfl⟩
        refine ⟨Fin.cons (α := fun _ => ι) a w, ?_⟩
        have h0 : Fin.cons (α := fun _ => ι) a w 0 = a := Fin.cons_zero _ _
        have h1 : (fun i => Fin.cons (α := fun _ => ι) a w i.succ) = w :=
          funext fun i => Fin.cons_succ _ _ _
        rw [positionAfter_cons, h0, h1]
        exact hw
    · rintro ⟨w, rfl⟩
      obtain ⟨p, hp, hpx⟩ := (ih (f (w 0) t)).2 ⟨fun i => w i.succ, (positionAfter_cons f t w).symm⟩
      refine ⟨Problem.Plan.cons (P := movesProblem f s)
        (show (movesProblem f s).Action t from w 0) p, ?_, hpx⟩
      change p.length + 1 = h + 1
      rw [hp]

/-- **For a set $I$ of $K$ moves acting by maps $f_a$ on positions with start $s$, let $L_0 = \{s\}$
and $L_{h+1} = \{f_a(x) : x \in L_h,\ a \in I\}$. Each $L_h$ is the set of positions after exactly
$h$ moves and the set of end states of plans with $h$ actions, so every function of the final
position takes the same values on $L_H$ as on the words of $H$ moves; when the moves commute
pairwise, building $L_1, \dots, L_H$ applies a move at most $K \binom{H + K - 1}{K}$ times.** Let
$I$ be a finite set of $K$ moves, each move $a \in I$ acting on a set $X$ of positions by a map $f_a
: X \to X$, and let $s \in X$ be a start. A word of $H$ moves is a sequence $w = (w_1, \dots, w_H)$
of moves, and $s \cdot w = f_{w_H}(\cdots f_{w_1}(s) \cdots)$ is the position after it, the moves
being applied in the order of the word ($s \cdot w = s$ for the empty word). Let $P_h$ be the set of
the positions $s \cdot w$ after the words $w$ of exactly $h$ moves. Let $L_0 = \{s\}$ and $L_{h+1} =
\{f_a(x) : x \in L_h,\ a \in I\}$. A plan with $h$ actions from $s$ is a sequence of $h$ moves,
applied in turn from $s$; its end state is the position reached. Building $L_{h+1}$ from $L_h$
applies each of the $K$ moves to each position of $L_h$. Let $g$ be a map from $X$ to a set. Here
$\binom{n}{k}$ is the binomial coefficient, $0$ for $k > n$, and $H + K - 1$ is read as $0$ when
$H = K = 0$. Then:

1. $L_h = P_h$ for every $h$;
2. $\{g(x) : x \in L_H\} = \{g(s \cdot w) : w \text{ a word of } H \text{ moves}\}$ for every $H$;
3. for every $h$, a position is in $L_h$ if and only if it is the end state of a plan with $h$
   actions from $s$;
4. if $f_a(f_b(x)) = f_b(f_a(x))$ for all moves $a, b$ and positions $x$, then
   $\sum_{h < H} K\,|L_h| \le K \binom{H + K - 1}{K}$ for every $H$.

Source: derived here. -/
theorem level_search [Fintype ι] [DecidableEq α] {β : Type*} [DecidableEq β] (f : ι → α → α)
    (s : α) (g : α → β) :
    (∀ h, level f s h = positions f s h) ∧
      (∀ H, (level f s H).image g = univ.image fun w : Fin H → ι => g (positionAfter f s w)) ∧
      (∀ h x, x ∈ level f s h ↔
        ∃ p : (movesProblem f s).Plan s, p.length = h ∧ p.endState = x) ∧
      ((∀ a b, Function.Commute (f a) (f b)) → ∀ H,
        ∑ h ∈ range H, Fintype.card ι * (level f s h).card ≤
          Fintype.card ι * (H + Fintype.card ι - 1).choose (Fintype.card ι)) := by
  refine ⟨level_eq_positions f s, fun H => ?_, fun h x => ?_, fun hf H => ?_⟩
  · rw [level_eq_positions, positions, image_image]
    rfl
  · rw [exists_plan_iff, level_eq_positions]
    simp [positions]
  · rw [← mul_sum]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hK | hK
    · simp [hK]
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 := ⟨Fintype.card ι - 1, by omega⟩
    refine Nat.mul_le_mul_left _ ?_
    calc ∑ h ∈ range H, (level f s h).card
        ≤ ∑ h ∈ range H, (h + Fintype.card ι - 1).choose h := sum_le_sum fun h _ => by
          rw [level_eq_positions]
          exact card_positions_le_card_sym hf s h
      _ = (H + Fintype.card ι - 1).choose (Fintype.card ι) := by
          rw [hk, sum_range_choose_lt]

/-! ### Two players who put stones in turn -/

-- The number of even numbers below `d` is `⌈d/2⌉` and that of odd numbers is `⌊d/2⌋`.
private theorem card_range_filter_mod (d : ℕ) :
    #{t ∈ range d | t % 2 = 0} = (d + 1) / 2 ∧ #{t ∈ range d | t % 2 = 1} = d / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [range_add_one, filter_insert, filter_insert]
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · simp only [h, show ((0 : ℕ) = 1) = False by decide, ↓reduceIte]
      rw [card_insert_of_notMem (by simp), ih.1, ih.2]
      omega
    · simp only [h, show ((1 : ℕ) = 0) = False by decide, ↓reduceIte]
      rw [card_insert_of_notMem (by simp), ih.1, ih.2]
      omega

-- The same counts for the times `0, …, d - 1` of `Fin d`.
private theorem card_fin_filter_mod (d : ℕ) :
    #{t : Fin d | t.val % 2 = 0} = (d + 1) / 2 ∧ #{t : Fin d | t.val % 2 = 1} = d / 2 := by
  have key : ∀ r, #{t : Fin d | t.val % 2 = r} = #{t ∈ range d | t % 2 = r} := fun r => by
    rw [← card_map Fin.valEmbedding]
    congr 1
    ext t
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.isLt, hu⟩
    · rintro ⟨ht, hr⟩
      exact ⟨⟨t, ht⟩, hr, rfl⟩
  rw [key, key]
  exact card_range_filter_mod d

-- Every order gives disjoint sets of `⌈d/2⌉` and `⌊d/2⌋` places.
private theorem stonePositions_spec {b d : ℕ} (e : Fin d ↪ Fin b) :
    Disjoint (stonePositions e).1 (stonePositions e).2 ∧
      (stonePositions e).1.card = (d + 1) / 2 ∧ (stonePositions e).2.card = d / 2 := by
  refine ⟨?_, by simp [stonePositions, (card_fin_filter_mod d).1],
    by simp [stonePositions, (card_fin_filter_mod d).2]⟩
  rw [disjoint_left]
  simp only [stonePositions, mem_map, mem_filter, mem_univ, true_and]
  rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, heq⟩
  rw [e.injective heq] at hu
  omega

-- The color of a place: `0` for the places of the first player, `1` for those of the second,
-- `2` for the free places.
private def placeColor {b : ℕ} (A B : Finset (Fin b)) (x : Fin b) : Fin 3 :=
  if x ∈ A then 0 else if x ∈ B then 1 else 2

-- The color of a time: `0` for the moves of the first player, `1` for those of the second.
private def timeColor {d : ℕ} (t : Fin d) : Fin 3 := if t.val % 2 = 0 then 0 else 1

-- The places of color `0` are those of the first player.
private theorem placeColor_eq_zero_iff {b : ℕ} {A B : Finset (Fin b)} (x : Fin b) :
    placeColor A B x = 0 ↔ x ∈ A := by
  unfold placeColor
  split_ifs <;> simp_all

-- The places of color `1` are those of the second player, when the two sets are disjoint.
private theorem placeColor_eq_one_iff {b : ℕ} {A B : Finset (Fin b)} (hAB : Disjoint A B)
    (x : Fin b) : placeColor A B x = 1 ↔ x ∈ B := by
  unfold placeColor
  split_ifs with h1 h2
  · simp only [Fin.isValue, zero_ne_one, false_iff]
    exact disjoint_left.1 hAB h1
  · simp [h2]
  · simp [h2]

-- The times of color `0` are the even ones.
private theorem timeColor_eq_zero_iff {d : ℕ} (t : Fin d) : timeColor t = 0 ↔ t.val % 2 = 0 := by
  unfold timeColor
  split_ifs with h <;> simp [h]

-- The times of color `1` are the odd ones.
private theorem timeColor_eq_one_iff {d : ℕ} (t : Fin d) : timeColor t = 1 ↔ t.val % 2 = 1 := by
  unfold timeColor
  split_ifs with h
  · simp [h]
  · simp only [true_iff]
    omega

-- No time has color `2`.
private theorem timeColor_ne_two {d : ℕ} (t : Fin d) : timeColor t ≠ 2 := by
  unfold timeColor
  split_ifs <;> decide

-- An order gives the position `(A, B)` exactly when it puts every move on a place of its color.
private theorem stonePositions_eq_iff {b d : ℕ} {A B : Finset (Fin b)} (hAB : Disjoint A B)
    (hA : A.card = (d + 1) / 2) (hB : B.card = d / 2) (e : Fin d ↪ Fin b) :
    stonePositions e = (A, B) ↔ ∀ t, placeColor A B (e t) = timeColor t := by
  have hcol0 : ∀ x, placeColor A B x = 0 ↔ x ∈ A := placeColor_eq_zero_iff
  have hcol1 : ∀ x, placeColor A B x = 1 ↔ x ∈ B := placeColor_eq_one_iff hAB
  constructor
  · intro h t
    unfold timeColor
    split_ifs with ht
    · rw [hcol0, ← show (stonePositions e).1 = A by rw [h]]
      simp [stonePositions, ht]
    · rw [hcol1, ← show (stonePositions e).2 = B by rw [h]]
      simp [stonePositions]
      omega
  · intro h
    obtain ⟨-, h1, h2⟩ := stonePositions_spec e
    refine Prod.ext (eq_of_subset_of_card_le ?_ (by rw [h1, hA]))
      (eq_of_subset_of_card_le ?_ (by rw [h2, hB]))
    · simp only [stonePositions, subset_iff, mem_map, mem_filter, mem_univ, true_and]
      rintro _ ⟨t, ht, rfl⟩
      have := h t
      simp only [timeColor, ht, ↓reduceIte] at this
      exact (hcol0 _).1 this
    · simp only [stonePositions, subset_iff, mem_map, mem_filter, mem_univ, true_and]
      rintro _ ⟨t, ht, rfl⟩
      have := h t
      simp only [timeColor, show t.val % 2 ≠ 0 by omega, ↓reduceIte] at this
      exact (hcol1 _).1 this

-- Each position comes from `⌈d/2⌉! ⌊d/2⌋!` orders.
private theorem card_fiber {b d : ℕ} {A B : Finset (Fin b)} (hAB : Disjoint A B)
    (hA : A.card = (d + 1) / 2) (hB : B.card = d / 2) :
    #{e : Fin d ↪ Fin b | stonePositions e = (A, B)} = ((d + 1) / 2)! * (d / 2)! := by
  have hfilter : (univ.filter fun e : Fin d ↪ Fin b => stonePositions e = (A, B)) =
      univ.filter fun e : Fin d ↪ Fin b => ∀ t, placeColor A B (e t) = timeColor t :=
    filter_congr fun e _ => stonePositions_eq_iff hAB hA hB e
  rw [hfilter, ← Fintype.card_subtype,
    ProbabilityTheory.card_embedding_comp_eq_prod_descFactorial, Fin.prod_univ_three]
  have hp0 : #{x | placeColor A B x = 0} = (d + 1) / 2 := by
    rw [← hA]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, placeColor_eq_zero_iff]
  have hp1 : #{x | placeColor A B x = 1} = d / 2 := by
    rw [← hB]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, placeColor_eq_one_iff hAB]
  have ht0 : #{t : Fin d | timeColor t = 0} = (d + 1) / 2 := by
    rw [← (card_fin_filter_mod d).1]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and, timeColor_eq_zero_iff]
  have ht1 : #{t : Fin d | timeColor t = 1} = d / 2 := by
    rw [← (card_fin_filter_mod d).2]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and, timeColor_eq_one_iff]
  have ht2 : #{t : Fin d | timeColor t = 2} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun t _ => timeColor_ne_two t
  rw [hp0, hp1, ht0, ht1, ht2, Nat.descFactorial_self, Nat.descFactorial_self,
    Nat.descFactorial_zero, mul_one]

-- The positions after `d` moves are the pairs of disjoint sets of `⌈d/2⌉` and `⌊d/2⌋` places.
private theorem image_stonePositions (b d : ℕ) :
    univ.image (stonePositions (b := b) (d := d)) =
      (powersetCard ((d + 1) / 2) univ ×ˢ powersetCard (d / 2) univ).filter
        fun p => Disjoint p.1 p.2 := by
  ext ⟨A, B⟩
  simp only [mem_image, mem_univ, true_and, mem_filter, mem_product, mem_powersetCard,
    subset_univ]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨h0, h1, h2⟩ := stonePositions_spec e
    rw [he] at h0 h1 h2
    exact ⟨⟨h1, h2⟩, h0⟩
  · rintro ⟨⟨hA, hB⟩, hAB⟩
    have hpos : 0 < #{e : Fin d ↪ Fin b | stonePositions e = (A, B)} := by
      rw [card_fiber hAB hA hB]
      positivity
    obtain ⟨e, he⟩ := card_pos.1 hpos
    exact ⟨e, (mem_filter.1 he).2⟩

-- The number of pairs of disjoint sets of `a` and `c` places among `b`.
private theorem card_disjoint_pairs (b a c : ℕ) :
    #((powersetCard a (univ : Finset (Fin b)) ×ˢ powersetCard c univ).filter
      fun p => Disjoint p.1 p.2) = b.choose a * (b - a).choose c := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := powersetCard a univ)
    (s := (powersetCard a (univ : Finset (Fin b)) ×ˢ powersetCard c univ).filter
      fun p => Disjoint p.1 p.2)
    fun p hp => (mem_product.1 (mem_filter.1 hp).1).1]
  have hfib : ∀ A ∈ powersetCard a (univ : Finset (Fin b)),
      #{p ∈ (powersetCard a (univ : Finset (Fin b)) ×ˢ powersetCard c univ).filter
        (fun p => Disjoint p.1 p.2) | p.1 = A} = (b - a).choose c := fun A hA => by
    have hAc := (mem_powersetCard.1 hA).2
    have hset : {p ∈ (powersetCard a (univ : Finset (Fin b)) ×ˢ powersetCard c univ).filter
        (fun p => Disjoint p.1 p.2) | p.1 = A} =
        (powersetCard c Aᶜ).map ⟨fun B => (A, B), fun B B' h => (Prod.ext_iff.1 h).2⟩ := by
      ext ⟨A', B⟩
      simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, mem_map]
      constructor
      · rintro ⟨⟨⟨-, hB⟩, hd⟩, rfl⟩
        exact ⟨B, ⟨fun x hx => mem_compl.2 fun hxA => disjoint_left.1 hd hxA hx, hB⟩, rfl⟩
      · rintro ⟨B', ⟨hB'c, hB'⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨⟨⟨hAc, hB'⟩, disjoint_left.2 fun x hxA hxB => ?_⟩, rfl⟩
        exact mem_compl.1 (hB'c hxB) hxA
    rw [hset, card_map, card_powersetCard, card_compl, Fintype.card_fin, hAc]
  rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- **When two players put stones in turn on $b$ places, each place at most once, every order of $d$
moves gives disjoint sets of $\lceil d/2 \rceil$ and $\lfloor d/2 \rfloor$ places, each such pair of
sets comes from $\lceil d/2 \rceil!\,\lfloor d/2 \rfloor!$ orders, there are $\binom{b}{\lceil d/2
\rceil}\binom{b - \lceil d/2 \rceil}{\lfloor d/2 \rfloor}$ positions, and the $b(b-1)\cdots(b-d+1)$
orders are the positions counted $\lceil d/2 \rceil!\,\lfloor d/2 \rfloor!$ times.** Two players put
stones in turn on the places $0, \dots, b - 1$, each place at most once, the first player at the
times $0, 2, 4, \dots$ and the second at the times $1, 3, 5, \dots$. An order of $d$ moves is an
injective map $e$ from the times $0, \dots, d - 1$ to the places; its position is the pair of the
sets $A = \{e(t) : t \text{ even}\}$ and $B = \{e(t) : t \text{ odd}\}$. Let $a = \lceil d/2
\rceil$, $c = \lfloor d/2 \rfloor$, and let $N$ be the number of positions of the orders of $d$
moves. Here $\binom{n}{k} = 0$ for $k > n$, $b - a$ is read as $0$ when $a > b$, and
$b(b-1)\cdots(b-d+1)$ is $1$ for $d = 0$ and $0$ for $d > b$. Then:

1. for every order, $A$ and $B$ are disjoint, $|A| = a$ and $|B| = c$;
2. for disjoint sets $A$ and $B$ of places with $|A| = a$ and $|B| = c$, exactly $a!\,c!$ orders
   have the position $(A, B)$;
3. $N = \binom{b}{a}\binom{b - a}{c}$;
4. there are $b(b-1)\cdots(b-d+1)$ orders of $d$ moves;
5. $b(b-1)\cdots(b-d+1) = N\,a!\,c!$.

Source: derived here. -/
theorem stones_in_turn (b d : ℕ) :
    (∀ e : Fin d ↪ Fin b, Disjoint (stonePositions e).1 (stonePositions e).2 ∧
      (stonePositions e).1.card = (d + 1) / 2 ∧ (stonePositions e).2.card = d / 2) ∧
    (∀ A B : Finset (Fin b), Disjoint A B → A.card = (d + 1) / 2 → B.card = d / 2 →
      #{e : Fin d ↪ Fin b | stonePositions e = (A, B)} = ((d + 1) / 2)! * (d / 2)!) ∧
    (univ.image (stonePositions (b := b) (d := d))).card =
      b.choose ((d + 1) / 2) * (b - (d + 1) / 2).choose (d / 2) ∧
    Fintype.card (Fin d ↪ Fin b) = b.descFactorial d ∧
    b.descFactorial d =
      (univ.image (stonePositions (b := b) (d := d))).card * (((d + 1) / 2)! * (d / 2)!) := by
  refine ⟨stonePositions_spec, fun A B hAB hA hB => card_fiber hAB hA hB, ?_, by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin], ?_⟩
  · rw [image_stonePositions, card_disjoint_pairs]
  · have h1 : b.descFactorial d = (univ : Finset (Fin d ↪ Fin b)).card := by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    rw [h1, card_eq_sum_card_image stonePositions univ, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    rw [image_stonePositions] at hp
    simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at hp
    exact card_fiber hp.2 hp.1.1 hp.1.2

end Cslib.Planning.CommutingMoves
