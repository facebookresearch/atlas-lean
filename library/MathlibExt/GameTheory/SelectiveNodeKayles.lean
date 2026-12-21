/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundy
public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic

/-!
# Selective Node-Kayles on a union of paths

Components are listed by their positive numbers of vertices. Choices in a turn concern the
original list only: two remnants created by a cut cannot themselves be cut in that turn.
Normal play continues until all components have disappeared.

Source: Adrien Guignard and Éric Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §§1–2 and §3.5, Theorem 11 and Corollary 12 (normal selective play).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SelectiveNodeKayles

open Finset MetaMathlibExt.SpragueGrundy

/-- **One path on $n$ vertices.** Zero vertices give the empty position, not a component
on which a move could be played.

Source: Guignard and Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §1 (path positions); the positive-length list encoding is used here. -/
def path : ℕ → List ℕ+
  | 0 => []
  | n + 1 => [⟨n + 1, Nat.zero_lt_succ n⟩]

/-- **Cutting a path deletes the selected vertex and its neighbors.** With vertices indexed
from zero, cutting at $i$ leaves $i-1$ vertices on the left and $n-(i+2)$ on the right,
using truncated subtraction. Only nonempty remnants become components.

Source: Guignard and Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §1 (vertex deletion and path options). -/
def cut (n : ℕ+) (i : Fin n.val) : List ℕ+ := path (i.val - 1) ++ path (n.val - (i.val + 2))

/-- **Simultaneous component choices, including a pass.** In each original path independently,
either keep the path or cut at one of its vertices. List order records the left-to-right
remnants of each such cut.

Source: Guignard and Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §§2, 3.5 (selective play); the all-pass choice is removed by `moves`. -/
def choices : List ℕ+ → Finset (List ℕ+)
  | [] => {[]}
  | n :: p => (choices p).image (n :: ·) ∪
      univ.biUnion fun i : Fin n.val => (choices p).image (cut n i ++ ·)

/-- **Legal turns** make at least one cut; all untouched paths are retained. A single turn
can cut several distinct components.

Source: Guignard and Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §§2, 3.5 (long-rule selective compound). -/
def moves (p : List ℕ+) : Finset (List ℕ+) := (choices p).erase p

private def size (p : List ℕ+) := (p.map PNat.val).sum

private theorem size_path (n : ℕ) : size (path n) = n := by cases n <;> rfl

private theorem size_append (p q : List ℕ+) : size (p ++ q) = size p + size q := by
  simp [size, List.sum_append]

private theorem size_cut (n) (i : Fin n.val) : size (cut n i) < n.val := by
  rw [cut, size_append, size_path, size_path]
  have := i.isLt
  omega

private theorem mem_choices {n : ℕ+} {p q : List ℕ+} : q ∈ choices (n :: p) ↔
    (∃ t ∈ choices p, n :: t = q) ∨
      ∃ (i : Fin n.val) (t : List ℕ+), t ∈ choices p ∧ cut n i ++ t = q := by
  simp [choices]

private theorem choice_size (p q : List ℕ+) (hq : q ∈ choices p) : q = p ∨ size q < size p := by
  induction p generalizing q with
  | nil => exact Or.inl (mem_singleton.mp hq)
  | cons n p ih =>
    rcases mem_choices.mp hq with ⟨t, ht, rfl⟩ | ⟨i, t, ht, rfl⟩
    · rcases ih t ht with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Nat.add_lt_add_left h n.val)
    · right
      have hle := (ih t ht).elim (fun e => (congrArg size e).le) Nat.le_of_lt
      rw [size_append]
      exact Nat.add_lt_add_of_lt_of_le (size_cut n i) hle

/-- **Normal selective Node-Kayles** starts at a finite list of paths. Positions with no legal
turn are losing for the player to move. Total vertex count ranks the game.

Source: Guignard and Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §§1–2, 3.5 (normal-play convention and move rule). -/
def game (start : List ℕ+) : ImpartialGame where
  Pos := List ℕ+
  eqDec := inferInstance
  moves := moves
  rank p := (p.map PNat.val).sum
  rank_lt := by
    intro p q h
    exact (choice_size p q (mem_erase.mp h).2).resolve_left (mem_erase.mp h).1
  start := start

private abbrev cold (n : ℕ) : Prop := n % 5 = 0 ∨ n % 5 = 4
private abbrev AllCold (p : List ℕ+) := ∀ n ∈ p, cold n

private theorem allCold_path (n) : AllCold (path n) ↔ cold n := by
  cases n with
  | zero => simp [AllCold, path, cold]
  | succ n => exact List.forall_mem_singleton

private theorem allCold_append {x y : List ℕ+} : AllCold (x ++ y) ↔ AllCold x ∧ AllCold y := by
  simp [AllCold, List.mem_append, or_imp, forall_and]

private theorem allCold_cut (n) (i : Fin n.val) : AllCold (cut n i) ↔
    cold (i.val - 1) ∧ cold (n.val - (i.val + 2)) := by
  rw [cut, allCold_append, allCold_path, allCold_path]

private theorem cut_from_cold {n} (hn : cold n.val) (i : Fin n.val) : ¬AllCold (cut n i) := by
  rw [allCold_cut]
  unfold cold at *
  have hi := i.isLt
  have hp := n.pos
  omega

/-- **The reply uses vertex $1$ for lengths congruent to $3$ modulo $5$ and vertex $0$ otherwise.**
The selected index matters only for components the strategy cuts.

Source: Guignard and Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §3.5, proof of Theorem 11 (winning path options); the index choice is made explicit here. -/
def replyVertex (n : ℕ+) : Fin n.val := if h : n.val % 5 = 3 then ⟨1, by omega⟩ else ⟨0, n.pos⟩

/-- **The prescribed reply cuts every path outside the two losing classes.** It leaves paths of
length $0$ or $4$ modulo $5$ alone. On each other path it chooses vertex $1$ in residue class
$3$, and vertex $0$ otherwise (indices start at zero).

Source: Guignard and Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §3.5, Theorem 11 and the strategy after Corollary 12 (simultaneous reply); the vertex-index implementation is given here. -/
def reply (p : List ℕ+) : List ℕ+ := p.flatMap fun n =>
  if n.val % 5 = 0 ∨ n.val % 5 = 4 then [n] else
    cut n (replyVertex n)

private theorem reply_cold (p : List ℕ+) : AllCold (reply p) := by
  induction p with
  | nil => simp [reply, AllCold]
  | cons n p ih =>
    change AllCold ((if cold n.val then [n] else cut n (replyVertex n)) ++ reply p)
    rw [allCold_append]
    refine ⟨?_, ih⟩
    split_ifs with hn
    · exact List.forall_mem_singleton.mpr hn
    · rw [allCold_cut]
      unfold replyVertex
      split <;> rename_i hr
      · change cold (1 - 1) ∧ cold (n.val - (1 + 2))
        unfold cold; constructor <;> omega
      · change cold (0 - 1) ∧ cold (n.val - (0 + 2))
        unfold cold at *; constructor <;> omega

private theorem reply_choice (p : List ℕ+) : reply p ∈ choices p := by
  induction p with
  | nil => exact mem_singleton_self _
  | cons n p ih =>
    apply mem_choices.mpr
    by_cases hn : cold n.val
    · apply Or.inl
      exact ⟨_, ih, by
        change n :: reply p = (if cold n.val then [n] else cut n (replyVertex n)) ++ reply p
        rw [ite_eq_left hn]; rfl⟩
    · apply Or.inr
      exact ⟨replyVertex n, _, ih, by
        change cut n (replyVertex n) ++ reply p =
          (if cold n.val then [n] else cut n (replyVertex n)) ++ reply p
        rw [ite_eq_right hn]⟩

private theorem cold_choice {p q : List ℕ+} (hp : AllCold p) (hq : q ∈ choices p)
    (hc : AllCold q) : q = p := by
  induction p generalizing q with
  | nil => exact mem_singleton.mp hq
  | cons n p ih =>
    obtain ⟨hn, ht⟩ := List.forall_mem_cons.mp hp
    rcases mem_choices.mp hq with ⟨t, hm, rfl⟩ | ⟨i, t, hm, rfl⟩
    · rw [ih ht hm (List.forall_mem_cons.mp hc).2]
    · exact (cut_from_cold hn i (allCold_append.mp hc).1).elim

/-- **The losing lengths are $0$ and $4$ modulo $5$, component by component.** Under normal
selective play the next player loses precisely when every path length has one of those two
residues. From every other position `reply` is a legal turn to a losing position.

Source: Adrien Guignard and Éric Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §3.5, Theorem 11 and Corollary 12 (normal outcomes and winning moves). -/
theorem normal_selective_residues (p : List ℕ+) :
    (IsP (game p) p ↔ ∀ n ∈ p, n.val % 5 = 0 ∨ n.val % 5 = 4) ∧
      (¬ IsP (game p) p → reply p ∈ moves p ∧ IsP (game p) (reply p)) := by
  have classify (s : List ℕ+) : IsP (game p) s ↔ AllCold s := by
    induction s using (wfRel (game p)).induction with
    | h s ih =>
      rw [isP_iff]
      constructor
      · intro h
        by_contra hs
        have hm : reply s ∈ moves s :=
          mem_erase.mpr ⟨fun e => hs (e ▸ reply_cold s), reply_choice s⟩
        exact h _ hm ((ih _ hm).mpr (reply_cold s))
      · intro hs t hm hP
        change t ∈ moves s at hm
        obtain ⟨hne, ht⟩ := (mem_erase (α := List ℕ+)).mp hm
        exact hne (cold_choice hs ht ((ih t hm).mp hP))
  refine ⟨classify p, fun h => ⟨?_, (classify _).mpr (reply_cold p)⟩⟩
  exact mem_erase.mpr ⟨fun e => h ((classify p).mpr (e ▸ reply_cold p)), reply_choice p⟩

/-- **Period five for a single path.** The normal-play loss indicator agrees at $n$ and $n+5$;
it holds at $n$ exactly in residue classes $0$ and $4$, including the empty path.

Source: Guignard and Sopena, [*Compound Node-Kayles on Paths*](https://arxiv.org/abs/0806.3033v2), arXiv v2, 5 January 2009, §3.5, Theorem 11 and Corollary 12 (single-path classification). -/
theorem path_period_five (n : ℕ) :
    (IsP (game (path n)) (path n) ↔ n % 5 = 0 ∨ n % 5 = 4) ∧
    (IsP (game (path (n + 5))) (path (n + 5)) ↔ IsP (game (path n)) (path n)) := by
  have h (k) := (normal_selective_residues (path k)).1.trans (allCold_path k)
  exact ⟨h n, (h _).trans (by simpa [cold, Nat.add_mod] using (h n).symm)⟩

end MathlibExt.GameTheory.SelectiveNodeKayles
