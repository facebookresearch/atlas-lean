/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic

/-!
# The Tower of Hanoi: shortest plans with free moves and with moves between adjacent pegs

The Tower of Hanoi has $n$ disks of different sizes and three pegs. Every assignment of disks to
pegs is a legal configuration, since each peg holds its disks in order of size, and a move changes
the peg of one disk, with no smaller disk on the old or the new peg: disks move one at a time and a
larger disk never goes on a smaller one. With free moves, every plan that carries all disks from one
peg to another has at least $2^n - 1$ moves, and exactly one plan has $2^n - 1$. When disks may move
only between adjacent pegs, from the first peg to the middle one and from the middle one to the
last, every plan from the first peg to the last has at least $3^n - 1$ moves and exactly one has
$3^n - 1$; since there are $3^n$ configurations, this shortest plan is as long as a plan can be
without repeating a configuration, and it passes through every configuration once. From the first
peg to the middle one, the least number of moves is $(3^n - 1)/2$, again for exactly one plan. All
statements hold for every $n$, including $n = 0$.

* `hanoiGraph`, `adjacentHanoiGraph`: the configurations, joined by free moves and by moves between
  adjacent pegs; plans are walks.
* `hanoi_shortest`: with free moves, between two distinct full pegs, at least $2^n - 1$ moves and
  exactly one plan with $2^n - 1$.
* `adjacent_shortest`: with adjacent moves, from peg $0$ to peg $2$, at least $3^n - 1$ moves and
  exactly one plan with $3^n - 1$.
* `isHamiltonian_of_length_eq`: with adjacent moves, a plan of $3^n - 1$ moves from peg $0$ to peg
  $2$ passes through every configuration exactly once.
* `adjacent_shortest_middle`: with adjacent moves, from peg $0$ to peg $1$, at least $(3^n - 1)/2$
  moves and exactly one plan with $(3^n - 1)/2$.

**Reading.** With three disks, the free puzzle takes $7$ moves; with moves between adjacent pegs it
takes $26$, one for each configuration other than the start, and $13$ to reach the middle peg.

## References

* É. Lucas, *Récréations mathématiques*, volume 3, Gauthier-Villars, Paris (1893).
* R. S. Scorer, P. M. Grundy and C. A. B. Smith, *Some binary games*, The Mathematical Gazette 28
  (1944), 96–103.
* A. M. Hinz, S. Klavžar, U. Milutinović and C. Petr, *The Tower of Hanoi — Myths and Maths*,
  Birkhäuser, Basel (2013).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.TowerOfHanoi

open SimpleGraph

/-- **The configurations of the Tower of Hanoi with $n$ disks, joined by the moves.** The disks are
$0, \dots, n - 1$, numbered by size, and the pegs are $0$, $1$ and $2$. A configuration gives each
disk its peg; every assignment of disks to pegs is a legal configuration, since each peg holds its
disks in order of size. Two configurations are joined when a move turns one into the other: a move
changes the peg of one disk, with no smaller disk on the old or the new peg. So disks move one at a
time, and a larger disk never goes on a smaller one.

Source: the puzzle of É. Lucas, *Récréations mathématiques*, volume 3, Gauthier-Villars, Paris
(1893). -/
def hanoiGraph (n : ℕ) : SimpleGraph (Fin n → Fin 3) where
  Adj s t := ∃ d, s d ≠ t d ∧ (∀ e, e ≠ d → s e = t e) ∧ ∀ e < d, s e ≠ s d ∧ s e ≠ t d
  symm := ⟨fun s t => by
    rintro ⟨d, h1, h2, h3⟩
    exact ⟨d, Ne.symm h1, fun e he => (h2 e he).symm, fun e he => by
      rw [← h2 e (ne_of_lt he)]; exact ⟨(h3 e he).2, (h3 e he).1⟩⟩⟩
  loopless := ⟨fun s => by rintro ⟨d, h1, -⟩; exact h1 rfl⟩

/-- **The configurations of the Tower of Hanoi with $n$ disks, joined by the moves between adjacent
pegs.** The configurations are those of the Tower of Hanoi graph: every assignment of the disks
$0, \dots, n - 1$, numbered by size, to the pegs $0$, $1$ and $2$. Two configurations are joined
when one disk changes peg, with no smaller disk on the old or the new peg, and one of these two pegs
is the middle peg $1$: disks move only between pegs $0$ and $1$ and between pegs $1$ and $2$.

Source: in substance, the variant of R. S. Scorer, P. M. Grundy and C. A. B. Smith, *Some binary
games*, The Mathematical Gazette 28 (1944), 96–103; a general account is A. M. Hinz, S. Klavžar, U.
Milutinović and C. Petr, *The Tower of Hanoi — Myths and Maths*, Birkhäuser, Basel (2013). -/
def adjacentHanoiGraph (n : ℕ) : SimpleGraph (Fin n → Fin 3) where
  Adj s t := ∃ d, s d ≠ t d ∧ (s d = 1 ∨ t d = 1) ∧ (∀ e, e ≠ d → s e = t e) ∧
    ∀ e < d, s e ≠ s d ∧ s e ≠ t d
  symm := ⟨fun s t => by
    rintro ⟨d, h1, h0, h2, h3⟩
    exact ⟨d, Ne.symm h1, h0.symm, fun e he => (h2 e he).symm, fun e he => by
      rw [← h2 e (ne_of_lt he)]; exact ⟨(h3 e he).2, (h3 e he).1⟩⟩⟩
  loopless := ⟨fun s => by rintro ⟨d, h1, -⟩; exact h1 rfl⟩

/-! ### Moves -/

-- A move of one disk between two pegs allowed by `ok`, with no smaller disk on either peg.
private def MoveAdj (ok : Fin 3 → Fin 3 → Prop) (n : ℕ) (s t : Fin n → Fin 3) : Prop :=
  ∃ d, s d ≠ t d ∧ ok (s d) (t d) ∧ (∀ e, e ≠ d → s e = t e) ∧ ∀ e < d, s e ≠ s d ∧ s e ≠ t d

-- A move with `n + 1` disks moves a smaller disk or the largest one.
private lemma moveAdj_succ_iff {ok : Fin 3 → Fin 3 → Prop} {n : ℕ} {s t : Fin (n + 1) → Fin 3} :
    MoveAdj ok (n + 1) s t ↔
      (s (Fin.last n) = t (Fin.last n) ∧ MoveAdj ok n (Fin.init s) (Fin.init t)) ∨
      (s (Fin.last n) ≠ t (Fin.last n) ∧ ok (s (Fin.last n)) (t (Fin.last n)) ∧
        Fin.init s = Fin.init t ∧
        ∀ i, Fin.init s i ≠ s (Fin.last n) ∧ Fin.init s i ≠ t (Fin.last n)) := by
  constructor
  · rintro ⟨d, h1, h2, h3, h4⟩
    induction d using Fin.lastCases with
    | last =>
      right
      refine ⟨h1, h2, funext fun i => h3 _ (Fin.castSucc_ne_last i), fun i => ?_⟩
      exact h4 _ (Fin.castSucc_lt_last i)
    | cast d =>
      left
      refine ⟨h3 _ (Fin.castSucc_ne_last d).symm, d, h1, h2, fun e he => h3 _ ?_, fun e he => ?_⟩
      · exact fun h => he (Fin.castSucc_injective n h)
      · exact h4 _ (Fin.castSucc_lt_castSucc_iff.2 he)
  · rintro (⟨hl, d, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · refine ⟨d.castSucc, h1, h2, fun e he => ?_, fun e he => ?_⟩
      · induction e using Fin.lastCases with
        | last => exact hl
        | cast e => exact h3 e fun h => he (by rw [h])
      · induction e using Fin.lastCases with
        | last => exact absurd he (not_lt.2 (Fin.le_last _))
        | cast e => exact h4 e (Fin.castSucc_lt_castSucc_iff.1 he)
    · refine ⟨Fin.last n, h1, h2, fun e he => ?_, fun e he => ?_⟩
      · induction e using Fin.lastCases with
        | last => exact absurd rfl he
        | cast e => exact congrFun h3 e
      · induction e using Fin.lastCases with
        | last => exact absurd he (lt_irrefl _)
        | cast e => exact h4 e

/-! ### The potential -/

-- The potential: the number of moves to gather all disks on the peg `p`, by recursion on the
-- largest disk.
private def pot (σ : Fin 3 → Fin 3 → Fin 3) (K : ℕ → Fin 3 → Fin 3 → ℕ) :
    (n : ℕ) → (Fin n → Fin 3) → Fin 3 → ℕ
  | 0, _, _ => 0
  | n + 1, s, p => if s (Fin.last n) = p then pot σ K n (Fin.init s) p
      else pot σ K n (Fin.init s) (σ (s (Fin.last n)) p) + K n (s (Fin.last n)) p

-- The potential of a configuration whose largest disk is on `x` and the others are `u`.
private def branch (σ : Fin 3 → Fin 3 → Fin 3) (K : ℕ → Fin 3 → Fin 3 → ℕ) (n : ℕ)
    (u : Fin n → Fin 3) (x p : Fin 3) : ℕ :=
  if x = p then pot σ K n u p else pot σ K n u (σ x p) + K n x p

-- The potential with `n + 1` disks, through the largest disk.
private lemma pot_succ (σ : Fin 3 → Fin 3 → Fin 3) (K : ℕ → Fin 3 → Fin 3 → ℕ) (n : ℕ)
    (s : Fin (n + 1) → Fin 3) (p : Fin 3) :
    pot σ K (n + 1) s p = branch σ K n (Fin.init s) (s (Fin.last n)) p := rfl

-- The peg other than two distinct pegs.
private lemma eq_neg_add_of_ne : ∀ x a b : Fin 3, x ≠ a → x ≠ b → a ≠ b → x = -(a + b) := by
  decide

-- The third peg differs from both.
private lemma neg_add_ne_left : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ a ∧ -(a + b) ≠ b := by
  decide

section Generic

variable {ok : Fin 3 → Fin 3 → Prop} {σ : Fin 3 → Fin 3 → Fin 3} {K : ℕ → Fin 3 → Fin 3 → ℕ}

-- The potential vanishes exactly on the configuration with all disks on `p`.
private lemma pot_eq_zero_iff (hK : ∀ n a p, a ≠ p → 0 < K n a p) :
    ∀ (n : ℕ) (s : Fin n → Fin 3) (p : Fin 3), pot σ K n s p = 0 ↔ s = fun _ => p := by
  intro n
  induction n with
  | zero => intro s p; simp only [pot, true_iff]; funext i; exact i.elim0
  | succ n ih =>
    intro s p
    rw [pot_succ, branch]
    split_ifs with h
    · rw [ih]
      constructor
      · intro hs
        funext i
        induction i using Fin.lastCases with
        | last => exact h
        | cast i => exact congrFun hs i
      · intro hs; funext i; exact congrFun hs i.castSucc
    · have := hK n _ p h
      constructor
      · intro h0; omega
      · intro hs; exact absurd (congrFun hs (Fin.last n)) h

-- A large move happens when all smaller disks sit on the third peg.
private lemma init_eq_const {n : ℕ} {u : Fin n → Fin 3} {a b : Fin 3} (hab : a ≠ b)
    (h : ∀ i, u i ≠ a ∧ u i ≠ b) : u = fun _ => -(a + b) :=
  funext fun i => eq_neg_add_of_ne _ _ _ (h i).1 (h i).2 hab

-- A move lowers the potential by at most one.
private lemma pot_le_of_moveAdj
    (hL : ∀ n a b c p, a ≠ b → c ≠ a → c ≠ b → ok a b →
      branch σ K n (fun _ => c) a p ≤ branch σ K n (fun _ => c) b p + 1) :
    ∀ (n : ℕ) (s t : Fin n → Fin 3), MoveAdj ok n s t → ∀ p, pot σ K n s p ≤ pot σ K n t p + 1 := by
  intro n
  induction n with
  | zero => rintro s t ⟨d, -⟩; exact d.elim0
  | succ n ih =>
    intro s t hst p
    rw [moveAdj_succ_iff] at hst
    rw [pot_succ, pot_succ]
    rcases hst with ⟨hl, hst⟩ | ⟨h1, h2, h3, h4⟩
    · rw [← hl]
      unfold branch
      split_ifs
      · exact ih _ _ hst p
      · have := ih _ _ hst (σ (s (Fin.last n)) p); omega
    · have hu := init_eq_const h1 h4
      rw [← h3, hu]
      obtain ⟨hc1, hc2⟩ := neg_add_ne_left _ _ h1
      exact hL n _ _ _ p h1 hc1 hc2 h2

-- Off the goal, some move lowers the potential by one.
private lemma exists_moveAdj_pot (hK : ∀ n a p, a ≠ p → 0 < K n a p)
    (hE : ∀ n a p, a ≠ p → σ a p ≠ a ∧ ∃ b, b ≠ a ∧ σ a p ≠ b ∧ ok a b ∧
      branch σ K n (fun _ => σ a p) b p + 1 = K n a p) :
    ∀ (n : ℕ) (s : Fin n → Fin 3) (p : Fin 3), pot σ K n s p ≠ 0 →
      ∃ t, MoveAdj ok n s t ∧ pot σ K n t p + 1 = pot σ K n s p := by
  intro n
  induction n with
  | zero => intro s p h; exact absurd rfl h
  | succ n ih =>
    intro s p hs
    -- lifting a move of the smaller disks
    have lift : ∀ t' : Fin n → Fin 3, MoveAdj ok n (Fin.init s) t' →
        MoveAdj ok (n + 1) s (Fin.snoc t' (s (Fin.last n))) := fun t' h =>
      moveAdj_succ_iff.2 (Or.inl ⟨by simp, by rwa [Fin.init_snoc]⟩)
    rw [pot_succ] at hs ⊢
    by_cases ha : s (Fin.last n) = p
    · have hs' : pot σ K n (Fin.init s) p ≠ 0 := by rwa [branch, ite_eq_left ha] at hs
      obtain ⟨t', h1, h2⟩ := ih _ p hs'
      refine ⟨Fin.snoc t' (s (Fin.last n)), lift t' h1, ?_⟩
      rw [pot_succ, Fin.init_snoc, Fin.snoc_last, branch, branch,
        ite_eq_left ha, ite_eq_left ha, h2]
    · by_cases hr : pot σ K n (Fin.init s) (σ (s (Fin.last n)) p) = 0
      · rw [pot_eq_zero_iff hK] at hr
        obtain ⟨hra, b, hb1, hb2, hb3, hb4⟩ := hE n _ p ha
        refine ⟨Fin.snoc (fun _ => σ (s (Fin.last n)) p) b, moveAdj_succ_iff.2 (Or.inr
          ⟨by simpa using Ne.symm hb1, by simpa using hb3, by rw [Fin.init_snoc, hr],
            fun i => by rw [hr]; simpa using ⟨hra, hb2⟩⟩), ?_⟩
        rw [pot_succ, Fin.init_snoc, Fin.snoc_last, hb4, branch, ite_eq_right ha, hr,
          (pot_eq_zero_iff hK _ _ _).2 rfl, zero_add]
      · obtain ⟨t', h1, h2⟩ := ih _ _ hr
        refine ⟨Fin.snoc t' (s (Fin.last n)), lift t' h1, ?_⟩
        rw [pot_succ, Fin.init_snoc, Fin.snoc_last, branch, branch,
          ite_eq_right ha, ite_eq_right ha, ← h2]
        ring

-- The moves that lower the potential by one: a move of the smaller disks that lowers their
-- potential, or a move of the largest disk towards the goal with the others on the peg `σ a p`.
private lemma classify
    (hU1 : ∀ n b c p, b ≠ p → c ≠ p → c ≠ b → ok p b →
      branch σ K n (fun _ => c) b p + 1 ≠ pot σ K n (fun _ => c) p)
    (hU2 : ∀ n a b c p, a ≠ p → a ≠ b → c ≠ a → c ≠ b → ok a b →
      branch σ K n (fun _ => c) b p + 1 = branch σ K n (fun _ => c) a p → c = σ a p)
    {n : ℕ} {u : Fin n → Fin 3} {a p : Fin 3} {x : Fin (n + 1) → Fin 3}
    (hx : (a = x (Fin.last n) ∧ MoveAdj ok n u (Fin.init x)) ∨
      (a ≠ x (Fin.last n) ∧ ok a (x (Fin.last n)) ∧ u = Fin.init x ∧
        ∀ i, u i ≠ a ∧ u i ≠ x (Fin.last n)))
    (hpx : branch σ K n (Fin.init x) (x (Fin.last n)) p + 1 = branch σ K n u a p) :
    (a = x (Fin.last n) ∧ MoveAdj ok n u (Fin.init x) ∧
      pot σ K n (Fin.init x) (if a = p then p else σ a p) + 1 =
        pot σ K n u (if a = p then p else σ a p)) ∨
    (a ≠ p ∧ u = (fun _ => σ a p) ∧ Fin.init x = u ∧ a ≠ x (Fin.last n) ∧
      ok a (x (Fin.last n)) ∧ σ a p ≠ x (Fin.last n) ∧
      branch σ K n (fun _ => σ a p) (x (Fin.last n)) p + 1 =
        branch σ K n (fun _ => σ a p) a p) := by
  rcases hx with ⟨hl, hm⟩ | ⟨h1, h2, h3, h4⟩
  · left
    refine ⟨hl, hm, ?_⟩
    rw [← hl, branch, branch] at hpx
    split_ifs at hpx ⊢ <;> omega
  · right
    have hu := init_eq_const h1 h4
    obtain ⟨hc1, hc2⟩ := neg_add_ne_left _ _ h1
    rw [← h3, hu] at hpx
    by_cases ha : a = p
    · subst ha
      exfalso
      rw [branch.eq_def (x := a), ite_eq_left rfl] at hpx
      exact hU1 n _ _ a (Ne.symm h1) hc1 hc2 h2 hpx
    · have hcr := hU2 n _ _ _ p ha h1 hc1 hc2 h2 hpx
      rw [hcr] at hu hpx hc2
      exact ⟨ha, hu, h3.symm, h1, h2, hc2, hpx⟩

-- At most one move lowers the potential by one.
private lemma eq_of_moveAdj_pot (hK : ∀ n a p, a ≠ p → 0 < K n a p)
    (hU1 : ∀ n b c p, b ≠ p → c ≠ p → c ≠ b → ok p b →
      branch σ K n (fun _ => c) b p + 1 ≠ pot σ K n (fun _ => c) p)
    (hU2 : ∀ n a b c p, a ≠ p → a ≠ b → c ≠ a → c ≠ b → ok a b →
      branch σ K n (fun _ => c) b p + 1 = branch σ K n (fun _ => c) a p → c = σ a p)
    (hU3 : ∀ n a b b' p, a ≠ p → a ≠ b → a ≠ b' → σ a p ≠ b → σ a p ≠ b' → ok a b →
      ok a b' → branch σ K n (fun _ => σ a p) b p + 1 = branch σ K n (fun _ => σ a p) a p →
      branch σ K n (fun _ => σ a p) b' p + 1 = branch σ K n (fun _ => σ a p) a p → b = b') :
    ∀ (n : ℕ) (s t t' : Fin n → Fin 3) (p : Fin 3), MoveAdj ok n s t → MoveAdj ok n s t' →
      pot σ K n t p + 1 = pot σ K n s p → pot σ K n t' p + 1 = pot σ K n s p → t = t' := by
  intro n
  induction n with
  | zero => rintro s t t' p ⟨d, -⟩; exact d.elim0
  | succ n ih =>
    intro s t t' p h h' hp hp'
    have ext : ∀ x y : Fin (n + 1) → Fin 3, Fin.init x = Fin.init y →
        x (Fin.last n) = y (Fin.last n) → x = y := fun x y h1 h2 => by
      rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, h1, h2]
    rw [moveAdj_succ_iff] at h h'
    rw [pot_succ, pot_succ] at hp hp'
    generalize Fin.init s = u at h h' hp hp'
    generalize s (Fin.last n) = a at h h' hp hp'
    have hzero : ∀ x : Fin (n + 1) → Fin 3, a ≠ p → u = (fun _ => σ a p) →
        ¬ pot σ K n (Fin.init x) (if a = p then p else σ a p) + 1 =
          pot σ K n u (if a = p then p else σ a p) := by
      intro x ha hs hx
      rw [ite_eq_right ha, hs, (pot_eq_zero_iff hK _ _ _).2 rfl] at hx
      omega
    rcases classify hU1 hU2 h hp with ⟨hl, hm, hq⟩ | ⟨ha, hs, hi, hne, hok, hrb, hdec⟩ <;>
      rcases classify hU1 hU2 h' hp' with
        ⟨hl', hm', hq'⟩ | ⟨ha', hs', hi', hne', hok', hrb', hdec'⟩
    · exact ext _ _ (ih _ _ _ _ hm hm' hq hq') (hl.symm.trans hl')
    · exact absurd hq (hzero t ha' hs')
    · exact absurd hq' (hzero t' ha hs)
    · exact ext _ _ (hi.trans hi'.symm)
        (hU3 n _ _ _ p ha hne hne' hrb hrb' hok hok' hdec hdec')

/-! ### Plans -/

section Walks

-- Along a plan, the potential drops by at most the number of moves.
private lemma pot_le_walk {n : ℕ} {G : SimpleGraph (Fin n → Fin 3)}
    (hG : ∀ s t, G.Adj s t ↔ MoveAdj ok n s t)
    (hL : ∀ n a b c p, a ≠ b → c ≠ a → c ≠ b → ok a b →
      branch σ K n (fun _ => c) a p ≤ branch σ K n (fun _ => c) b p + 1)
    (p : Fin 3) {s t : Fin n → Fin 3} (w : G.Walk s t) :
    pot σ K n s p ≤ pot σ K n t p + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have := pot_le_of_moveAdj hL n _ _ ((hG _ _).1 h) p
    rw [Walk.length_cons]
    omega

-- From every configuration a plan reaches the goal with as many moves as the potential.
private lemma exists_walk {n : ℕ} {G : SimpleGraph (Fin n → Fin 3)}
    (hG : ∀ s t, G.Adj s t ↔ MoveAdj ok n s t) (hK : ∀ n a p, a ≠ p → 0 < K n a p)
    (hE : ∀ n a p, a ≠ p → σ a p ≠ a ∧ ∃ b, b ≠ a ∧ σ a p ≠ b ∧ ok a b ∧
      branch σ K n (fun _ => σ a p) b p + 1 = K n a p)
    (p : Fin 3) : ∀ (m : ℕ) (s : Fin n → Fin 3), pot σ K n s p = m →
      ∃ w : G.Walk s (fun _ => p), w.length = m := by
  intro m
  induction m with
  | zero =>
    intro s hs
    rw [pot_eq_zero_iff hK] at hs
    subst hs
    exact ⟨Walk.nil, rfl⟩
  | succ m ih =>
    intro s hs
    obtain ⟨t, ht, hpt⟩ := exists_moveAdj_pot hK hE n s p (by omega)
    obtain ⟨w, hw⟩ := ih t (by omega)
    exact ⟨Walk.cons ((hG _ _).2 ht) w, by rw [Walk.length_cons, hw]⟩

-- A plan to the goal with as many moves as the potential is unique.
private lemma walk_unique {n : ℕ} {G : SimpleGraph (Fin n → Fin 3)}
    (hG : ∀ s t, G.Adj s t ↔ MoveAdj ok n s t) (hK : ∀ n a p, a ≠ p → 0 < K n a p)
    (hL : ∀ n a b c p, a ≠ b → c ≠ a → c ≠ b → ok a b →
      branch σ K n (fun _ => c) a p ≤ branch σ K n (fun _ => c) b p + 1)
    (hU1 : ∀ n b c p, b ≠ p → c ≠ p → c ≠ b → ok p b →
      branch σ K n (fun _ => c) b p + 1 ≠ pot σ K n (fun _ => c) p)
    (hU2 : ∀ n a b c p, a ≠ p → a ≠ b → c ≠ a → c ≠ b → ok a b →
      branch σ K n (fun _ => c) b p + 1 = branch σ K n (fun _ => c) a p → c = σ a p)
    (hU3 : ∀ n a b b' p, a ≠ p → a ≠ b → a ≠ b' → σ a p ≠ b → σ a p ≠ b' → ok a b →
      ok a b' → branch σ K n (fun _ => σ a p) b p + 1 = branch σ K n (fun _ => σ a p) a p →
      branch σ K n (fun _ => σ a p) b' p + 1 = branch σ K n (fun _ => σ a p) a p → b = b')
    (p : Fin 3) {s t : Fin n → Fin 3} (ht : pot σ K n t p = 0) (w w' : G.Walk s t)
    (hw : w.length = pot σ K n s p) (hw' : w'.length = pot σ K n s p) : w = w' := by
  induction w with
  | nil =>
    cases w' with
    | nil => rfl
    | cons h v => rw [Walk.length_cons, ht] at hw'; omega
  | @cons x y z h v ih =>
    cases w' with
    | nil => rw [Walk.length_cons, ht] at hw; omega
    | @cons _ y' _ h' v' =>
      rw [Walk.length_cons] at hw hw'
      have h1 := pot_le_of_moveAdj hL n _ _ ((hG _ _).1 h) p
      have h1' := pot_le_of_moveAdj hL n _ _ ((hG _ _).1 h') p
      have h2 := pot_le_walk hG hL p v
      have h2' := pot_le_walk hG hL p v'
      rw [ht] at h2 h2'
      have hyy : y = y' := eq_of_moveAdj_pot hK hU1 hU2 hU3 n x y y' p ((hG _ _).1 h)
        ((hG _ _).1 h') (by omega) (by omega)
      subst hyy
      rw [ih ht v' (by omega) (by omega)]

end Walks

end Generic

/-! ### Free moves -/

-- The free-move potential sends the smaller disks to the third peg.
private abbrev σF : Fin 3 → Fin 3 → Fin 3 := fun a p => -(a + p)
-- Moving the largest of `n + 1` disks to its goal costs `2 ^ n` moves with free moves.
private abbrev KF : ℕ → Fin 3 → Fin 3 → ℕ := fun n _ _ => 2 ^ n

-- Gathering a full peg on another peg takes `2 ^ n - 1` moves.
private lemma potF_const (n : ℕ) (c q : Fin 3) :
    pot σF KF n (fun _ => c) q = if c = q then 0 else 2 ^ n - 1 := by
  induction n generalizing q with
  | zero => simp [pot]
  | succ n ih =>
    rw [pot_succ, branch]
    have e : Fin.init (fun _ : Fin (n + 1) => c) = fun _ => c := rfl
    rw [e]
    by_cases h : c = q
    · subst h
      simp only [↓reduceIte, ih]
    · have h' : c ≠ -(c + q) := Ne.symm (neg_add_ne_left c q h).1
      simp only [h, ↓reduceIte, ih, h', pow_succ, σF, KF]
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

-- The free-move potential when the smaller disks fill one peg.
private lemma branchF_const (n : ℕ) (c x p : Fin 3) :
    branch σF KF n (fun _ => c) x p = if x = p then (if c = p then 0 else 2 ^ n - 1)
      else (if c = -(x + p) then 0 else 2 ^ n - 1) + 2 ^ n := by
  simp only [branch, potF_const]

-- With free moves, a move of the largest disk lowers the potential by at most one.
private lemma hLF (n : ℕ) (a b c p : Fin 3) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (_ : True) : branch σF KF n (fun _ => c) a p ≤ branch σF KF n (fun _ => c) b p + 1 := by
  rw [branchF_const, branchF_const]
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases p <;>
    simp_all (config := {decide := true}) <;> omega

-- With free moves, the largest disk can move to the goal when the others are gathered.
private lemma hEF (n : ℕ) (a p : Fin 3) (hap : a ≠ p) : σF a p ≠ a ∧ ∃ b, b ≠ a ∧ σF a p ≠ b ∧
    True ∧ branch σF KF n (fun _ => σF a p) b p + 1 = KF n a p := by
  refine ⟨(neg_add_ne_left a p hap).1, p, Ne.symm hap, (neg_add_ne_left a p hap).2, trivial, ?_⟩
  rw [branchF_const]
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  simp only [↓reduceIte, (neg_add_ne_left a p hap).2, KF]
  omega

-- With free moves, moving the largest disk off the goal never lowers the potential.
private lemma hU1F (n : ℕ) (b c p : Fin 3) (hbp : b ≠ p) (hcp : c ≠ p) (hcb : c ≠ b) (_ : True) :
    branch σF KF n (fun _ => c) b p + 1 ≠ pot σF KF n (fun _ => c) p := by
  rw [branchF_const, potF_const]
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  fin_cases b <;> fin_cases c <;> fin_cases p <;> simp_all (config := {decide := true}) <;> omega

-- With free moves, a lowering move of the largest disk needs the others on the third peg.
private lemma hU2F (n : ℕ) (a b c p : Fin 3) (hap : a ≠ p) (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (_ : True)
    (h : branch σF KF n (fun _ => c) b p + 1 = branch σF KF n (fun _ => c) a p) :
    c = σF a p := by
  rw [branchF_const, branchF_const] at h
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases p <;>
    simp_all (config := {decide := true})

-- With free moves, at most one move of the largest disk lowers the potential.
private lemma hU3F (n : ℕ) (a b b' p : Fin 3) (hap : a ≠ p) (hab : a ≠ b) (hab' : a ≠ b')
    (hrb : σF a p ≠ b) (hrb' : σF a p ≠ b') (_ : True) (_ : True)
    (h : branch σF KF n (fun _ => σF a p) b p + 1 = branch σF KF n (fun _ => σF a p) a p)
    (h' : branch σF KF n (fun _ => σF a p) b' p + 1 = branch σF KF n (fun _ => σF a p) a p) :
    b = b' := by
  fin_cases a <;> fin_cases b <;> fin_cases b' <;> fin_cases p <;>
    simp_all (config := {decide := true})

/-! ### Moves between adjacent pegs -/

-- Half of `3 ^ n - 1`.
private def hA : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * hA n + 1

-- `3 ^ n = 2 * hA n + 1`.
private lemma three_pow_eq (n : ℕ) : 3 ^ n = 2 * hA n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, hA]; ring

-- The adjacent-move potential.
private abbrev σA : Fin 3 → Fin 3 → Fin 3 := fun a p =>
  if p = 1 then 2 - a else if a = 1 then 2 - p else p
-- The moves of the largest disk to its goal with moves between adjacent pegs.
private abbrev KA : ℕ → Fin 3 → Fin 3 → ℕ := fun n a p =>
  if p = 1 then hA n + 1 else if a = 1 then 2 * hA n + 1 else 4 * hA n + 2

-- Between full pegs: `hA n` moves when the middle peg is involved, `2 * hA n` between the ends.
private lemma potA_const (n : ℕ) (c q : Fin 3) :
    pot σA KA n (fun _ => c) q = if c = q then 0 else if c = 1 ∨ q = 1 then hA n else 2 * hA n := by
  induction n generalizing q with
  | zero => simp [pot, hA]
  | succ n ih =>
    rw [pot_succ, branch]
    have e : Fin.init (fun _ : Fin (n + 1) => c) = fun _ => c := rfl
    rw [e, ih, ih, hA]
    fin_cases c <;> fin_cases q <;> simp (config := {decide := true}) [KA] <;> omega

-- The adjacent-move potential when the smaller disks fill one peg.
private lemma branchA_const (n : ℕ) (c x p : Fin 3) :
    branch σA KA n (fun _ => c) x p = if x = p then
        (if c = p then 0 else if c = 1 ∨ p = 1 then hA n else 2 * hA n)
      else (if c = σA x p then 0 else if c = 1 ∨ σA x p = 1 then hA n else 2 * hA n) +
        KA n x p := by
  simp only [branch, potA_const]

-- With adjacent moves, a move of the largest disk lowers the potential by at most one.
private lemma hLA (n : ℕ) (a b c p : Fin 3) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hok : a = 1 ∨ b = 1) :
    branch σA KA n (fun _ => c) a p ≤ branch σA KA n (fun _ => c) b p + 1 := by
  rw [branchA_const, branchA_const]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases p <;>
    simp_all (config := {decide := true}) [KA] <;> omega

-- With adjacent moves, some move of the largest disk lowers the potential when allowed.
private lemma hEA (n : ℕ) (a p : Fin 3) (hap : a ≠ p) : σA a p ≠ a ∧ ∃ b, b ≠ a ∧ σA a p ≠ b ∧
    (a = 1 ∨ b = 1) ∧ branch σA KA n (fun _ => σA a p) b p + 1 = KA n a p := by
  have key : σA a p ≠ a ∧ (if p = 1 then 1 else if a = 1 then p else 1 : Fin 3) ≠ a ∧
      σA a p ≠ (if p = 1 then 1 else if a = 1 then p else 1 : Fin 3) ∧
      (a = 1 ∨ (if p = 1 then 1 else if a = 1 then p else 1 : Fin 3) = 1) ∧
      branch σA KA n (fun _ => σA a p) (if p = 1 then 1 else if a = 1 then p else 1) p + 1 =
        KA n a p := by
    rw [branchA_const]
    fin_cases a <;> fin_cases p <;> simp_all (config := {decide := true}) [KA] <;> omega
  exact ⟨key.1, _, key.2⟩

-- With adjacent moves, moving the largest disk off the goal never lowers the potential.
private lemma hU1A (n : ℕ) (b c p : Fin 3) (hbp : b ≠ p) (hcp : c ≠ p) (hcb : c ≠ b)
    (hok : p = 1 ∨ b = 1) :
    branch σA KA n (fun _ => c) b p + 1 ≠ pot σA KA n (fun _ => c) p := by
  rw [branchA_const, potA_const]
  fin_cases b <;> fin_cases c <;> fin_cases p <;> simp_all (config := {decide := true}) [KA] <;>
    omega

-- With adjacent moves, a lowering move of the largest disk fixes the peg of the others.
private lemma hU2A (n : ℕ) (a b c p : Fin 3) (hap : a ≠ p) (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (hok : a = 1 ∨ b = 1)
    (h : branch σA KA n (fun _ => c) b p + 1 = branch σA KA n (fun _ => c) a p) :
    c = σA a p := by
  rw [branchA_const, branchA_const] at h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases p <;>
    simp_all (config := {decide := true}) [KA] <;> omega

-- With adjacent moves, at most one move of the largest disk lowers the potential.
private lemma hU3A (n : ℕ) (a b b' p : Fin 3) (hap : a ≠ p) (hab : a ≠ b) (hab' : a ≠ b')
    (hrb : σA a p ≠ b) (hrb' : σA a p ≠ b') (hok : a = 1 ∨ b = 1) (hok' : a = 1 ∨ b' = 1)
    (h : branch σA KA n (fun _ => σA a p) b p + 1 = branch σA KA n (fun _ => σA a p) a p)
    (h' : branch σA KA n (fun _ => σA a p) b' p + 1 = branch σA KA n (fun _ => σA a p) a p) :
    b = b' := by
  fin_cases a <;> fin_cases b <;> fin_cases b' <;> fin_cases p <;>
    simp_all (config := {decide := true})

/-! ### The statements -/

-- The free-move graph is the move graph with every pair of pegs allowed.
private lemma hanoiGraph_adj (n : ℕ) (s t : Fin n → Fin 3) :
    (hanoiGraph n).Adj s t ↔ MoveAdj (fun _ _ => True) n s t :=
  ⟨fun ⟨d, h1, h2, h3⟩ => ⟨d, h1, trivial, h2, h3⟩, fun ⟨d, h1, _, h2, h3⟩ => ⟨d, h1, h2, h3⟩⟩

-- The adjacent-move graph is the move graph with the pairs containing the middle peg allowed.
private lemma adjacentHanoiGraph_adj (n : ℕ) (s t : Fin n → Fin 3) :
    (adjacentHanoiGraph n).Adj s t ↔ MoveAdj (fun a b => a = 1 ∨ b = 1) n s t := Iff.rfl

-- The costs of the largest disk are positive.
private lemma hKF (n : ℕ) (a p : Fin 3) (_ : a ≠ p) : 0 < KF n a p := Nat.two_pow_pos n

-- The costs of the largest disk are positive.
private lemma hKA (n : ℕ) (a p : Fin 3) (_ : a ≠ p) : 0 < KA n a p := by
  simp only [KA]; split_ifs <;> omega

/-- **With $n$ disks, every plan from one full peg to another has at least $2^n - 1$ moves, and
exactly one plan has $2^n - 1$ moves.** For every $n$ and distinct pegs $a$ and $b$, every walk in
the Tower of Hanoi graph from the configuration with all disks on $a$ to the one with all disks on
$b$ has length at least $2^n - 1$, and exactly one such walk has length $2^n - 1$. For $n = 0$ the
two configurations coincide and the empty plan is the only one.

Source: in substance, the $2^n - 1$ moves of the puzzle of É. Lucas, *Récréations mathématiques*,
volume 3, Gauthier-Villars, Paris (1893), and the uniqueness of the shortest solution in A. M. Hinz,
S. Klavžar, U. Milutinović and C. Petr, *The Tower of Hanoi — Myths and Maths*, Birkhäuser, Basel
(2013). Derived here: this statement. -/
theorem hanoi_shortest (n : ℕ) {a b : Fin 3} (hab : a ≠ b) :
    (∀ w : (hanoiGraph n).Walk (fun _ => a) (fun _ => b), 2 ^ n - 1 ≤ w.length) ∧
      ∃! w : (hanoiGraph n).Walk (fun _ => a) (fun _ => b), w.length = 2 ^ n - 1 := by
  have hs : pot σF KF n (fun _ => a) b = 2 ^ n - 1 := by rw [potF_const, ite_eq_right hab]
  have ht : pot σF KF n (fun _ => b) b = 0 := by rw [potF_const, ite_eq_left rfl]
  refine ⟨fun w => ?_, ?_⟩
  · have := pot_le_walk (hanoiGraph_adj n) hLF b w
    omega
  · obtain ⟨w, hw⟩ := exists_walk (hanoiGraph_adj n) hKF hEF b _ _ hs
    exact ⟨w, hw, fun w' hw' => walk_unique (hanoiGraph_adj n) hKF hLF hU1F hU2F hU3F b ht w' w
      (by rw [hw', hs]) (by rw [hw, hs])⟩

/-- **With $n$ disks and moves between adjacent pegs only, every plan from the first peg to the
last has at least $3^n - 1$ moves, and exactly one plan has $3^n - 1$ moves.** For every $n$, every
walk in the adjacent-move graph from the configuration with all disks on peg $0$ to the one with all
disks on peg $2$ has length at least $3^n - 1$, and exactly one such walk has length $3^n - 1$.

Source: in substance, the $3^n - 1$ moves of R. S. Scorer, P. M. Grundy and C. A. B. Smith, *Some
binary games*, The Mathematical Gazette 28 (1944), 96–103, whose configuration graph for these moves
is a path through all $3^n$ configurations, from which the uniqueness of the shortest solution
follows; see also A. M. Hinz, S. Klavžar, U. Milutinović and C. Petr, *The Tower of Hanoi — Myths
and Maths*, Birkhäuser, Basel (2013). Derived here: this statement. -/
theorem adjacent_shortest (n : ℕ) :
    (∀ w : (adjacentHanoiGraph n).Walk (fun _ => 0) (fun _ => 2), 3 ^ n - 1 ≤ w.length) ∧
      ∃! w : (adjacentHanoiGraph n).Walk (fun _ => 0) (fun _ => 2), w.length = 3 ^ n - 1 := by
  have hs : pot σA KA n (fun _ => 0) 2 = 3 ^ n - 1 := by
    rw [potA_const, three_pow_eq]; simp (config := {decide := true})
  have ht : pot σA KA n (fun _ => 2) 2 = 0 := by rw [potA_const, ite_eq_left rfl]
  refine ⟨fun w => ?_, ?_⟩
  · have := pot_le_walk (adjacentHanoiGraph_adj n) hLA 2 w
    omega
  · obtain ⟨w, hw⟩ := exists_walk (adjacentHanoiGraph_adj n) hKA hEA 2 _ _ hs
    exact ⟨w, hw, fun w' hw' => walk_unique (adjacentHanoiGraph_adj n) hKA hLA hU1A hU2A hU3A 2
      ht w' w (by rw [hw', hs]) (by rw [hw, hs])⟩

/-- **With $n$ disks and moves between adjacent pegs only, a plan of $3^n - 1$ moves from the first
peg to the last passes through each of the $3^n$ configurations exactly once.** For every $n$, a
walk in the adjacent-move graph from all disks on peg $0$ to all disks on peg $2$ of length
$3^n - 1$ contains every configuration exactly once.

Source: in substance, the passage through every configuration in A. M. Hinz, S. Klavžar, U.
Milutinović and C. Petr, *The Tower of Hanoi — Myths and Maths*, Birkhäuser, Basel (2013), for the
moves of R. S. Scorer, P. M. Grundy and C. A. B. Smith, *Some binary games*, The Mathematical
Gazette 28 (1944), 96–103. Derived here: this statement. -/
theorem isHamiltonian_of_length_eq (n : ℕ)
    (w : (adjacentHanoiGraph n).Walk (fun _ => 0) (fun _ => 2)) (hw : w.length = 3 ^ n - 1) :
    w.IsHamiltonian := by
  classical
  obtain ⟨hlow, w₀, hw₀, huniq⟩ := adjacent_shortest n
  -- the plan without repeated configurations is as short, hence is the plan itself
  have hb : w.bypass = w := by
    have h1 := hlow w.bypass
    have h2 := w.length_bypass_le_length
    rw [huniq w.bypass (by omega), huniq w hw]
  have hpath : w.IsPath := hb ▸ w.bypass_isPath
  have hnodup := hpath.support_nodup
  have hlen : w.support.length = Fintype.card (Fin n → Fin 3) := by
    rw [Walk.length_support, hw, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have := Nat.one_le_pow n 3 (by norm_num)
    omega
  have hall : ∀ v, v ∈ w.support := by
    intro v
    have hcard : w.support.toFinset.card = Fintype.card (Fin n → Fin 3) := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
    have := Finset.eq_univ_of_card _ hcard
    have hv : v ∈ w.support.toFinset := by rw [this]; exact Finset.mem_univ v
    exact List.mem_toFinset.1 hv
  intro v
  exact List.count_eq_one_of_mem hnodup (hall v)

/-- **With $n$ disks and moves between adjacent pegs only, every plan from the first peg to the
middle one has at least $(3^n - 1)/2$ moves, and exactly one plan has $(3^n - 1)/2$ moves.** For
every $n$, every walk in the adjacent-move graph from all disks on peg $0$ to all disks on peg $1$
has length at least $(3^n - 1)/2$, and exactly one such walk has length $(3^n - 1)/2$. The division
is exact, since $3^n$ is odd.

Source: in substance, the configuration graph of R. S. Scorer, P. M. Grundy and C. A. B. Smith,
*Some binary games*, The Mathematical Gazette 28 (1944), 96–103, a path through all $3^n$
configurations, on which the configuration with all disks on the middle peg is at the middle.
Derived here: this statement. -/
theorem adjacent_shortest_middle (n : ℕ) :
    (∀ w : (adjacentHanoiGraph n).Walk (fun _ => 0) (fun _ => 1), (3 ^ n - 1) / 2 ≤ w.length) ∧
      ∃! w : (adjacentHanoiGraph n).Walk (fun _ => 0) (fun _ => 1),
        w.length = (3 ^ n - 1) / 2 := by
  have hs : pot σA KA n (fun _ => 0) 1 = (3 ^ n - 1) / 2 := by
    rw [potA_const, three_pow_eq]; simp (config := {decide := true})
  have ht : pot σA KA n (fun _ => 1) 1 = 0 := by rw [potA_const, ite_eq_left rfl]
  refine ⟨fun w => ?_, ?_⟩
  · have := pot_le_walk (adjacentHanoiGraph_adj n) hLA 1 w
    omega
  · obtain ⟨w, hw⟩ := exists_walk (adjacentHanoiGraph_adj n) hKA hEA 1 _ _ hs
    exact ⟨w, hw, fun w' hw' => walk_unique (adjacentHanoiGraph_adj n) hKA hLA hU1A hU2A hU3A 1
      ht w' w (by rw [hw', hs]) (by rw [hw, hs])⟩

end Cslib.Algorithms.Lean.TowerOfHanoi
