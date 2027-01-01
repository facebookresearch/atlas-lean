/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Image

/-!
# Two jugs measure exactly the multiples of their greatest common divisor, up to the larger jug

Which amounts of water can be measured with two jugs and no other scale? Jug $A$ holds $a$ litres
and jug $B$ holds $b$ litres; both start empty, and a move fills a jug, empties a jug, or pours one
jug into the other until the first is empty or the second is full. Every reachable state has both
contents multiples of $\gcd(a, b)$, and one of the jugs is empty or full. For $a, b \ge 1$, an
amount $c$, $c = 0$ included, is the content of a jug in some reachable state if and only if
$\gcd(a, b)$ divides $c$ and $c \le \max(a, b)$: the measurable amounts are the multiples of the
greatest common divisor up to the larger jug. With jugs of $3$ and $5$ litres, the least number of
moves that puts $4$ litres in a jug is $6$.

**Setting.** A state is the pair $(x, y)$ of the contents of $A$ and $B$, natural numbers of
litres. Pouring $A$ into $B$ moves exactly $\min(x, b - y)$ litres, and pouring $B$ into $A$
moves exactly $\min(y, a - x)$ litres, with natural subtraction ($b - y = 0$ when $y > b$). The
moves form a labelled transition system (cslib's `LTS`), and a state is reachable
when some finite sequence of moves leads to it from $(0, 0)$.

* `Move`, `move`: the six moves and their effect on a state.
* `jugs`: the labelled transition system of the moves.
* `reachable_facts`: every reachable state has $x \le a$, $y \le b$, both contents multiples of
  $\gcd(a, b)$, and one of the jugs empty or full.
* `measurable_iff`: for $a, b \ge 1$, an amount $c$, $c = 0$ included, is the content of a jug in
  some reachable state if and only if $\gcd(a, b) \mid c$ and $c \le \max(a, b)$.
* `least_moves_three_five`: with jugs of $3$ and $5$ litres, the least number of moves that puts $4$
  litres in a jug is $6$.

## References

* P. Boldi, M. Santini and S. Vigna, *Measuring with jugs*, Theoretical Computer Science 282 (2002).
-/

@[expose] public section

namespace Cslib.Planning.WaterJugs

/-- **The six moves of two jugs $A$ and $B$: fill $A$, fill $B$, empty $A$, empty $B$, pour $A$ into
$B$, pour $B$ into $A$.** Their effect on the contents of the jugs is defined next.

Source: the moves of P. Boldi, M. Santini and S. Vigna, *Measuring with jugs*, Theoretical Computer
Science 282 (2002). -/
inductive Move
  | fillA
  | fillB
  | emptyA
  | emptyB
  | pourAB
  | pourBA
  deriving DecidableEq

/-- **The effect of a move on the contents $(x, y)$ of jugs of capacities $a$ and $b$, where pouring
moves exactly the smaller of the content of the first jug and the free space of the second.**
Filling $A$ gives $(a, y)$, filling $B$ gives $(x, b)$, emptying $A$ gives $(0, y)$, emptying $B$
gives $(x, 0)$; pouring $A$ into $B$ moves $m = \min(x, b - y)$ litres and gives $(x - m, y + m)$,
and pouring $B$ into $A$ moves $m = \min(y, a - x)$ litres and gives $(x + m, y - m)$, with natural
subtraction ($b - y = 0$ when $y > b$).

Source: the moves of P. Boldi, M. Santini and S. Vigna, *Measuring with jugs*, Theoretical Computer
Science 282 (2002). -/
def move (a b : ℕ) : Move → ℕ × ℕ → ℕ × ℕ
  | .fillA, s => (a, s.2)
  | .fillB, s => (s.1, b)
  | .emptyA, s => (0, s.2)
  | .emptyB, s => (s.1, 0)
  | .pourAB, s => (s.1 - min s.1 (b - s.2), s.2 + min s.1 (b - s.2))
  | .pourBA, s => (s.1 + min s.2 (a - s.1), s.2 - min s.2 (a - s.1))

/-- **The labelled transition system of two jugs of capacities $a$ and $b$, where a move fills a
jug, empties a jug, or pours one jug into the other until the first is empty or the second is
full.** The states are the pairs of natural numbers, the labels are the moves, and a move $\mu$
leads from $s$ to the state that the move gives from $s$, and nowhere else.

Source: the puzzle of P. Boldi, M. Santini and S. Vigna, *Measuring with jugs*, Theoretical Computer
Science 282 (2002), written here as a labelled transition system. -/
def jugs (a b : ℕ) : LTS (ℕ × ℕ) Move where
  Tr s μ t := t = move a b μ s

-- The facts kept by every move: contents within the capacities, multiples of `gcd a b`, and one
-- jug empty or full.
private def Good (a b : ℕ) (s : ℕ × ℕ) : Prop :=
  s.1 ≤ a ∧ s.2 ≤ b ∧ Nat.gcd a b ∣ s.1 ∧ Nat.gcd a b ∣ s.2 ∧
    (s.1 = 0 ∨ s.1 = a ∨ s.2 = 0 ∨ s.2 = b)

-- Every move keeps these facts.
private theorem good_inv (a b : ℕ) : (jugs a b).TrInv (Good a b) := by
  rintro ⟨x, y⟩ μ t rfl ⟨hx, hy, hgx, hgy, -⟩
  have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  cases μ with
  | fillA => exact ⟨le_rfl, hy, hga, hgy, Or.inr (Or.inl rfl)⟩
  | fillB => exact ⟨hx, le_rfl, hgx, hgb, Or.inr (Or.inr (Or.inr rfl))⟩
  | emptyA => exact ⟨Nat.zero_le _, hy, dvd_zero _, hgy, Or.inl rfl⟩
  | emptyB => exact ⟨hx, Nat.zero_le _, hgx, dvd_zero _, Or.inr (Or.inr (Or.inl rfl))⟩
  | pourAB =>
    have hm : Nat.gcd a b ∣ min x (b - y) := by
      rcases min_choice x (b - y) with h | h <;> rw [h]
      · exact hgx
      · exact Nat.dvd_sub hgb hgy
    refine ⟨by simp only [move]; omega, by simp only [move]; omega,
      Nat.dvd_sub hgx hm, Nat.dvd_add hgy hm, ?_⟩
    simp only [move]
    omega
  | pourBA =>
    have hm : Nat.gcd a b ∣ min y (a - x) := by
      rcases min_choice y (a - x) with h | h <;> rw [h]
      · exact hgy
      · exact Nat.dvd_sub hga hgx
    refine ⟨by simp only [move]; omega, by simp only [move]; omega,
      Nat.dvd_add hgx hm, Nat.dvd_sub hgy hm, ?_⟩
    simp only [move]
    omega

/-- **With jugs of capacities $a$ and $b$, both empty at the start, where a move fills a jug,
empties a jug, or pours one jug into the other until the first is empty or the second is full, every
reachable state has both contents within the capacities and multiples of $\gcd(a, b)$, and one of
the jugs is empty or full.** For all $a$, $b$ and every state $(x, y)$ reachable from $(0, 0)$:
$x \le a$, $y \le b$, $\gcd(a, b) \mid x$, $\gcd(a, b) \mid y$, and $x = 0$ or $x = a$ or $y = 0$ or
$y = b$.

Source: in substance, P. Boldi, M. Santini and S. Vigna, *Measuring with jugs*, Theoretical Computer
Science 282 (2002); derived here: this statement. -/
theorem reachable_facts {a b x y : ℕ} (h : (jugs a b).CanReach (0, 0) (x, y)) :
    x ≤ a ∧ y ≤ b ∧ Nat.gcd a b ∣ x ∧ Nat.gcd a b ∣ y ∧ (x = 0 ∨ x = a ∨ y = 0 ∨ y = b) := by
  obtain ⟨μs, hμs⟩ := h
  exact LTS.mtrInv_of_trInv (good_inv a b) _ _ _ hμs
    ⟨Nat.zero_le _, Nat.zero_le _, dvd_zero _, dvd_zero _, Or.inl rfl⟩

-- A move followed by a reachable state.
private theorem reach_step {a b : ℕ} {s u : ℕ × ℕ} (μ : Move)
    (h : (jugs a b).CanReach (move a b μ s) u) : (jugs a b).CanReach s u := by
  obtain ⟨μs, hμs⟩ := h
  exact ⟨μ :: μs, LTS.MTr.stepL rfl hμs⟩

-- Pouring `A` into `B` and emptying `B` when full leaves `(x + y) mod b` in `B`.
private theorem reach_mod {a b : ℕ} (hb : 1 ≤ b) :
    ∀ x y, y ≤ b → (jugs a b).CanReach (x, y) (0, (x + y) % b) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hy
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rcases Nat.lt_or_ge y b with h | h
      · rw [Nat.zero_add, Nat.mod_eq_of_lt h]
        exact LTS.CanReach.refl _ _
      · have hyb : y = b := le_antisymm hy h
        subst hyb
        refine reach_step .emptyB ?_
        simp only [move, Nat.zero_add, Nat.mod_self]
        exact LTS.CanReach.refl _ _
    rcases Nat.lt_or_ge y b with h | h
    · refine reach_step .pourAB ?_
      simp only [move]
      have := ih (x - min x (b - y)) (by omega) (y + min x (b - y)) (by omega)
      rwa [show x - min x (b - y) + (y + min x (b - y)) = x + y by omega] at this
    · have hyb : y = b := le_antisymm hy h
      subst hyb
      refine reach_step .emptyB (reach_step .pourAB ?_)
      simp only [move, Nat.sub_zero, Nat.zero_add]
      have := ih (x - min x y) (by omega) (min x y) (by omega)
      rwa [show x - min x y + min x y = x by omega, ← Nat.add_mod_right x y] at this

-- Filling `A` and pouring it into `B` again and again leaves `k a mod b` in `B`.
private theorem reach_mul {a b : ℕ} (hb : 1 ≤ b) :
    ∀ k : ℕ, (jugs a b).CanReach (0, 0) (0, (k * a) % b) := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_mod]
    exact LTS.CanReach.refl _ _
  | succ k ih =>
    obtain ⟨μs, hμs⟩ := ih
    obtain ⟨νs, hνs⟩ := reach_step (a := a) (b := b) (s := (0, (k * a) % b)) .fillA
      (reach_mod hb a ((k * a) % b) (Nat.mod_lt _ (by omega)).le)
    refine ⟨μs ++ νs, LTS.MTr.comp _ hμs ?_⟩
    rwa [show (a + k * a % b) % b = (k + 1) * a % b by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul, Nat.add_comm]] at hνs

-- Every multiple `r < b` of `gcd a b` is the content of `B` in a reachable state.
private theorem reach_B {a b r : ℕ} (hb : 1 ≤ b) (hr : Nat.gcd a b ∣ r) (hrb : r < b) :
    ∃ x, (jugs a b).CanReach (0, 0) (x, r) := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a b)) with hg | hg
  · obtain ⟨q, rfl⟩ := hr
    rw [hg] at hrb ⊢
    have : q = 0 := by
      rcases Nat.eq_zero_or_pos q with h | h
      · exact h
      · exact absurd hrb (not_lt.2 (Nat.le_mul_of_pos_right b h))
    subst this
    refine ⟨0, ?_⟩
    rw [Nat.mul_zero]
    exact LTS.CanReach.refl _ _
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hg
    obtain ⟨q, rfl⟩ := hr
    refine ⟨0, ?_⟩
    have := reach_mul (a := a) hb (m * q)
    rwa [show m * q * a % b = Nat.gcd a b * q by
      rw [show m * q * a = a * m * q by rw [Nat.mul_comm, ← Nat.mul_assoc],
        ← Nat.mod_mul_mod, hm, Nat.mod_eq_of_lt hrb]] at this

-- The jugs with exchanged roles.
private def swapMove : Move → Move
  | .fillA => .fillB
  | .fillB => .fillA
  | .emptyA => .emptyB
  | .emptyB => .emptyA
  | .pourAB => .pourBA
  | .pourBA => .pourAB

-- Exchanging the roles of the jugs exchanges the moves.
private theorem move_swap (a b : ℕ) (μ : Move) (s : ℕ × ℕ) :
    move a b (swapMove μ) s.swap = (move b a μ s).swap := by
  cases μ <;> rfl

-- A plan for the jugs `b` and `a` gives a plan for `a` and `b` with the contents exchanged.
private theorem canReach_swap {a b : ℕ} {s t : ℕ × ℕ} (h : (jugs b a).CanReach s t) :
    (jugs a b).CanReach s.swap t.swap := by
  obtain ⟨μs, hμs⟩ := h
  induction hμs with
  | refl => exact LTS.CanReach.refl _ _
  | @stepL s1 μ s2 μs s3 htr _ ih =>
    refine reach_step (swapMove μ) ?_
    rw [move_swap]
    have htr' : s2 = move b a μ s1 := htr
    rw [← htr']
    exact ih

/-- **For jugs of capacities $a, b \ge 1$, both empty at the start, where a move fills a jug,
empties a jug, or pours one jug into the other until the first is empty or the second is full, an
amount $c$, $c = 0$ included, is the content of a jug in some reachable state if and only if
$\gcd(a, b)$ divides $c$ and $c \le \max(a, b)$.** For $a, b \ge 1$ and every natural number $c$,
some state $(x, y)$ reachable from $(0, 0)$ has $x = c$ or $y = c$ exactly when $\gcd(a, b) \mid c$
and $c \le \max(a, b)$.

Source: in substance, P. Boldi, M. Santini and S. Vigna, *Measuring with jugs*, Theoretical Computer
Science 282 (2002); derived here: this statement. -/
theorem measurable_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (c : ℕ) :
    (∃ s, (jugs a b).CanReach (0, 0) s ∧ (s.1 = c ∨ s.2 = c)) ↔
      Nat.gcd a b ∣ c ∧ c ≤ max a b := by
  constructor
  · rintro ⟨⟨x, y⟩, hs, hc⟩
    obtain ⟨hx, hy, hgx, hgy, -⟩ := reachable_facts hs
    rcases hc with rfl | rfl
    · exact ⟨hgx, le_max_of_le_left hx⟩
    · exact ⟨hgy, le_max_of_le_right hy⟩
  · rintro ⟨hg, hc⟩
    rcases Nat.lt_or_ge c b with hcb | hcb
    · obtain ⟨x, hx⟩ := reach_B hb hg hcb
      exact ⟨(x, c), hx, Or.inr rfl⟩
    rcases Nat.eq_or_lt_of_le hcb with hbc | hcb'
    · exact ⟨(0, b), reach_step .fillB (LTS.CanReach.refl _ _), Or.inr hbc⟩
    have hca : c ≤ a := by
      rcases le_total a b with h | h
      · rw [max_eq_right h] at hc; omega
      · rwa [max_eq_left h] at hc
    rcases Nat.lt_or_ge c a with hca' | hca'
    · obtain ⟨y, hy⟩ := reach_B (a := b) (b := a) ha (by rwa [Nat.gcd_comm]) hca'
      exact ⟨(c, y), canReach_swap hy, Or.inl rfl⟩
    · have : c = a := le_antisymm hca hca'
      subst this
      exact ⟨(c, 0), reach_step .fillA (LTS.CanReach.refl _ _), Or.inl rfl⟩

-- The six moves.
private def allMoves : List Move := [.fillA, .fillB, .emptyA, .emptyB, .pourAB, .pourBA]

-- The states reached from the states of `L` in exactly `k` moves; repetitions are removed after
-- each move, not in `L` itself.
private def after (a b : ℕ) : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | L, 0 => L
  | L, k + 1 => after a b (L.flatMap fun s => allMoves.map fun μ => move a b μ s).dedup k

-- The end of a plan of `k` moves is among the states reached in `k` moves.
private theorem mem_after {a b : ℕ} {s t : ℕ × ℕ} {μs : List Move}
    (h : (jugs a b).MTr s μs t) : ∀ L, s ∈ L → t ∈ after a b L μs.length := by
  induction h with
  | refl => intro L hL; exact hL
  | @stepL s1 μ s2 μs s3 htr _ ih =>
    intro L hL
    apply ih
    rw [List.mem_dedup, List.mem_flatMap]
    refine ⟨s1, hL, List.mem_map.2 ⟨μ, by cases μ <;> simp [allMoves], htr.symm⟩⟩

/-- **With jugs of $3$ and $5$ litres, both empty at the start, where a move fills a jug, empties a
jug, or pours one jug into the other until the first is empty or the second is full, the least
number of moves that puts $4$ litres in a jug is $6$.** Some sequence of $6$ moves from $(0, 0)$
reaches a state with $4$ litres in one of the jugs, and no shorter sequence does.

Source: derived here. -/
theorem least_moves_three_five :
    IsLeast {k | ∃ (μs : List Move) (s : ℕ × ℕ), μs.length = k ∧ (jugs 3 5).MTr (0, 0) μs s ∧
      (s.1 = 4 ∨ s.2 = 4)} 6 := by
  refine ⟨⟨[.fillB, .pourBA, .emptyA, .pourBA, .fillB, .pourBA], (3, 4), rfl, ?_, Or.inr rfl⟩, ?_⟩
  · exact .stepL rfl (.stepL rfl (.stepL rfl (.stepL rfl (.stepL rfl (.stepL rfl .refl)))))
  · rintro k ⟨μs, s, rfl, hμs, hs⟩
    by_contra hlt
    have hk : μs.length < 6 := by omega
    have hmem := mem_after hμs [(0, 0)] (List.mem_singleton_self _)
    have hcheck : ∀ k, k < 6 → ∀ t ∈ after 3 5 [(0, 0)] k, ¬ (t.1 = 4 ∨ t.2 = 4) := by
      decide +kernel
    exact hcheck _ hk s hmem hs

end Cslib.Planning.WaterJugs
