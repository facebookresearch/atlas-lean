/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Relation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Set.Infinite

/-!
# When the chip-firing game on a connected graph ends and when it never ends

Chips lie on the vertices of a finite simple graph. A vertex of positive degree that holds at least
as many chips as its degree may fire: it sends one chip to each of its neighbors. The game ends when
no vertex can fire. On a connected graph with $n \ge 2$ vertices and $m$ edges, from every start
with more than $2m - n$ chips no play ends, since a final position holds at most $\deg v - 1$ chips
at each vertex $v$. From every start with fewer than $m$ chips every play is finite: in an infinite
play every vertex fires infinitely often, and each edge then keeps a chip at the endpoint that fired
last before the other.

**Setting.** Graphs are Mathlib's simple graphs on a finite set of vertices, connected in the sense
of `SimpleGraph.Connected`; a position gives a number of chips to each vertex. A vertex of degree
$0$ never fires; on a connected graph with at least two vertices every vertex has positive degree.

* `fire`, `Fires`: firing a vertex, and the moves of the game.
* `sum_fire`: firing keeps the number of chips.
* `exists_fires`: on a connected graph with at least two vertices, from every start with more than
  $2m - n$ chips no play ends.
* `not_infinite_play`: on a connected graph, from every start with fewer than $m$ chips every play
  is finite.

## References

* A. Björner, L. Lovász and P. W. Shor, *Chip-firing games on graphs*, European Journal of
  Combinatorics 12 (1991).
-/

@[expose] public section

namespace MetaMathlibExt.ChipFiring

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Firing a vertex: it sends one chip to each of its neighbors.** For a position $c$, giving a
number of chips to each vertex, and a vertex $v$, the position in which $v$ holds $c(v) - \deg v$
chips, each neighbor $w$ of $v$ holds $c(w) + 1$ and every other vertex keeps its chips. The
subtraction is that of natural numbers; it is exact when $v$ holds at least $\deg v$ chips.

Source: the rule of A. Björner, L. Lovász and P. W. Shor, *Chip-firing games on graphs*, European
Journal of Combinatorics 12 (1991); introduced here as notation. -/
def fire (c : V → ℕ) (v : V) : V → ℕ :=
  fun w => if w = v then c v - G.degree v else if G.Adj v w then c w + 1 else c w

/-- **A move of the chip-firing game: a vertex of positive degree that holds at least as many chips
as its degree fires.** The position $c'$ follows $c$ when some vertex $v$ with $0 < \deg v \le c(v)$
fires in $c$ and gives $c'$.

Source: the rule of A. Björner, L. Lovász and P. W. Shor, *Chip-firing games on graphs*, European
Journal of Combinatorics 12 (1991); introduced here as notation. -/
def Fires (c c' : V → ℕ) : Prop := ∃ v, 0 < G.degree v ∧ G.degree v ≤ c v ∧ c' = fire G c v

/-- **Firing keeps the number of chips.** For a position $c$ and a vertex $v$ that holds at least
$\deg v$ chips, firing $v$ leaves the total number of chips unchanged.

Source: derived here. -/
theorem sum_fire {c : V → ℕ} {v : V} (h : G.degree v ≤ c v) :
    ∑ w, fire G c v w = ∑ w, c w := by
  have hsplit : ∀ f : V → ℕ, ∑ w, f w = f v + ∑ w ∈ univ.erase v, f w := fun f =>
    (add_sum_erase _ _ (mem_univ v)).symm
  rw [hsplit (fire G c v), hsplit c]
  have hnb : ∑ w ∈ univ.erase v, fire G c v w =
      ∑ w ∈ univ.erase v, c w + #(G.neighborFinset v) := by
    rw [card_eq_sum_ones, ← sum_filter_add_sum_filter_not (univ.erase v) (G.Adj v),
      ← sum_filter_add_sum_filter_not (univ.erase v) (G.Adj v) (f := c)]
    have h1 : (univ.erase v).filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
    rw [h1]
    have e1 : ∑ w ∈ G.neighborFinset v, fire G c v w = ∑ w ∈ G.neighborFinset v, (c w + 1) :=
      sum_congr rfl fun w hw => by
        rw [mem_neighborFinset] at hw
        simp [fire, (G.ne_of_adj hw).symm, hw]
    have e2 : ∑ w ∈ (univ.erase v).filter (fun w => ¬ G.Adj v w), fire G c v w =
        ∑ w ∈ (univ.erase v).filter (fun w => ¬ G.Adj v w), c w :=
      sum_congr rfl fun w hw => by
        simp only [mem_filter, mem_erase] at hw
        simp [fire, hw.1.1, hw.2]
    rw [e1, e2, sum_add_distrib]
    omega
  rw [hnb, card_neighborFinset_eq_degree]
  simp only [fire, ite_true]
  omega

-- Firing keeps the number of chips.
private theorem sum_eq_of_reflTransGen {c c' : V → ℕ} (h : Relation.ReflTransGen (Fires G) c c') :
    ∑ w, c' w = ∑ w, c w := by
  induction h with
  | refl => rfl
  | tail _ hf ih =>
    obtain ⟨v, -, hv, rfl⟩ := hf
    rw [sum_fire G hv, ih]

/-- **On a connected finite simple graph with $n \ge 2$ vertices and $m$ edges, from every start
with more than $2m - n$ chips no play ends.** Every position reached from such a start by moves of
the game has a vertex that can fire. The difference $2m - n$ is taken in the natural numbers; on a
connected graph $m \ge n - 1$ and $n \ge 2$ give $2m \ge n$, so it is exact.

Source: in substance, A. Björner, L. Lovász and P. W. Shor, *Chip-firing games on graphs*,
European Journal of Combinatorics 12 (1991). Derived here: this statement. -/
theorem exists_fires (hG : G.Connected) [Nontrivial V] {c : V → ℕ}
    (hc : 2 * #G.edgeFinset - Fintype.card V < ∑ v, c v) :
    ∀ c', Relation.ReflTransGen (Fires G) c c' → ∃ c'', Fires G c' c'' := by
  intro c' hc'
  by_contra hno
  simp only [not_exists] at hno
  -- every vertex has a neighbor
  have hpos : ∀ v, 1 ≤ G.degree v := fun v => by
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hG.preconnected v w
    rcases p with _ | ⟨hadj, -⟩
    · exact absurd rfl hw
    · exact G.degree_pos_iff_exists_adj v |>.2 ⟨_, hadj⟩
  have hlt : ∀ v, c' v < G.degree v := fun v => by
    by_contra h
    exact hno _ ⟨v, hpos v, not_lt.1 h, rfl⟩
  have hsum : ∑ v, c' v + Fintype.card V ≤ 2 * #G.edgeFinset := by
    rw [← sum_degrees_eq_twice_card_edges, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_le_sum fun v _ => hlt v
  rw [sum_eq_of_reflTransGen G hc'] at hsum
  omega

/-- **On a connected finite simple graph with $m$ edges, from every start with fewer than $m$ chips
every play is finite.** No infinite sequence of positions begins with such a start and follows a
move of the game at every step.

Source: in substance, A. Björner, L. Lovász and P. W. Shor, *Chip-firing games on graphs*,
European Journal of Combinatorics 12 (1991). Derived here: this statement. -/
theorem not_infinite_play (hG : G.Connected) {c : V → ℕ} (hc : ∑ v, c v < #G.edgeFinset) :
    ¬ ∃ s : ℕ → V → ℕ, s 0 = c ∧ ∀ t, Fires G (s t) (s (t + 1)) := by
  rintro ⟨s, hs0, hs⟩
  choose f hpos hdeg hstep using hs
  -- the number of chips stays the same, so every vertex holds at most that many
  have hsum : ∀ t, ∑ w, s t w = ∑ w, c w := by
    intro t
    induction t with
    | zero => rw [hs0]
    | succ t ih => rw [hstep t, sum_fire G (hdeg t), ih]
  have hle : ∀ t w, s t w ≤ ∑ w, c w := fun t w =>
    (hsum t) ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
  -- while `u` does not fire, it keeps its chips and gains one for each firing neighbor
  have gain : ∀ u t₀ k, (∀ j < k, f (t₀ + j) ≠ u) →
      s t₀ u + ∑ j ∈ range k, (if G.Adj (f (t₀ + j)) u then 1 else 0) ≤ s (t₀ + k) u := by
    intro u t₀ k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih fun j hj => hk j (by omega)
      have hne := hk k (by omega)
      rw [sum_range_succ, ← add_assoc, show t₀ + (k + 1) = t₀ + k + 1 by omega, hstep]
      by_cases hadj : G.Adj (f (t₀ + k)) u
      · simp only [fire, Ne.symm hne, ite_false, hadj, ite_true]
        omega
      · simp only [fire, Ne.symm hne, ite_false, hadj]
        omega
  -- a vertex that fires infinitely often makes each neighbor fire infinitely often
  have spread : ∀ v w, (∀ T, ∃ t ≥ T, f t = v) → G.Adj v w → ∀ T, ∃ t ≥ T, f t = w := by
    intro v w hv hvw
    by_contra hw
    simp only [not_forall, not_exists, not_and] at hw
    obtain ⟨T, hT⟩ := hw
    have many : ∀ m, ∃ k, m ≤ ∑ j ∈ range k, (if G.Adj (f (T + j)) w then 1 else 0) := by
      intro m
      induction m with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ m ih =>
        obtain ⟨k, hk⟩ := ih
        obtain ⟨t, ht, hft⟩ := hv (T + k)
        refine ⟨t - T + 1, ?_⟩
        rw [← sum_range_add_sum_Ico _ (show k ≤ t - T + 1 by omega)]
        have : 1 ≤ ∑ j ∈ Ico k (t - T + 1), (if G.Adj (f (T + j)) w then 1 else 0) := by
          refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _)
            (mem_Ico.2 (show k ≤ t - T ∧ t - T < t - T + 1 by omega)))
          rw [show T + (t - T) = t by omega, hft]
          simp [hvw]
        omega
    obtain ⟨k, hk⟩ := many (∑ w, c w + 1)
    have h1 := gain w T k fun j _ => hT (T + j) (by omega)
    have h2 := hle (T + k) w
    omega
  -- some vertex fires infinitely often, hence every vertex does
  obtain ⟨v₀, hv₀⟩ := Finite.exists_infinite_fiber f
  have io₀ : ∀ T, ∃ t ≥ T, f t = v₀ := by
    intro T
    obtain ⟨t, ht, hTt⟩ := (Set.infinite_coe_iff.1 hv₀).exists_gt T
    exact ⟨t, hTt.le, ht⟩
  have walk : ∀ u w (p : G.Walk u w), (∀ T, ∃ t ≥ T, f t = u) → ∀ T, ∃ t ≥ T, f t = w := by
    intro u w p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (spread _ _ hu h)
  have io : ∀ w T, ∃ t ≥ T, f t = w := fun w =>
    walk v₀ w (hG.preconnected v₀ w).some io₀
  -- a time by which every vertex has fired, and the last firing of each vertex before it
  choose τ hτ using fun w => io w 0
  set T' := univ.sup τ + 1 with hT'
  have hτT : ∀ w, τ w < T' := fun w => Nat.lt_succ_of_le (le_sup (mem_univ w))
  have hne : ∀ w, ((range T').filter fun t => f t = w).Nonempty := fun w =>
    ⟨τ w, mem_filter.2 ⟨mem_range.2 (hτT w), (hτ w).2⟩⟩
  set last : V → ℕ := fun w => ((range T').filter fun t => f t = w).max' (hne w) with hlast
  have last_mem : ∀ w, last w < T' ∧ f (last w) = w := fun w => by
    have := max'_mem _ (hne w)
    simp only [mem_filter, mem_range] at this
    exact this
  have last_max : ∀ w t, last w < t → t < T' → f t ≠ w := fun w t h1 h2 h3 =>
    absurd (le_max' _ t (mem_filter.2 ⟨mem_range.2 h2, h3⟩)) (not_le.2 h1)
  have last_inj : ∀ a b, last a = last b → a = b := fun a b h => by
    rw [← (last_mem a).2, ← (last_mem b).2, h]
  -- each vertex holds a chip from every neighbor that fired after it
  have hold : ∀ u, #((G.neighborFinset u).filter fun w => last u < last w) ≤ s T' u := by
    intro u
    have hg := gain u (last u + 1) (T' - (last u + 1)) fun j hj =>
      last_max u _ (by omega) (by omega)
    rw [show last u + 1 + (T' - (last u + 1)) = T' by have := (last_mem u).1; omega] at hg
    refine le_trans ?_ (le_trans (Nat.le_add_left _ _) hg)
    rw [← card_filter]
    refine card_le_card_of_injOn (fun w => last w - (last u + 1)) (fun w hw => ?_) ?_
    · simp only [coe_filter, mem_neighborFinset, Set.mem_ofPred_eq] at hw
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      have := (last_mem w).1
      refine ⟨by omega, ?_⟩
      rw [show last u + 1 + (last w - (last u + 1)) = last w by omega, (last_mem w).2]
      exact hw.1.symm
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      exact last_inj a b (by simp only at hab; omega)
  -- every edge is counted once, at the endpoint that fired last before the other
  have count : ∑ u, #((G.neighborFinset u).filter fun w => last u < last w) = #G.edgeFinset := by
    have h1 : ∑ u, #((G.neighborFinset u).filter fun w => last u < last w) =
        #((univ ×ˢ univ).filter fun p : V × V => G.Adj p.1 p.2 ∧ last p.1 < last p.2) := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun u _ => ?_
      rw [card_filter, neighborFinset_eq_filter, sum_filter]
      refine sum_congr rfl fun w _ => ?_
      by_cases h : G.Adj u w <;> simp [h]
    rw [h1]
    refine card_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
      (fun e he => ?_)
    · simp only [mem_filter, mem_product, mem_univ, true_and] at hp
      exact (mem_edgeFinset).2 hp.1
    · simp only [mem_filter, mem_product, mem_univ, true_and] at hp hq
      rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rw [h1, h2] at hp
        omega
    · induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        have hab : last a ≠ last b := fun h => G.ne_of_adj he (last_inj a b h)
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), by simp [he, h], rfl⟩
        · exact ⟨(b, a), by simp [he.symm, h], Sym2.eq_swap⟩
  have := sum_le_sum fun u (_ : u ∈ univ) => hold u
  rw [count, hsum T'] at this
  omega

end MetaMathlibExt.ChipFiring
