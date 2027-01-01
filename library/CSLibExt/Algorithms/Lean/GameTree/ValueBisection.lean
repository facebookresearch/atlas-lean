/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.KnuthMooreLowerBound
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Finding the minimax value by bisection with narrow alpha-beta searches

**Question.** Alpha-beta pruning with a narrow window $[a, b]$ cuts more of a game tree than with
the full window, but it only tells whether the minimax value lies below $a$, inside the window or
above $b$. Bisection turns such tests into the value: how many searches does it need?

**Setting.** A game tree with values in a bounded linear order, with the least element $\bot$ and
the greatest element $\top$. Its candidates are the distinct values among $\bot$, $\top$ and the
leaves, $c_0 < c_1 < \dots < c_{m-1}$; the minimax value is one of them. Bisection keeps indices
$i \le j$ with $c_i \le v \le c_j$, where $v$ is the minimax value. While $i < j$ it runs
alpha-beta pruning with the window $[c_{\mathrm{mid}}, c_{\mathrm{mid}+1}]$ of two adjacent
candidates, $\mathrm{mid} = \lfloor (i + j)/2 \rfloor$, and goes on with $[i, \mathrm{mid}]$ if the
returned value is at most $c_{\mathrm{mid}}$, with $[\mathrm{mid} + 1, j]$ otherwise.

* `candidates`, `candidateList`: the candidates, as a finite set and in increasing order
  (`sortedLT_candidateList`, `mem_candidateList`, `length_candidateList`).
* `bisect`, `valueBisection`: the bisection, which returns a value and the number of searches.
* `valueBisection_value`: it returns the minimax value.
* `valueBisection_searches_le`: with at most $\lceil \log_2 m \rceil$ searches, $m$ the number of
  distinct values among the leaves, $\bot$ and $\top$.
* `valueBisection_time_le`: and with at most $\lceil \log_2 m \rceil$ times the number of leaves as
  leaf evaluations in total.

**Reading.** The test decides because no candidate lies strictly between $c_{\mathrm{mid}}$ and
$c_{\mathrm{mid}+1}$: alpha-beta pruning returns a value at most $c_{\mathrm{mid}}$ exactly when
the minimax value is at most $c_{\mathrm{mid}}$. On one tree bisection evaluates fewer leaves than
alpha-beta pruning with the full window, on another it evaluates more (tests).

## References

* A. Plaat, J. Schaeffer, W. Pijls and A. de Bruin, *Best-first fixed-depth minimax algorithms*,
  Artificial Intelligence 87 (1996).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

universe u

variable {α : Type u} [LinearOrder α] [BoundedOrder α]

/-- **The candidate values of a game tree with values in a bounded linear order.** The finite set
of the values $\bot$, $\top$ and the values of the leaves of the tree. The minimax value of the
tree, for either player to move, is one of them.

Source: introduced here, as notation. -/
def candidates (t : GameTree α) : Finset α := (⊥ :: ⊤ :: leafValues t).toFinset

/-- **The candidate values of a game tree with values in a bounded linear order, in increasing
order.** The list of the distinct values among $\bot$, $\top$ and the values of the leaves of the
tree, sorted by insertion. It holds the elements of the finite set of candidates, each once, in
increasing order.

Source: introduced here, as notation. -/
def candidateList (t : GameTree α) : List α :=
  ((⊥ :: ⊤ :: leafValues t).dedup).insertionSort (· ≤ ·)

/-- **For a game tree with values in a bounded linear order, the list of candidates is strictly
increasing.** Consecutive entries of the list of the distinct values among $\bot$, $\top$ and the
leaves increase strictly; in particular every candidate appears once.

Source: derived here. -/
theorem sortedLT_candidateList (t : GameTree α) : (candidateList t).SortedLT :=
  (List.pairwise_insertionSort (· ≤ ·) _).sortedLE.sortedLT_of_nodup
    ((List.perm_insertionSort (· ≤ ·) _).nodup_iff.2 (List.nodup_dedup _))

/-- **For a game tree with values in a bounded linear order, the list of candidates holds exactly
the candidates.** A value is in the list of the distinct values among $\bot$, $\top$ and the
leaves exactly when it is in the finite set of candidates.

Source: derived here. -/
theorem mem_candidateList {t : GameTree α} {x : α} : x ∈ candidateList t ↔ x ∈ candidates t := by
  simp [candidateList, candidates, List.mem_insertionSort]

/-- **For a game tree with values in a bounded linear order, the list of candidates has one entry
per candidate.** Its length is the number $m$ of distinct values among $\bot$, $\top$ and the
leaves.

Source: derived here. -/
theorem length_candidateList (t : GameTree α) : (candidateList t).length = (candidates t).card := by
  rw [candidateList, List.length_insertionSort, candidates, List.card_toFinset]

mutual
-- The minimax value of a tree is `⊥`, `⊤` or the value of a leaf.
private theorem minimax_mem : ∀ (p : Bool) (t : GameTree α),
    minimax p t = ⊥ ∨ minimax p t = ⊤ ∨ minimax p t ∈ leafValues t
  | _, .leaf x => Or.inr (Or.inr (by simp [minimax, leafValues]))
  | p, .node ts => by simpa only [minimax, leafValues] using minimaxList_mem p ts

-- The minimax value of a list of trees is `⊥`, `⊤` or the value of one of their leaves.
private theorem minimaxList_mem : ∀ (p : Bool) (ts : List (GameTree α)),
    minimaxList p ts = ⊥ ∨ minimaxList p ts = ⊤ ∨ minimaxList p ts ∈ leafValuesList ts
  | true, [] => Or.inl rfl
  | false, [] => Or.inr (Or.inl rfl)
  | true, t :: ts => by
      have h1 := minimax_mem false t
      have h2 := minimaxList_mem true ts
      simp only [minimaxList, leafValuesList, List.mem_append]
      rcases max_choice (minimax false t) (minimaxList true ts) with h | h <;> rw [h] <;> tauto
  | false, t :: ts => by
      have h1 := minimax_mem true t
      have h2 := minimaxList_mem false ts
      simp only [minimaxList, leafValuesList, List.mem_append]
      rcases min_choice (minimax true t) (minimaxList false ts) with h | h <;> rw [h] <;> tauto
end

-- The minimax value is in the list of candidates.
private theorem minimax_mem_candidateList (p : Bool) (t : GameTree α) :
    minimax p t ∈ candidateList t := by
  rw [mem_candidateList, candidates, List.mem_toFinset]
  rcases minimax_mem p t with h | h | h <;> simp [h]

/-- **Bisection on the candidates, for a game tree with values in a bounded linear order.** Given
the player $p$ to move, a game tree $t$, a list $c$ of values (read as $c_0, c_1, \dots$, with
$\bot$ past its end), a fuel and indices $i, j$: if the fuel is $0$ or $i \ge j$, it returns
$c_i$ and the count $0$ without any search. Otherwise, with
$\mathrm{mid} = \lfloor (i + j)/2 \rfloor$, it runs alpha-beta pruning on $t$ for $p$ with
the window $[c_{\mathrm{mid}}, c_{\mathrm{mid}+1}]$; if the returned value is at most
$c_{\mathrm{mid}}$ it goes on with $i$ and $\mathrm{mid}$, otherwise with $\mathrm{mid} + 1$
and $j$, with one unit of fuel less, and adds one to the count of searches. Its cost is the
total cost of the searches, one unit per evaluated leaf. Each search makes $j - i$ smaller, so a
fuel of at least $j - i$ is never spent; the fuel only makes the recursion structural.

Source: in substance, A. Plaat, J. Schaeffer, W. Pijls and A. de Bruin, *Best-first fixed-depth
minimax algorithms*, Artificial Intelligence 87 (1996), for a driver of narrow alpha-beta searches
by bisection; this form is introduced here. -/
def bisect (p : Bool) (t : GameTree α) (c : List α) : ℕ → ℕ → ℕ → TimeM ℕ (α × ℕ)
  | 0, lo, _ => pure (c.getD lo ⊥, 0)
  | fuel + 1, lo, up =>
    if lo < up then
      alphaBeta p (c.getD ((lo + up) / 2) ⊥) (c.getD ((lo + up) / 2 + 1) ⊥) t >>= fun v =>
        (if v ≤ c.getD ((lo + up) / 2) ⊥ then bisect p t c fuel lo ((lo + up) / 2)
          else bisect p t c fuel ((lo + up) / 2 + 1) up) >>= fun r => pure (r.1, r.2 + 1)
    else pure (c.getD lo ⊥, 0)

/-- **Value bisection, for a game tree with values in a bounded linear order.** For the player $p$
to move and a game tree $t$ with $m$ candidates $c_0 < \dots < c_{m-1}$, the bisection between the
indices $0$ and $m - 1$, with the fuel $m$. It returns a value and the number of alpha-beta
searches it ran.

Source: in substance, A. Plaat, J. Schaeffer, W. Pijls and A. de Bruin, *Best-first fixed-depth
minimax algorithms*, Artificial Intelligence 87 (1996), for a driver of narrow alpha-beta searches
by bisection; this form is introduced here. -/
def valueBisection (p : Bool) (t : GameTree α) : TimeM ℕ (α × ℕ) :=
  bisect p t (candidateList t) (candidateList t).length 0 ((candidateList t).length - 1)

-- The bisection between the candidates of indices `lo ≤ up` returns the minimax value with at
-- most `⌈log₂ (up + 1 − lo)⌉` searches, each costing at most the number of leaves.
private theorem bisect_spec (p : Bool) (t : GameTree α) {c : List α} (hc : c.SortedLT)
    (hv : minimax p t ∈ c) :
    ∀ (fuel lo up : ℕ), lo ≤ up → up < c.length → up - lo ≤ fuel → c.getD lo ⊥ ≤ minimax p t →
      minimax p t ≤ c.getD up ⊥ →
      (bisect p t c fuel lo up).ret.1 = minimax p t ∧
      (bisect p t c fuel lo up).ret.2 ≤ Nat.clog 2 (up + 1 - lo) ∧
      (bisect p t c fuel lo up).time ≤ (bisect p t c fuel lo up).ret.2 * leaves t := by
  have hlt : ∀ a b, a < b → b < c.length → c.getD a ⊥ < c.getD b ⊥ := fun a b hab hb => by
    rw [List.getD_eq_getElem _ _ (hab.trans hb), List.getD_eq_getElem _ _ hb]
    exact List.sortedLT_iff_getElem_lt_getElem_of_lt.1 hc hab
  have hle : ∀ a b, a ≤ b → b < c.length → c.getD a ⊥ ≤ c.getD b ⊥ := fun a b hab hb => by
    rcases hab.lt_or_eq with h | rfl
    · exact (hlt a b h hb).le
    · exact le_rfl
  obtain ⟨q, hq, hcq⟩ : ∃ q, ∃ hq : q < c.length, c[q] = minimax p t := List.mem_iff_getElem.1 hv
  have hcq' : c.getD q ⊥ = minimax p t := by rw [List.getD_eq_getElem _ _ hq, hcq]
  -- at the end of the bisection the two bounds meet
  have hend : ∀ lo up, lo ≤ up → ¬ lo < up → c.getD lo ⊥ ≤ minimax p t → minimax p t ≤ c.getD up ⊥ →
      c.getD lo ⊥ = minimax p t := fun lo up hlu hnot hlo hup => by
    obtain rfl : lo = up := le_antisymm hlu (not_lt.1 hnot)
    exact le_antisymm hlo hup
  intro fuel
  induction fuel with
  | zero =>
    intro lo up hlu _ hfuel hlo hup
    have hnot : ¬ lo < up := by omega
    simp only [bisect, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hend lo up hlu hnot hlo hup, Nat.zero_le _, Nat.zero_le _⟩
  | succ fuel ih =>
    intro lo up hlu hup hfuel hlo hvup
    by_cases h : lo < up
    swap
    · simp only [bisect, h, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      exact ⟨hend lo up hlu h hlo hvup, Nat.zero_le _, Nat.zero_le _⟩
    set mid := (lo + up) / 2 with hmid
    have hm1 : lo ≤ mid := by omega
    have hm2 : mid < up := by omega
    have hab : c.getD mid ⊥ < c.getD (mid + 1) ⊥ := hlt _ _ (by omega) (by omega)
    have htime := alphaBeta_time_le p (c.getD mid ⊥) (c.getD (mid + 1) ⊥) t
    have hclog : Nat.clog 2 (up + 1 - lo) = Nat.clog 2 ((up + 1 - lo + 2 - 1) / 2) + 1 :=
      Nat.clog_of_two_le (by norm_num) (by omega)
    have hstep : bisect p t c (fuel + 1) lo up =
        (alphaBeta p (c.getD mid ⊥) (c.getD (mid + 1) ⊥) t >>= fun v =>
          (if v ≤ c.getD mid ⊥ then bisect p t c fuel lo mid
            else bisect p t c fuel (mid + 1) up) >>= fun r => pure (r.1, r.2 + 1)) := by
      rw [bisect, ite_eq_left h]
    rw [hstep]
    by_cases hvm : minimax p t ≤ c.getD mid ⊥
    · have hr := alphaBeta_le_of_minimax_le hab hvm
      obtain ⟨h1, h2, h3⟩ := ih lo mid hm1 (by omega) (by omega) hlo hvm
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, hr,
        ↓reduceIte, add_zero]
      refine ⟨h1, ?_, ?_⟩
      · rw [hclog]
        exact Nat.add_le_add_right (h2.trans (Nat.clog_mono_right 2 (by omega))) 1
      · rw [add_mul, one_mul]
        linarith
    · have hmq : mid < q := by
        by_contra hqm
        exact hvm (hcq' ▸ hle q mid (not_lt.1 hqm) (by omega))
      have hv1 : c.getD (mid + 1) ⊥ ≤ minimax p t := hcq' ▸ hle (mid + 1) q hmq hq
      have hr : ¬ (alphaBeta p (c.getD mid ⊥) (c.getD (mid + 1) ⊥) t).ret ≤ c.getD mid ⊥ :=
        fun hr => (hab.trans_le (le_alphaBeta_of_le_minimax hab hv1)).not_ge hr
      obtain ⟨h1, h2, h3⟩ := ih (mid + 1) up (by omega) hup (by omega) hv1 hvup
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, hr,
        ↓reduceIte, add_zero]
      refine ⟨h1, ?_, ?_⟩
      · rw [hclog]
        exact Nat.add_le_add_right (h2.trans (Nat.clog_mono_right 2 (by omega))) 1
      · rw [add_mul, one_mul]
        linarith

-- The bisection over all the candidates satisfies the three bounds.
private theorem valueBisection_spec (p : Bool) (t : GameTree α) :
    (valueBisection p t).ret.1 = minimax p t ∧
      (valueBisection p t).ret.2 ≤ Nat.clog 2 (candidates t).card ∧
      (valueBisection p t).time ≤ (valueBisection p t).ret.2 * leaves t := by
  have hv := minimax_mem_candidateList p t
  have hc := sortedLT_candidateList t
  set c := candidateList t with hcdef
  obtain ⟨q, hq, hcq⟩ : ∃ q, ∃ hq : q < c.length, c[q] = minimax p t := List.mem_iff_getElem.1 hv
  have hpos : 0 < c.length := lt_of_le_of_lt (Nat.zero_le q) hq
  have hle : ∀ a b, a ≤ b → b < c.length → c.getD a ⊥ ≤ c.getD b ⊥ := fun a b hab hb => by
    rw [List.getD_eq_getElem _ _ (lt_of_le_of_lt hab hb), List.getD_eq_getElem _ _ hb]
    exact (List.SortedLT.sortedLE hc |> List.sortedLE_iff_getElem_le_getElem_of_le.1) hab
  have hcq' : c.getD q ⊥ = minimax p t := by rw [List.getD_eq_getElem _ _ hq, hcq]
  have h := bisect_spec p t hc hv c.length 0 (c.length - 1) (Nat.zero_le _) (by omega) (by omega)
    (hcq' ▸ hle 0 q (Nat.zero_le q) hq) (hcq' ▸ hle q (c.length - 1) (by omega) (by omega))
  rw [show c.length - 1 + 1 - 0 = c.length by omega] at h
  rw [← length_candidateList]
  exact h

/-- **For a game tree with values in a bounded linear order, value bisection returns the minimax
value.** For either player $p$ to move, the bisection over the candidates, with alpha-beta
searches whose windows join two adjacent candidates, returns the minimax value of the tree for
$p$.

Source: in substance, A. Plaat, J. Schaeffer, W. Pijls and A. de Bruin, *Best-first fixed-depth
minimax algorithms*, Artificial Intelligence 87 (1996), for a driver of narrow alpha-beta
searches by bisection; the windows on adjacent candidates are derived here. -/
theorem valueBisection_value (p : Bool) (t : GameTree α) :
    (valueBisection p t).ret.1 = minimax p t :=
  (valueBisection_spec p t).1

/-- **For a game tree with values in a bounded linear order, value bisection runs at most
$\lceil \log_2 m \rceil$ searches, $m$ the number of distinct values among the leaves, $\bot$ and
$\top$.** For either player $p$ to move, the number of alpha-beta searches run by the bisection
over the candidates is at most $\lceil \log_2 m \rceil$.

Source: in substance, A. Plaat, J. Schaeffer, W. Pijls and A. de Bruin, *Best-first fixed-depth
minimax algorithms*, Artificial Intelligence 87 (1996); the bound is derived here. -/
theorem valueBisection_searches_le (p : Bool) (t : GameTree α) :
    (valueBisection p t).ret.2 ≤ Nat.clog 2 (candidates t).card :=
  (valueBisection_spec p t).2.1

/-- **For a game tree with values in a bounded linear order, value bisection evaluates at most
$\lceil \log_2 m \rceil$ times the number of leaves, $m$ the number of distinct values among the
leaves, $\bot$ and $\top$.** For either player $p$ to move, the total number of leaf evaluations
of the searches of the bisection over the candidates is at most $\lceil \log_2 m \rceil$ times
the number of leaves of the tree: each search evaluates at most every leaf once.

Source: in substance, A. Plaat, J. Schaeffer, W. Pijls and A. de Bruin, *Best-first fixed-depth
minimax algorithms*, Artificial Intelligence 87 (1996); the bound is derived here. -/
theorem valueBisection_time_le (p : Bool) (t : GameTree α) :
    (valueBisection p t).time ≤ Nat.clog 2 (candidates t).card * leaves t :=
  (valueBisection_spec p t).2.2.trans
    (Nat.mul_le_mul_right _ (valueBisection_spec p t).2.1)

end Cslib.Algorithms.Lean.AlphaBeta
