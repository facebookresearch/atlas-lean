/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity

/-!
# How many coins a balance can search for a false coin that may be heavier or lighter

Among $N$ coins one is false, heavier or lighter than the others, which all weigh the same. A
balance compares two pans; each weighing may depend on the outcomes of the earlier ones, and after
$n$ weighings one must name the false coin and say whether it is heavier or lighter. If this
succeeds for every false coin and both signs, with $N \ge 1$ and two disjoint pans of equally many
coins in every weighing, then $2N + 3 \le 3^n$: at most $(3^n - 3)/2$ coins. With $12$ coins and $3$
weighings the bound is attained (test).

**Setting.** The coins are $0, \dots, N - 1$, and a possibility is a pair (coin, heavier or not).
A weighing is a pair of finite sets of coins, the left and the right pan, and its outcome is
`Ordering.gt` when the left pan is heavier, `Ordering.lt` when the right pan is heavier, and
`Ordering.eq` when the pans balance. A strategy chooses the next weighing from the list of the
outcomes so far.

* `weigh`: the outcome of a weighing for a possibility.
* `history`: the outcomes of the first $t$ weighings of a strategy for a possibility.
* `two_mul_add_three_le`: for $N\ge1$, a successful strategy of $n$ weighings with disjoint,
  equally sized pans has $2N+3\le3^n$.

## References

* F. J. Dyson, *The problem of the pennies*, The Mathematical Gazette 30 (1946).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CoinWeighing

open Finset

variable {N : ℕ}

/-- **The outcome of a weighing when a given coin is false.** For a weighing with left pan $L$ and
right pan $R$, finite sets of coins, and the possibility that coin $i$ is false, heavier if $b$ is
true and lighter otherwise: if $i \in L$ the outcome is left heavier when $b$ and right heavier
otherwise; if $i \notin L$ and $i \in R$ it is right heavier when $b$ and left heavier otherwise;
else the pans balance. The formula is defined for every pair of sets, with left-pan priority; it
models a balance for disjoint, equally sized pans. Left heavier, right heavier and balance are
$\mathrm{gt}$, $\mathrm{lt}$ and $\mathrm{eq}$ of the type of comparisons.

Source: introduced here as notation. -/
def weigh (w : Finset (Fin N) × Finset (Fin N)) (c : Fin N × Bool) : Ordering :=
  if c.1 ∈ w.1 then (if c.2 then .gt else .lt)
  else if c.1 ∈ w.2 then (if c.2 then .lt else .gt) else .eq

/-- **The outcomes of the first $t$ weighings of a strategy.** For a strategy $\sigma$, which maps
the list of the outcomes so far to the next weighing, and a possibility $c$, the history after $0$
weighings is the empty list, and the history after $t + 1$ weighings is the history after $t$
weighings followed by the outcome for $c$ of the weighing that $\sigma$ chooses from it.

Source: introduced here as notation. -/
def history (σ : List Ordering → Finset (Fin N) × Finset (Fin N)) (c : Fin N × Bool) :
    ℕ → List Ordering
  | 0 => []
  | t + 1 => history σ c t ++ [weigh (σ (history σ c t)) c]

-- The history after `t` weighings has `t` outcomes.
private theorem length_history (σ : List Ordering → Finset (Fin N) × Finset (Fin N))
    (c : Fin N × Bool) (t : ℕ) : (history σ c t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history, ih]

-- The first outcome is that of the first weighing.
private theorem getElem?_history_zero (σ : List Ordering → Finset (Fin N) × Finset (Fin N))
    (c : Fin N × Bool) (t : ℕ) : (history σ c (t + 1))[0]? = some (weigh (σ []) c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history, List.getElem?_append_left (by rw [length_history]; omega), ih]

-- If every weighing balances for the false coin `i` with one sign, it balances with the other.
private theorem history_flip (σ : List Ordering → Finset (Fin N) × Finset (Fin N)) (k : Fin N)
    (b : Bool) : ∀ t, history σ (k, b) t = List.replicate t .eq →
      history σ (k, !b) t = history σ (k, b) t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    rw [history, List.replicate_succ'] at h
    obtain ⟨hrep, hw⟩ := List.append_inj h (by rw [length_history, List.length_replicate])
    have hw' : weigh (σ (history σ (k, b) t)) (k, b) = .eq := by simpa using hw
    have hout : k ∉ (σ (history σ (k, b) t)).1 ∧ k ∉ (σ (history σ (k, b) t)).2 := by
      simp only [weigh] at hw'
      cases b <;> split_ifs at hw' <;> simp_all
    rw [history, history, ih hrep]
    congr 2
    simp [weigh, hout.1, hout.2]

/-- **With $N \ge 1$ coins, a strategy of $n$ weighings, each with two disjoint pans of equally many
coins and chosen from the outcomes so far, whose final answer names the false coin and whether it is
heavier or lighter, succeeds for every possibility only if $2N + 3 \le 3^n$.** For $N \ge 1$, a
strategy $\sigma$ whose every weighing has disjoint pans with equally many coins, and a final answer
computed from the $n$ outcomes that equals $c$ for each of the $2N$ possibilities $c$, we have
$2N + 3 \le 3^n$, so $N \le (3^n - 3)/2$. With $12$ coins and $3$ weighings the bound is attained
(test).

Source: in substance, F. J. Dyson, *The problem of the pennies*, The Mathematical Gazette 30
(1946). Derived here: this statement. -/
theorem two_mul_add_three_le {n : ℕ} (hN : 1 ≤ N)
    (σ : List Ordering → Finset (Fin N) × Finset (Fin N))
    (hσ : ∀ l, Disjoint (σ l).1 (σ l).2 ∧ #(σ l).1 = #(σ l).2)
    (guess : List Ordering → Fin N × Bool) (hguess : ∀ c, guess (history σ c n) = c) :
    2 * N + 3 ≤ 3 ^ n := by
  classical
  -- at least one weighing is needed
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    rcases n with _ | n'
    · exfalso
      have h0 := hguess (⟨0, hN⟩, true)
      have h1 := hguess (⟨0, hN⟩, false)
      simp only [history] at h0 h1
      rw [h0] at h1
      simp at h1
    · exact ⟨n', rfl⟩
  set w := σ [] with hw
  -- the outcomes of a possibility as a function on the weighings
  let F : Fin N × Bool → (Fin (n' + 1) → Ordering) := fun c k =>
    (history σ c (n' + 1)).getD k .eq
  have hF0 : ∀ c, F c 0 = weigh w c := fun c => by
    simp [F, List.getD_eq_getElem?_getD, getElem?_history_zero, hw]
  have hFinj : Function.Injective F := by
    intro c d hcd
    have : history σ c (n' + 1) = history σ d (n' + 1) := by
      apply List.ext_getElem (by rw [length_history, length_history])
      intro k hk1 hk2
      have := congrFun hcd ⟨k, by rw [length_history] at hk1; exact hk1⟩
      simpa [F, List.getD_eq_getElem?_getD, hk1, hk2] using this
    rw [← hguess c, ← hguess d, this]
  have hnoeq : ∀ c, F c ≠ fun _ => .eq := by
    intro c hc
    have hrep : history σ c (n' + 1) = List.replicate (n' + 1) .eq := by
      apply List.ext_getElem (by simp [length_history])
      intro k hk1 hk2
      have := congrFun hc ⟨k, by rw [length_history] at hk1; exact hk1⟩
      simpa [F, List.getD_eq_getElem?_getD, hk1] using this
    obtain ⟨k, b⟩ := c
    have hflip := history_flip σ k b _ hrep
    have h1 := hguess (k, b)
    have h2 := hguess (k, !b)
    rw [hflip, h1] at h2
    cases b <;> simp at h2
  -- the possibilities grouped by the first outcome
  set C : Ordering → Finset (Fin N × Bool) := fun o => univ.filter fun c => weigh w c = o with hC
  have hcount : ∀ o : Ordering,
      #((univ : Finset (Fin (n' + 1) → Ordering)).filter fun f => f 0 = o) = 3 ^ n' := by
    intro o
    have : (univ : Finset (Fin (n' + 1) → Ordering)).filter (fun f => f 0 = o) =
        univ.image (fun g : Fin n' → Ordering => (Fin.cons o g : Fin (n' + 1) → Ordering)) := by
      ext f
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hf
        exact ⟨Fin.tail f, by rw [← hf]; exact Fin.cons_self_tail f⟩
      · rintro ⟨g, rfl⟩
        simp
    rw [this, card_image_of_injective _ (Fin.cons_right_injective (α := fun _ => Ordering) o),
      card_univ]
    rw [Fintype.card_pi_const]
    rfl
  have hbound : ∀ o, #(C o) ≤ 3 ^ n' := by
    intro o
    rw [← hcount o]
    refine card_le_card_of_injOn F (fun c hc => ?_) hFinj.injOn
    simp only [hC, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
    simp [hF0, hc]
  have hboundeq : #(C .eq) + 1 ≤ 3 ^ n' := by
    rw [← hcount .eq]
    have hmem : (fun _ => Ordering.eq) ∈
        (univ : Finset (Fin (n' + 1) → Ordering)).filter (fun f => f 0 = .eq) := by simp
    rw [← card_erase_add_one hmem, Nat.add_le_add_iff_right]
    refine card_le_card_of_injOn F (fun c hc => ?_) hFinj.injOn
    simp only [hC, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
    simp [hF0, hc, hnoeq c]
  have hsum : #(C .lt) + #(C .eq) + #(C .gt) = 2 * N := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N × Bool)))
      (t := (univ : Finset Ordering)) (f := fun c => weigh w c) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    rw [show (univ : Finset Ordering) = {.lt, .eq, .gt} from rfl] at this
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at this
    simp only [hC]
    omega
  have hd := (hσ []).1
  have hk := (hσ []).2
  rw [← hw] at hd hk
  have hgt : #(C .gt) = #w.1 + #w.2 := by
    have : C .gt = w.1 ×ˢ {true} ∪ w.2 ×ˢ {false} := by
      ext ⟨k, b⟩
      have : k ∈ w.1 → k ∉ w.2 := fun h => disjoint_left.1 hd h
      cases b <;> by_cases h1 : k ∈ w.1 <;> by_cases h2 : k ∈ w.2 <;> simp_all [weigh]
    rw [this, card_union_of_disjoint (by simp [disjoint_left]), card_product, card_product,
      card_singleton, card_singleton, mul_one, mul_one]
  have hlt : #(C .lt) = #w.1 + #w.2 := by
    have : C .lt = w.1 ×ˢ {false} ∪ w.2 ×ˢ {true} := by
      ext ⟨k, b⟩
      have : k ∈ w.1 → k ∉ w.2 := fun h => disjoint_left.1 hd h
      cases b <;> by_cases h1 : k ∈ w.1 <;> by_cases h2 : k ∈ w.2 <;> simp_all [weigh]
    rw [this, card_union_of_disjoint (by simp [disjoint_left]), card_product, card_product,
      card_singleton, card_singleton, mul_one, mul_one]
  obtain ⟨m, hm⟩ : Odd (3 ^ n') := Odd.pow ⟨1, rfl⟩
  have h1 := hbound .gt
  have h2 := hbound .lt
  rw [pow_succ]
  omega

end Cslib.Algorithms.Lean.CoinWeighing
