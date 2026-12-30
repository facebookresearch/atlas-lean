/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring

/-!
# Learning real-time search in a corridor with a dead end

A real-time search moves after every step of planning: in its current state it looks at the
neighbors, sets the value of the state to one more than the least value of a neighbor, and moves to
a neighbor of least value. How many moves does it waste when the heuristic values of a dead end are
too low? In a corridor whose goal lies $s$ steps away, with exact values on the way to the goal and
the value $0$ on a dead end of $w$ states behind the start, the search reaches the goal after
exactly $s + 2\lceil s/2 \rceil w$ moves when ties are broken away from the goal, and after
$s + 2\lfloor s/2 \rfloor w$ moves when they are broken toward the goal.

**Setting.** The corridor has the states $0, 1, \dots, n$, the goal $0$ and moves of cost $1$ to the
neighboring states. The heuristic values are natural numbers $h(x)$; in a state $x \ne 0$ the
search sets $h(x)$ to one more than the least value of a neighbor and moves to a neighbor of least
value, the state $x - 1$ being the only neighbor of $n$; at the goal nothing changes. For $s$, $w$
the start is $s$, $n = s + w$, and the values start at $h(x) = x$ for $x \le s$ and $h(x) = 0$ for
$s < x \le n$.

* `corridorStep`: one step of the search, with ties between the two neighbors broken away from the
  goal or toward it.
* `corridorStep_away`: with ties broken away from the goal, for all $s$ and $w$, the search is at
  the goal after $s + 2\lceil s/2 \rceil w$ steps and not before, and then $h(x) = x$ for $x \le s$
  and $h(x) = 2\lceil s/2 \rceil$ for $s < x \le n$.
* `corridorStep_toward`: with ties broken toward the goal, for all $s$ and $w$, the search is at the
  goal after $s + 2\lfloor s/2 \rfloor w$ steps and not before, and then $h(x) = x$ for $x \le s$
  and $h(x) = 2\lfloor s/2 \rfloor$ for $s < x \le n$.

**Reading.** In the proof, each trip into the dead end and back takes $2w$ steps and raises the
values of the dead end by $2$, and the search leaves for the goal once the value $s - 1$ of the
state before the start is below the value of the dead end, or equal to it with ties broken toward
the goal. For $s = 5$ and $w = 3$ it wastes $18$ steps with ties broken away from the goal and $12$
with ties broken toward it (tests). The counts are for this corridor and these values. Regions where
the heuristic values are too low, depressions of the heuristic, are the subject of T. Ishida,
*Moving target search with intelligence*, AAAI 1992.

## References

* R. E. Korf, *Real-time heuristic search*, Artificial Intelligence 42 (1990).
* T. Ishida, *Moving target search with intelligence*, AAAI 1992.
-/

@[expose] public section

namespace Cslib.Planning.LearningRealTimeSearch

/-- **One step of learning real-time search in a corridor.** For a natural number $n$ and a choice
of tie rule, the states of the corridor are $0, 1, \dots, n$ with the goal $0$, and a state of the
search is a position $x$ and heuristic values $h(y) \in \mathbb{N}$. At the goal, $x = 0$, nothing
changes. At $0 < x < n$, with $\ell = h(x - 1)$ and $r = h(x + 1)$: if $r < \ell$, or $r = \ell$ and
ties are broken away from the goal, the value $h(x)$ becomes $r + 1$ and the position $x + 1$;
otherwise $h(x)$ becomes $\ell + 1$ and the position $x - 1$. At $x \ge n$, $h(x)$ becomes
$h(x - 1) + 1$ and the position $x - 1$. So at $0 < x \le n$ the step sets $h(x)$ to one more than
the least value of a neighbor and moves to a neighbor of least value.

Source: in substance, the learning real-time A* of R. E. Korf, *Real-time heuristic search*,
Artificial Intelligence 42 (1990), with lookahead one; written here for a corridor. -/
def corridorStep (n : ℕ) (away : Bool) (st : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  if st.1 = 0 then st
  else if st.1 < n then
    if st.2 (st.1 + 1) < st.2 (st.1 - 1) ∨ (st.2 (st.1 + 1) = st.2 (st.1 - 1) ∧ away = true) then
      (st.1 + 1, Function.update st.2 st.1 (st.2 (st.1 + 1) + 1))
    else (st.1 - 1, Function.update st.2 st.1 (st.2 (st.1 - 1) + 1))
  else (st.1 - 1, Function.update st.2 st.1 (st.2 (st.1 - 1) + 1))

/-! ### Value patterns -/

-- Values `x` below `s`, `a` at `s`, `b` on `(s, m]`, `c` on `(m, n]` and `0` beyond `n`.
private def pat (s n a b c m : ℕ) : ℕ → ℕ := fun x =>
  if x < s then x else if x = s then a else if x ≤ m then b else if x ≤ n then c else 0

-- The value at the start at the beginning of trip `j`.
private def startValue (s j : ℕ) : ℕ := if j = 0 then s else 2 * j - 1

-- The values at the beginning of trip `j`.
private def tripPat (s n j : ℕ) : ℕ → ℕ := pat s n (startValue s j) (2 * j) (2 * j) s

-- Positions avoid the goal during the first `k` steps.
private def AvoidsGoal (n : ℕ) (away : Bool) (k : ℕ) (st : ℕ × (ℕ → ℕ)) : Prop :=
  ∀ m < k, ((corridorStep n away)^[m] st).1 ≠ 0

private theorem avoidsGoal_add {n : ℕ} {away : Bool} {a b : ℕ} {st : ℕ × (ℕ → ℕ)}
    (ha : AvoidsGoal n away a st) (hb : AvoidsGoal n away b ((corridorStep n away)^[a] st)) :
    AvoidsGoal n away (a + b) st := by
  intro m hm
  by_cases hma : m < a
  · exact ha m hma
  · have h := hb (m - a) (by omega)
    rwa [← Function.iterate_add_apply, show m - a + a = m by omega] at h

-- Peeling off the first step of an iterate.
private theorem iterate_pred_apply {α : Type*} (f : α → α) {k : ℕ} (hk : k ≠ 0) (x : α) :
    f^[k] x = f^[k - 1] (f x) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rfl

private theorem avoidsGoal_one {n : ℕ} {away : Bool} {st : ℕ × (ℕ → ℕ)} (h : st.1 ≠ 0) :
    AvoidsGoal n away 1 st := by
  intro m hm
  obtain rfl : m = 0 := by omega
  exact h

/-! ### Single steps -/

section Steps

variable {s w : ℕ} {away : Bool}

-- A step to the right.
private theorem step_go {n x : ℕ} {h : ℕ → ℕ} (hx : x ≠ 0) (hxn : x < n)
    (hc : h (x + 1) < h (x - 1) ∨ (h (x + 1) = h (x - 1) ∧ away = true)) :
    corridorStep n away (x, h) = (x + 1, Function.update h x (h (x + 1) + 1)) := by
  simp only [corridorStep, hx, hxn, hc, ↓reduceIte]

-- A step to the left from a state before the end.
private theorem step_back {n x : ℕ} {h : ℕ → ℕ} (hx : x ≠ 0) (hxn : x < n)
    (hc : ¬ (h (x + 1) < h (x - 1) ∨ (h (x + 1) = h (x - 1) ∧ away = true))) :
    corridorStep n away (x, h) = (x - 1, Function.update h x (h (x - 1) + 1)) := by
  simp only [corridorStep, hx, hxn, hc, ↓reduceIte]

-- A step to the left from the end.
private theorem step_last {n x : ℕ} {h : ℕ → ℕ} (hx : x ≠ 0) (hxn : ¬ x < n) :
    corridorStep n away (x, h) = (x - 1, Function.update h x (h (x - 1) + 1)) := by
  simp only [corridorStep, hx, hxn, ↓reduceIte]

-- The first step of a trip into the dead end.
private theorem step_tripStart (hs : 1 ≤ s) (hw : 1 ≤ w) (j : ℕ)
    (hgo : 2 * j + 1 < s ∨ (2 * j + 1 = s ∧ away = true)) :
    corridorStep (s + w) away (s, tripPat s (s + w) j) =
      (s + 1, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) s) := by
  have hl : tripPat s (s + w) j (s - 1) = s - 1 := by
    simp only [tripPat, pat]
    split_ifs <;> omega
  have hr : tripPat s (s + w) j (s + 1) = 2 * j := by
    simp only [tripPat, pat]
    split_ifs <;> omega
  have hcond : tripPat s (s + w) j (s + 1) < tripPat s (s + w) j (s - 1) ∨
      (tripPat s (s + w) j (s + 1) = tripPat s (s + w) j (s - 1) ∧ away = true) := by
    rw [hl, hr]
    rcases hgo with h | ⟨h, ha⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, ha⟩
  rw [step_go (by omega) (by omega) hcond, hr]
  congr 1
  funext y
  simp only [Function.update, pat, tripPat, startValue, eq_rec_constant, dite_eq_ite]
  split_ifs <;> omega

-- A step to the right inside the dead end.
private theorem step_right (hs : 1 ≤ s) (j k : ℕ) (hi : 1 ≤ k) (hin : s + k < s + w) :
    corridorStep (s + w) away
        (s + k, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + k - 1)) =
      (s + k + 1, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + k)) := by
  have hl : pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + k - 1) (s + k - 1) = 2 * j + 1 := by
    simp only [pat]
    split_ifs <;> omega
  have hr : pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + k - 1) (s + k + 1) = 2 * j := by
    simp only [pat]
    split_ifs <;> omega
  have hcond : pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + k - 1) (s + k + 1) <
      pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + k - 1) (s + k - 1) ∨
      (pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + k - 1) (s + k + 1) =
        pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + k - 1) (s + k - 1) ∧ away = true) := by
    rw [hl, hr]
    left
    omega
  rw [step_go (by omega) hin hcond, hr]
  congr 1
  funext y
  simp only [Function.update, pat, eq_rec_constant, dite_eq_ite]
  split_ifs <;> omega

-- The step at the end of the dead end.
private theorem step_end (hs : 1 ≤ s) (hw : 1 ≤ w) (j : ℕ) :
    corridorStep (s + w) away
        (s + w, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + w - 1)) =
      (s + w - 1, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + w - 1)) := by
  have hl : pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + w - 1) (s + w - 1) = 2 * j + 1 := by
    simp only [pat]
    split_ifs <;> omega
  rw [step_last (by omega) (lt_irrefl _), hl]
  congr 1
  funext y
  simp only [Function.update, pat, eq_rec_constant, dite_eq_ite]
  split_ifs <;> omega

-- A step to the left inside the dead end.
private theorem step_left (hs : 1 ≤ s) (j k : ℕ) (hi : 1 ≤ k) (hin : s + k < s + w) :
    corridorStep (s + w) away
        (s + k, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + k)) =
      (s + k - 1, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + k - 1)) := by
  have hl : pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + k) (s + k - 1) = 2 * j + 1 := by
    simp only [pat]
    split_ifs <;> omega
  have hr : pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + k) (s + k + 1) = 2 * j + 2 := by
    simp only [pat]
    split_ifs <;> omega
  have hcond : ¬ (pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + k) (s + k + 1) <
      pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + k) (s + k - 1) ∨
      (pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + k) (s + k + 1) =
        pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + k) (s + k - 1) ∧
          away = true)) := by
    rw [hl, hr]
    omega
  rw [step_back (by omega) hin hcond, hl]
  congr 1
  funext y
  simp only [Function.update, pat, eq_rec_constant, dite_eq_ite]
  split_ifs <;> omega

-- The step that leaves the start toward the goal.
private theorem step_exit (hs : 1 ≤ s) (j : ℕ)
    (hstop : s < s + w → ¬ (2 * j + 1 < s ∨ (2 * j + 1 = s ∧ away = true))) :
    corridorStep (s + w) away (s, tripPat s (s + w) j) =
      (s - 1, pat s (s + w) s (2 * j) (2 * j) s) := by
  have hl : tripPat s (s + w) j (s - 1) = s - 1 := by
    simp only [tripPat, pat]
    split_ifs <;> omega
  have hupd : Function.update (tripPat s (s + w) j) s (s - 1 + 1) =
      pat s (s + w) s (2 * j) (2 * j) s := by
    funext y
    simp only [Function.update, pat, tripPat, startValue, eq_rec_constant, dite_eq_ite]
    split_ifs <;> omega
  by_cases hsn : s < s + w
  · have hr : tripPat s (s + w) j (s + 1) = 2 * j := by
      simp only [tripPat, pat]
      split_ifs <;> omega
    have hcond : ¬ (tripPat s (s + w) j (s + 1) < tripPat s (s + w) j (s - 1) ∨
        (tripPat s (s + w) j (s + 1) = tripPat s (s + w) j (s - 1) ∧ away = true)) := by
      rw [hl, hr]
      rintro (h | ⟨h, ha⟩)
      · exact hstop hsn (Or.inl (by omega))
      · exact hstop hsn (Or.inr ⟨by omega, ha⟩)
    rw [step_back (by omega) hsn hcond, hl, hupd]
  · rw [step_last (by omega) hsn, hl, hupd]

-- A step on the way from the start to the goal.
private theorem step_home (j x : ℕ) (hx : 1 ≤ x) (hxs : x < s) :
    corridorStep (s + w) away (x, pat s (s + w) s (2 * j) (2 * j) s) =
      (x - 1, pat s (s + w) s (2 * j) (2 * j) s) := by
  have hl : pat s (s + w) s (2 * j) (2 * j) s (x - 1) = x - 1 := by
    simp only [pat]
    split_ifs <;> omega
  have hr : x - 1 < pat s (s + w) s (2 * j) (2 * j) s (x + 1) := by
    simp only [pat]
    split_ifs <;> omega
  have hcond : ¬ (pat s (s + w) s (2 * j) (2 * j) s (x + 1) <
      pat s (s + w) s (2 * j) (2 * j) s (x - 1) ∨
      (pat s (s + w) s (2 * j) (2 * j) s (x + 1) = pat s (s + w) s (2 * j) (2 * j) s (x - 1) ∧
        away = true)) := by
    rw [hl]
    omega
  rw [step_back (by omega) (by omega) hcond, hl]
  congr 1
  funext y
  simp only [Function.update, pat, eq_rec_constant, dite_eq_ite]
  split_ifs <;> omega

end Steps

/-! ### Walks -/

section Walks

variable {s w : ℕ} {away : Bool}

-- The walk to the right through the dead end.
private theorem iterate_right (hs : 1 ≤ s) (j : ℕ) :
    ∀ k, 1 + k ≤ w →
      (corridorStep (s + w) away)^[k] (s + 1, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) s) =
        (s + 1 + k, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j) (s + k)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h := step_right (away := away) (w := w) hs j (1 + k) (by omega) (by omega)
    rw [show s + (1 + k) - 1 = s + k by omega, show s + (1 + k) = s + 1 + k by omega] at h
    rw [h]
    congr 1
    ring_nf

-- The walk to the left through the dead end.
private theorem iterate_left (hs : 1 ≤ s) (j : ℕ) :
    ∀ k, k + 1 ≤ w →
      (corridorStep (s + w) away)^[k]
          (s + w - 1, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + w - 1)) =
        (s + w - 1 - k, pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) (s + w - 1 - k)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h := step_left (away := away) (w := w) hs j (w - 1 - k) (by omega) (by omega)
    rw [show s + (w - 1 - k) = s + w - 1 - k by omega,
      show s + w - 1 - k - 1 = s + w - 1 - (k + 1) by omega] at h
    exact h

-- One trip into the dead end and back takes `2 w` steps.
private theorem iterate_trip (hs : 1 ≤ s) (hw : 1 ≤ w) (j : ℕ)
    (hgo : 2 * j + 1 < s ∨ (2 * j + 1 = s ∧ away = true)) :
    (corridorStep (s + w) away)^[2 * w] (s, tripPat s (s + w) j) =
        (s, tripPat s (s + w) (j + 1)) ∧
      AvoidsGoal (s + w) away (2 * w) (s, tripPat s (s + w) j) := by
  -- the parts of the trip
  have h1 := step_tripStart (away := away) hs hw j hgo
  have h2 := iterate_right (away := away) (w := w) hs j (w - 1) (by omega)
  have h3 := step_end (away := away) hs hw j
  have h4 := iterate_left (away := away) (w := w) hs j (w - 1) (by omega)
  rw [show s + 1 + (w - 1) = s + w by omega, show s + (w - 1) = s + w - 1 by omega] at h2
  rw [show s + w - 1 - (w - 1) = s by omega] at h4
  have hpat : pat s (s + w) (2 * j + 1) (2 * j + 1) (2 * j + 2) s = tripPat s (s + w) (j + 1) := by
    funext y
    simp only [pat, tripPat, startValue]
    split_ifs <;> first | omega | contradiction
  have hsplit : 2 * w = (w - 1) + 1 + (w - 1) + 1 := by omega
  -- the endpoint
  have hend : (corridorStep (s + w) away)^[2 * w] (s, tripPat s (s + w) j) =
      (s, tripPat s (s + w) (j + 1)) := by
    rw [hsplit, Function.iterate_add_apply, Function.iterate_one, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, h1, h2, h3, h4, hpat]
  refine ⟨hend, ?_⟩
  -- the positions on the way are at least `s`
  intro m hm
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Function.iterate_zero, id_eq]
    omega
  by_cases hmw : m ≤ w
  · rw [show m = (m - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one, h1,
      iterate_right (away := away) (w := w) hs j (m - 1) (by omega)]
    simp only
    omega
  · rw [show m = (m - w - 1) + 1 + (w - 1) + 1 by omega, Function.iterate_add_apply,
      Function.iterate_one, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_one, h1, h2, h3,
      iterate_left (away := away) (w := w) hs j (m - w - 1) (by omega)]
    simp only
    omega

-- `J` trips take `2 w J` steps.
private theorem iterate_trips (hs : 1 ≤ s) (hw : 1 ≤ w) :
    ∀ J, (∀ j < J, 2 * j + 1 < s ∨ (2 * j + 1 = s ∧ away = true)) →
      (corridorStep (s + w) away)^[2 * w * J] (s, tripPat s (s + w) 0) =
          (s, tripPat s (s + w) J) ∧
        AvoidsGoal (s + w) away (2 * w * J) (s, tripPat s (s + w) 0) := by
  intro J
  induction J with
  | zero => intro _; exact ⟨by simp, fun m hm => absurd hm (by omega)⟩
  | succ J ih =>
    intro hgo
    obtain ⟨he, ha⟩ := ih fun j hj => hgo j (by omega)
    obtain ⟨he', ha'⟩ := iterate_trip (away := away) hs hw J (hgo J (by omega))
    refine ⟨?_, ?_⟩
    · rw [show 2 * w * (J + 1) = 2 * w + 2 * w * J by ring, Function.iterate_add_apply, he, he']
    · rw [show 2 * w * (J + 1) = 2 * w * J + 2 * w by ring]
      exact avoidsGoal_add ha (he ▸ ha')

-- The walk home from the state next to the start.
private theorem iterate_home (j : ℕ) :
    ∀ m, m + 1 ≤ s →
      (corridorStep (s + w) away)^[m] (s - 1, pat s (s + w) s (2 * j) (2 * j) s) =
        (s - 1 - m, pat s (s + w) s (2 * j) (2 * j) s) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Function.iterate_succ_apply', ih (by omega),
      step_home (away := away) j (s - 1 - m) (by omega) (by omega)]
    congr 1

end Walks

/-! ### The number of steps -/

-- The run reaches the goal after `s + 2 w J` steps when it makes `J` trips.
private theorem run_eq (s w : ℕ) (away : Bool) (J : ℕ)
    (hgo : ∀ j < J, 2 * j + 1 < s ∨ (2 * j + 1 = s ∧ away = true))
    (hstop : s < s + w → ¬ (2 * J + 1 < s ∨ (2 * J + 1 = s ∧ away = true))) :
    (corridorStep (s + w) away)^[s + 2 * w * J] (s, fun x => if x ≤ s then x else 0) =
        (0, fun x => if x ≤ s then x else if x ≤ s + w then 2 * J else 0) ∧
      AvoidsGoal (s + w) away (s + 2 * w * J) (s, fun x => if x ≤ s then x else 0) := by
  have h0 : (fun x => if x ≤ s then x else 0) = tripPat s (s + w) 0 := by
    funext y
    simp only [tripPat, pat, startValue]
    split_ifs <;> omega
  have hfin : pat s (s + w) s (2 * J) (2 * J) s =
      fun x => if x ≤ s then x else if x ≤ s + w then 2 * J else 0 := by
    funext y
    simp only [pat]
    split_ifs <;> omega
  rw [h0]
  -- the start at the goal
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain rfl : J = 0 := by
      by_contra hJ
      have := hgo 0 (by omega)
      omega
    refine ⟨?_, fun m hm => absurd hm (by omega)⟩
    simp only [Nat.mul_zero, Nat.add_zero, Function.iterate_zero, id_eq]
    refine Prod.ext rfl (funext fun y => ?_)
    simp only [tripPat, pat, startValue]
    split_ifs <;> omega
  -- the trips, then the walk home
  have hhome : ∀ st, st = (s, tripPat s (s + w) J) →
      (corridorStep (s + w) away)^[s] st = (0, pat s (s + w) s (2 * J) (2 * J) s) ∧
        AvoidsGoal (s + w) away s st := by
    rintro st rfl
    have hex := step_exit (away := away) (w := w) hs J hstop
    have hh := iterate_home (away := away) (s := s) (w := w) J (s - 1) (by omega)
    rw [show s - 1 - (s - 1) = 0 by omega] at hh
    refine ⟨?_, ?_⟩
    · rw [iterate_pred_apply _ (by omega : s ≠ 0), hex, hh]
    · intro m hm
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Function.iterate_zero, id_eq]
        omega
      · rw [iterate_pred_apply _ hm0, hex,
          iterate_home (away := away) (s := s) (w := w) J (m - 1) (by omega)]
        simp only
        omega
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hhome ⊢
    -- with no dead end the start is the end of the corridor and the run goes home at once
    have hex := step_exit (away := away) (w := 0) hs 0 (fun h => absurd h (by omega))
    have hh := iterate_home (away := away) (s := s) (w := 0) 0 (s - 1) (by omega)
    rw [show s - 1 - (s - 1) = 0 by omega] at hh
    have hfin0 : pat s (s + 0) s (2 * 0) (2 * 0) s =
        fun x => if x ≤ s then x else if x ≤ s + 0 then 2 * J else 0 := by
      funext y
      simp only [pat]
      split_ifs <;> omega
    simp only [Nat.add_zero] at hex hh hfin0
    refine ⟨?_, ?_⟩
    · rw [iterate_pred_apply _ (by omega : s ≠ 0), hex, hh, hfin0]
    · intro m hm
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Function.iterate_zero, id_eq]
        omega
      · have hm' := iterate_home (away := away) (s := s) (w := 0) 0 (m - 1) (by omega)
        simp only [Nat.add_zero] at hm'
        rw [iterate_pred_apply _ hm0, hex, hm']
        simp only
        omega
  · obtain ⟨he, ha⟩ := iterate_trips (away := away) hs hw J hgo
    obtain ⟨hh, hha⟩ := hhome _ rfl
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_add_apply, he, hh, hfin]
    · rw [show s + 2 * w * J = 2 * w * J + s by ring]
      exact avoidsGoal_add ha (he ▸ hha)

/-- **Learning real-time search with ties broken away from the goal reaches the goal of a corridor
with a dead end of $w$ states after exactly $s + 2\lceil s/2 \rceil w$ steps.** Let $s$ and $w$ be
natural numbers. In the corridor with the states $0, 1, \dots, s + w$ and the goal $0$, start
learning real-time search with lookahead one at $s$, with the values $h(x) = x$ for $x \le s$ and
$h(x) = 0$ for $s < x \le s + w$; in a state $x \ne 0$ it sets $h(x)$ to one more than the least
value of a neighbor and moves to a neighbor of least value, choosing $x + 1$ when the two neighbors
have equal values. Then, with $T = s + 2\lceil s/2 \rceil w$:

1. after $T$ steps the search is at the goal, and then $h(x) = x$ for $x \le s$,
   $h(x) = 2\lceil s/2 \rceil$ for $s < x \le s + w$ and $h(x) = 0$ beyond;
2. after fewer than $T$ steps it is not at the goal.

Source: in substance, the learning real-time A* of R. E. Korf, *Real-time heuristic search*,
Artificial Intelligence 42 (1990). Derived here: the exact number of steps for this corridor and
these values, with the proof. -/
theorem corridorStep_away (s w : ℕ) :
    (corridorStep (s + w) true)^[s + 2 * w * ((s + 1) / 2)] (s, fun x => if x ≤ s then x else 0) =
        (0, fun x => if x ≤ s then x else if x ≤ s + w then 2 * ((s + 1) / 2) else 0) ∧
      ∀ m < s + 2 * w * ((s + 1) / 2),
        ((corridorStep (s + w) true)^[m] (s, fun x => if x ≤ s then x else 0)).1 ≠ 0 :=
  run_eq s w true ((s + 1) / 2)
    (fun j hj => (Nat.lt_or_ge (2 * j + 1) s).elim Or.inl fun h => Or.inr ⟨by omega, rfl⟩)
    (fun _ => by rintro (h | ⟨h, -⟩) <;> omega)

/-- **Learning real-time search with ties broken toward the goal reaches the goal of a corridor with
a dead end of $w$ states after exactly $s + 2\lfloor s/2 \rfloor w$ steps.** Let $s$ and $w$ be
natural numbers. In the corridor with the states $0, 1, \dots, s + w$ and the goal $0$, start
learning real-time search with lookahead one at $s$, with the values $h(x) = x$ for $x \le s$ and
$h(x) = 0$ for $s < x \le s + w$; in a state $x \ne 0$ it sets $h(x)$ to one more than the least
value of a neighbor and moves to a neighbor of least value, choosing $x - 1$ when the two neighbors
have equal values. Then, with $T = s + 2\lfloor s/2 \rfloor w$:

1. after $T$ steps the search is at the goal, and then $h(x) = x$ for $x \le s$,
   $h(x) = 2\lfloor s/2 \rfloor$ for $s < x \le s + w$ and $h(x) = 0$ beyond;
2. after fewer than $T$ steps it is not at the goal.

Source: in substance, the learning real-time A* of R. E. Korf, *Real-time heuristic search*,
Artificial Intelligence 42 (1990). Derived here: the exact number of steps for this corridor and
these values, with the proof. -/
theorem corridorStep_toward (s w : ℕ) :
    (corridorStep (s + w) false)^[s + 2 * w * (s / 2)] (s, fun x => if x ≤ s then x else 0) =
        (0, fun x => if x ≤ s then x else if x ≤ s + w then 2 * (s / 2) else 0) ∧
      ∀ m < s + 2 * w * (s / 2),
        ((corridorStep (s + w) false)^[m] (s, fun x => if x ≤ s then x else 0)).1 ≠ 0 :=
  run_eq s w false (s / 2) (fun j hj => Or.inl (by omega))
    (fun _ => by
      rintro (h | ⟨-, h⟩)
      · omega
      · exact Bool.false_ne_true h)

end Cslib.Planning.LearningRealTimeSearch
