/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.List.FinRange

/-!
# Fisher–Yates permutation with supplied legal draws

The increasing-position procedure in CLRS, fourth edition, Section5.3
(printed page136), swaps each saved position with a uniformly selected suffix
position. Here a direct dependent history supplies those legal choices.

Each retrieved choice emits `(1, 0)` and each canonical `Vector.swap` emits
`(0, 1)`. The final singleton draw and self-swap are executed. Index arithmetic,
allocation, copying and random-bit generation are not charged; this is not a
physical constant-space or PRNG cost claim.

Retained Lean was authored by Codex at Adam Kiezun's explicit selection.
-/

namespace Cslib.Algorithms.Lean.TimeM

universe u

@[no_expose] private def scan {α : Type u} {n : Nat}
    (draws : (i : Fin n) → Fin (n - i.val)) (i : Nat) (xs : Vector α n) :
    Cslib.Algorithms.Lean.TimeM (Nat × Nat) (Vector α n) :=
  if hi : i < n then do
    TimeM.tick (1, 0)
    let draw := draws ⟨i, hi⟩
    let j := i + draw.val
    TimeM.tick (0, 1)
    let saved := xs.swap i j hi (by
      dsimp [j]
      have hd : draw.val < n - i := draw.isLt
      omega)
    scan draws (i + 1) saved
  else
    pure xs
termination_by n - i

/-- **Fisher–Yates shuffle with supplied draws.** Given a vector $x = (x_0, \dots, x_{n-1})$ and a
draw history $d$, which assigns to each position $i < n$ a number $d_i$ with $0 \le d_i < n - i$,
the Fisher–Yates computation processes the positions $i = 0, 1, \dots, n - 1$ in increasing order
and at position $i$ swaps the entries at positions $i$ and $i + d_i$ of the current vector. It
returns the final vector together with a cost pair in $\mathbb{N} \times \mathbb{N}$: each retrieved
draw adds $(1, 0)$ and each swap adds $(0, 1)$. -/
public def randomlyPermute {α : Type u} {n : Nat} (xs : Vector α n)
    (draws : (i : Fin n) → Fin (n - i.val)) :
    Cslib.Algorithms.Lean.TimeM (Nat × Nat) (Vector α n) :=
  scan draws 0 xs

private theorem scan_time {α : Type u} {n : Nat}
    (draws : (i : Fin n) → Fin (n - i.val)) (i : Nat) (xs : Vector α n) :
    (scan draws i xs).time = (n - i, n - i) := by
  rw [scan]
  split_ifs with hi
  · simp only [TimeM.time_bind, TimeM.time_tick]
    rw [scan_time]
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> omega
  · simp only [TimeM.time_pure]
    have h : n - i = 0 := by omega
    rw [h]
    rfl
termination_by n - i
decreasing_by omega

/-- **Cost of the Fisher–Yates shuffle.** For every vector $x$ of length $n$ and every draw
history $d$, which assigns to each position $i < n$ a number $d_i$ with $0 \le d_i < n - i$, the
Fisher–Yates computation on $x$ and $d$ has cost pair $(n, n)$: it retrieves exactly $n$ draws
and performs exactly $n$ swaps.

When $n \ge 1$, this count includes the final draw $d_{n-1} = 0$ and the self-swap at position
$n - 1$. -/
public theorem randomlyPermute_time {α : Type u} {n : Nat} (xs : Vector α n)
    (draws : (i : Fin n) → Fin (n - i.val)) :
    (randomlyPermute xs draws).time = (n, n) := by
  simpa only [randomlyPermute, Nat.sub_zero] using scan_time draws 0 xs

private theorem scan_frame {α : Type u} {n : Nat}
    (draws : (i : Fin n) → Fin (n - i.val)) (i : Nat) (xs : Vector α n)
    (p : Fin n) (hp : p.val < i) :
    (scan draws i xs).ret[p.val] = xs[p.val] := by
  rw [scan]
  split_ifs with hi
  · simp only [TimeM.ret_bind]
    rw [scan_frame draws (i + 1) _ p (by omega)]
    exact Vector.getElem_swap_of_ne (by omega) (by omega)
  · rfl
termination_by n - i
decreasing_by omega

variable {α : Type u} {σ : Type*} {n : Nat}

/-- **Lazy Fisher–Yates fold.** Starting with the given accumulator and a vector of length
$n$, at each position $i$ from $0$ to $n-1$ swap it with position $i+d_i$, where the supplied
draw satisfies $0 ≤ d_i < n-i$. Update the accumulator with the index and the newly fixed
entry before the next swap. Return the final accumulator, or the initial one if $n=0$. -/
@[expose] public def randomlyPermuteFold (xs : Vector α n)
    (draws : (i : Fin n) → Fin (n - i.val)) (step : σ → Fin n → α → σ) (init : σ) : σ :=
  go 0 xs init
where
  go (i : Nat) (v : Vector α n) (s : σ) : σ :=
    if hi : i < n then
      let d := draws ⟨i, hi⟩
      let saved := v.swap i (i + d.val) hi (by have hd : d.val < n - i := d.isLt; omega)
      go (i + 1) saved (step s ⟨i, hi⟩ saved[i])
    else s
  termination_by n - i

private theorem fold_go_eq (draws : (i : Fin n) → Fin (n - i.val)) (step : σ → Fin n → α → σ)
    (i : Nat) (xs : Vector α n) (s : σ) :
    randomlyPermuteFold.go draws step i xs s =
      ((List.finRange n).drop i).foldl (fun a p => step a p (scan draws i xs).ret[p.val]) s := by
  rw [randomlyPermuteFold.go, scan]
  split_ifs with hi
  · rw [List.drop_eq_getElem_cons (show i < (List.finRange n).length by simpa using hi),
      List.foldl_cons, List.getElem_finRange]
    simp only [TimeM.ret_bind, Fin.cast_mk]
    rw [scan_frame draws (i + 1) _ ⟨i, hi⟩ (Nat.lt_succ_self i)]
    exact fold_go_eq draws step (i + 1) _ _
  · rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hi)]
    rfl
termination_by n - i

/-- With any legal draw history and any initial state, folding during the shuffle gives the
same state as folding over the indexed entries of the completed Fisher–Yates permutation. -/
public theorem randomlyPermuteFold_eq_foldl (xs : Vector α n)
    (draws : (i : Fin n) → Fin (n - i.val)) (step : σ → Fin n → α → σ) (init : σ) :
    randomlyPermuteFold xs draws step init =
      (List.finRange n).foldl (fun a p => step a p (randomlyPermute xs draws).ret[p.val]) init :=
  fold_go_eq draws step 0 xs init

end Cslib.Algorithms.Lean.TimeM
