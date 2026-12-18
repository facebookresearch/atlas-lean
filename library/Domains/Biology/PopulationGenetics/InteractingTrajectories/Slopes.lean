/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Algorithm

/-!
# Computing all slope functions

This module defines an algorithm for the slope functions `t ↦ v_i(t)` (`allSlopes`), introduced here
for Corollary 3.4 of Friedl, Nemkin and Tóbiás, which states that they can be computed in time
`O(kn)` when the initial slopes are in `{1, …, k}`. It runs the residency computation, then walks,
for each trajectory `i` in order of birth, the residencies from the one containing its birth time:
on the residency of the half-line `P`, the trajectory has slope `b_i - b_P` and relative height
`ℓ_i - ℓ_P + 1`, which is linear there, so its death time in that residency, if any, is a zero of a
linear function. A pointer to the residency of the birth time moves forward across the trajectories,
since their birth times increase. The source's Section 5.2 instead merges the residency array with
the trajectory array and updates the alive trajectories at each residency change; both visit each
residency once per trajectory at a positive height there.

## Cost model

One unit per birth, per forward move and per removed residency of the residency computation, and per
pointer move and per visited residency of the walks. The walk of a trajectory visits its birth
residency and one residency per resident change time at which it is at a positive height, at most
`3k - 1` of them for initial slopes in `{1, …, k}` (`card_kinks_le`), and the pointer moves at most
once per residency; so the declared cost is `O(kn)`.

## Status

That the declared cost is at most `C (k + 1)(n + 1)` and that the breakpoint lists record the slopes
`v_i(s)` for non-degenerate ordered inputs are wanted
(`WantedExt.Biology.PoissonianInteractingTrajectoriesWanted.allSlopes_time_correct`). The statement
is about this concrete algorithm: a statement that some algorithm of declared cost `O(kn)` computes
the slopes would hold trivially in `TimeM`, whose costs are the declared ticks, by an algorithm that
returns the slopes without ticks.

## References

* K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*, Random Structures & Algorithms 69 (2026),
  e70087, https://doi.org/10.1002/rsa.70087; numbering of arXiv:2502.11561v4 (the version read).
-/

@[expose] public section

open Cslib.Algorithms.Lean TimeM

namespace Domains.Biology.PopulationGenetics.InteractingTrajectories

-- The slope walk of one trajectory, from the time `u` in the residency of type `m`, one unit per
-- visited residency.
noncomputable def walkSlopes (HL : Array HalfLine) (L : HalfLine) :
    ℝ → ℕ → List (ℝ × ℕ) → TimeM ℕ (List (ℝ × ℝ))
  | u, m, rest => do
    ✓
    let P := HL.getD m default
    let v := L.slope - P.slope
    let d := u + (L.toLine.eval u - P.toLine.eval u + 1) / -v
    match rest with
    | [] => pure (if v < 0 then [(u, v), (d, 0)] else [(u, v)])
    | (s', m') :: rest' =>
      if v < 0 ∧ d < s' then pure [(u, v), (d, 0)]
      else do
        let tail ← walkSlopes HL L s' m' rest'
        pure ((u, v) :: tail)

-- The residency pointer: move while the next residency starts at or before `τ`, one unit per move.
noncomputable def advanceResidency (τ : ℝ) :
    (ℝ × ℕ) → List (ℝ × ℕ) → TimeM ℕ ((ℝ × ℕ) × List (ℝ × ℕ))
  | cur, [] => pure (cur, [])
  | cur, e :: rest =>
    if e.1 ≤ τ then do
      ✓
      advanceResidency τ e rest
    else pure (cur, e :: rest)

-- The slope walks of all trajectories in order of birth.
noncomputable def slopesLoop (HL : Array HalfLine) :
    List HalfLine → (ℝ × ℕ) → List (ℝ × ℕ) → TimeM ℕ (List (List (ℝ × ℝ)))
  | [], _, _ => pure []
  | L :: Ls, cur, rest => do
    let p ← advanceResidency L.start cur rest
    let w ← walkSlopes HL L L.start p.1.2 p.2
    let ws ← slopesLoop HL Ls p.1 p.2
    pure (w :: ws)

/-- **All slope functions of interacting trajectories.** For the births
$(t_1, a_1), \ldots, (t_n, a_n)$, run the residency computation, then, for the trajectories
$0, \ldots, n$ in order of birth: move a pointer forward, from where it was, as long as the next
residency starts at or before the trajectory's birth time, one unit per move; then walk the
residencies from there, one unit per visited residency. With $L$ the trajectory's half-line, on the
residency of the half-line $P$, from the time $u$ (the birth time, then the start of the residency),
record the breakpoint $(u, b_L - b_P)$; if $b_L - b_P < 0$ and the time $d$ at which $L - P + 1$
reaches $0$ comes before the start of the next residency, or there is none, record $(d, 0)$ and
stop; otherwise go on to the next residency, if there is one. The $i$-th list holds the breakpoints
of the trajectory $i$. Nothing else is counted.

Source: introduced here, for the $O(kn)$ computation of the slope functions of Friedl, Nemkin and
Tóbiás (Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087,
Corollary 3.4; numbering of arXiv:2502.11561v4 (the version read)), which is stated there as the
existence of such an algorithm. -/
noncomputable def allSlopes (β : List (ℝ × ℝ)) : TimeM ℕ (List (List (ℝ × ℝ))) := do
  let r ← residencies β
  match r.1.toList with
  | [] => pure []
  | cur :: rest => slopesLoop r.2 r.2.toList cur rest

/-- **Slopes of interacting trajectories from a breakpoint list.** The slope of the last breakpoint
of the list $w$ whose time is at most $s$, and $0$ if there is none.

Source: introduced here, for the piecewise constant slopes $t \mapsto v_i(t)$ of Friedl, Nemkin and
Tóbiás (Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087,
Corollary 3.4; numbering of arXiv:2502.11561v4 (the version read)), which are stated there as
functions. -/
noncomputable def slopeAt (w : List (ℝ × ℝ)) (s : ℝ) : ℝ :=
  w.foldl (fun v e => if e.1 ≤ s then e.2 else v) 0

end Domains.Biology.PopulationGenetics.InteractingTrajectories
