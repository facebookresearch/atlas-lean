/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.SparseZuker

/-!
# Candidate sparsification tests

* Four tables of closed-structure energies over `WithTop ℤ`, with different branch and
  unpaired-base penalties (`b = 3, c = -1`; `b = 2, c = 1`; `b = 1, c = 2`; `b = 1, c = -1`),
  evaluated row by row with `decide +kernel`: the exterior table `W`, its partitionable part
  `W^p`, the multiloop fragments `WM`, `WM^p` and `WM²`, and the sparsified `Ŵ^p` and `ŴM²`,
  whose rows agree with `W^p` and `WM²`.
* The candidate sets: a W-candidate that is not a WM-candidate and WM-candidates that are not
  W-candidates; on the third table, finite energies on one-base intervals are ignored by `W`,
  `WM` and the candidate-restricted interior loops, and stay out of the candidate sets and the
  term counts.
* Term counts of the sparsified minimizations on a sequence of length `6`, below the bounds of
  `sum_sparseWpTerms_le` and `sum_sparseWM2Terms_le`, and the `35` terms of the unsparsified
  `W^p` from `sum_extWpTerms`.
* Interior loops restricted to candidates, with stack-favouring interior energies.
* Zuker's `V` on a two-base interval is the hairpin energy.
-/

@[expose] public section

namespace Cslib.Bioinformatics.RNA.SparseZuker

/-- A table of closed-structure energies on a sequence of length `6`, with penalties `b = 3` and
`c = -1` (`b₁`, `c₁`); `⊤` marks intervals whose ends cannot pair. -/
def V₁ : ℕ → ℕ → WithTop ℤ
  | 0, 3 => ((-2 : ℤ) : WithTop ℤ)
  | 0, 5 => (0 : WithTop ℤ)
  | 0, 6 => (0 : WithTop ℤ)
  | 1, 2 => (1 : WithTop ℤ)
  | 1, 4 => (0 : WithTop ℤ)
  | 1, 5 => ((-5 : ℤ) : WithTop ℤ)
  | 2, 2 => ((-2 : ℤ) : WithTop ℤ)
  | 2, 3 => ((-4 : ℤ) : WithTop ℤ)
  | 2, 4 => (1 : WithTop ℤ)
  | 3, 2 => (0 : WithTop ℤ)
  | 4, 2 => (1 : WithTop ℤ)
  | _, _ => ⊤

/-- Branch penalty of the first fixture. -/
def b₁ : WithTop ℤ := (3 : WithTop ℤ)

/-- Unpaired-base penalty of the first fixture. -/
def c₁ : WithTop ℤ := ((-1 : ℤ) : WithTop ℤ)

/-- A second table on a sequence of length `6`, with penalties `b = 2` and `c = 1`. -/
def V₂ : ℕ → ℕ → WithTop ℤ
  | 0, 2 => (1 : WithTop ℤ)
  | 0, 3 => (2 : WithTop ℤ)
  | 0, 6 => ((-3 : ℤ) : WithTop ℤ)
  | 1, 2 => ((-2 : ℤ) : WithTop ℤ)
  | 1, 4 => ((-4 : ℤ) : WithTop ℤ)
  | 2, 3 => ((-1 : ℤ) : WithTop ℤ)
  | 2, 4 => (0 : WithTop ℤ)
  | 3, 3 => ((-2 : ℤ) : WithTop ℤ)
  | 4, 2 => ((-1 : ℤ) : WithTop ℤ)
  | _, _ => ⊤

/-- Interior-loop energies favouring stacks: `-2` for a stack `(i + 1, j - 1)` and `1` for any other
inner pair. -/
def I₁ (i j k l : ℕ) : WithTop ℤ :=
  if k = i + 1 ∧ l = j - 1 then ((-2 : ℤ) : WithTop ℤ) else 1

/-- A third table, on a sequence of length `4`, with finite energies also on one-base intervals
(junk for `V`, ignored by `extW` and `fragWM`), and penalties `b = 1`, `c = 2`. -/
def V₃ : ℕ → ℕ → WithTop ℤ
  | 0, 1 => ((-1 : ℤ) : WithTop ℤ)
  | 0, 3 => ((-1 : ℤ) : WithTop ℤ)
  | 0, 4 => ((-2 : ℤ) : WithTop ℤ)
  | 1, 1 => ((-2 : ℤ) : WithTop ℤ)
  | 1, 2 => ((-1 : ℤ) : WithTop ℤ)
  | 1, 3 => (1 : WithTop ℤ)
  | 2, 1 => ((-1 : ℤ) : WithTop ℤ)
  | 2, 2 => (0 : WithTop ℤ)
  | 3, 1 => ((-3 : ℤ) : WithTop ℤ)
  | _, _ => ⊤


/-- A fourth table, on a sequence of length `7`, with penalties `b = 1` and `c = -1`; the closed
intervals `[1, 2]` and `[3, 6]` are adjacent, and `WM^p(1, 6)` is attained only by two
branches. -/
def V₄ : ℕ → ℕ → WithTop ℤ
  | 0, 2 => (2 : WithTop ℤ)
  | 0, 6 => ((-2 : ℤ) : WithTop ℤ)
  | 1, 2 => ((-4 : ℤ) : WithTop ℤ)
  | 1, 3 => ((-4 : ℤ) : WithTop ℤ)
  | 1, 4 => ((-2 : ℤ) : WithTop ℤ)
  | 1, 5 => (2 : WithTop ℤ)
  | 1, 6 => ((-2 : ℤ) : WithTop ℤ)
  | 2, 3 => ((-1 : ℤ) : WithTop ℤ)
  | 3, 2 => (0 : WithTop ℤ)
  | 3, 4 => ((-3 : ℤ) : WithTop ℤ)
  | 5, 2 => ((-4 : ℤ) : WithTop ℤ)
  | _, _ => ⊤


-- Exterior table `W` of the first fixture, row by row.
unseal extW fragWM in
example : (List.range 7).map (extW V₁ 0) =
    [0, 0, 0, -2, -2, -4, -5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (extW V₁ 1) =
    [0, 0, 0, -2, -4, -5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (extW V₁ 2) =
    [0, 0, -2, -4, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (extW V₁ 3) =
    [0, 0, 0, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (extW V₁ 4) =
    [0, 0, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (extW V₁ 5) =
    [0, 0] := by
  decide +kernel

-- Partitionable exterior energies `W^p`.
unseal extW fragWM in
example : (List.range 7).map (extWp V₁ 0) =
    [⊤, ⊤, 0, 0, -2, -4, -5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (extWp V₁ 1) =
    [⊤, ⊤, 0, -2, -4, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (extWp V₁ 2) =
    [⊤, ⊤, 0, -2, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (extWp V₁ 3) =
    [⊤, ⊤, 0, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (extWp V₁ 4) =
    [⊤, ⊤, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (extWp V₁ 5) =
    [⊤, ⊤] := by
  decide +kernel

-- Sparsified `Ŵ^p`: the same rows as `W^p`.
unseal extW fragWM in
example : (List.range 7).map (sparseWp V₁ 0) =
    [⊤, ⊤, 0, 0, -2, -4, -5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (sparseWp V₁ 1) =
    [⊤, ⊤, 0, -2, -4, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (sparseWp V₁ 2) =
    [⊤, ⊤, 0, -2, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (sparseWp V₁ 3) =
    [⊤, ⊤, 0, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (sparseWp V₁ 4) =
    [⊤, ⊤, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (sparseWp V₁ 5) =
    [⊤, ⊤] := by
  decide +kernel

-- Multiloop fragments `WM`.
unseal extW fragWM in
example : (List.range 7).map (fragWM V₁ b₁ c₁ 0) =
    [⊤, ⊤, ⊤, 1, -1, -3, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (fragWM V₁ b₁ c₁ 1) =
    [⊤, ⊤, 4, 0, -2, -3] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (fragWM V₁ b₁ c₁ 2) =
    [⊤, ⊤, 1, -1, -2] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (fragWM V₁ b₁ c₁ 3) =
    [⊤, ⊤, 3, 2] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (fragWM V₁ b₁ c₁ 4) =
    [⊤, ⊤, 4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (fragWM V₁ b₁ c₁ 5) =
    [⊤, ⊤] := by
  decide +kernel

-- Partitionable fragments `WM^p`.
unseal extW fragWM in
example : (List.range 7).map (fragWMp V₁ b₁ c₁ 0) =
    [⊤, ⊤, ⊤, 3, -1, -3, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (fragWMp V₁ b₁ c₁ 1) =
    [⊤, ⊤, ⊤, 0, -2, -3] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (fragWMp V₁ b₁ c₁ 2) =
    [⊤, ⊤, ⊤, 0, -2] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (fragWMp V₁ b₁ c₁ 3) =
    [⊤, ⊤, ⊤, 2] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (fragWMp V₁ b₁ c₁ 4) =
    [⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (fragWMp V₁ b₁ c₁ 5) =
    [⊤, ⊤] := by
  decide +kernel

-- Fragments with two or more branches `WM²`.
unseal extW fragWM in
example : (List.range 7).map (fragWM2 V₁ b₁ c₁ 0) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 4, 3] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (fragWM2 V₁ b₁ c₁ 1) =
    [⊤, ⊤, ⊤, ⊤, 7, 4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (fragWM2 V₁ b₁ c₁ 2) =
    [⊤, ⊤, ⊤, ⊤, 5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (fragWM2 V₁ b₁ c₁ 3) =
    [⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (fragWM2 V₁ b₁ c₁ 4) =
    [⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (fragWM2 V₁ b₁ c₁ 5) =
    [⊤, ⊤] := by
  decide +kernel

-- Sparsified `ŴM²`: the same rows as `WM²`.
unseal extW fragWM in
example : (List.range 7).map (sparseWM2 V₁ b₁ c₁ 0) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 4, 3] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (sparseWM2 V₁ b₁ c₁ 1) =
    [⊤, ⊤, ⊤, ⊤, 7, 4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (sparseWM2 V₁ b₁ c₁ 2) =
    [⊤, ⊤, ⊤, ⊤, 5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (sparseWM2 V₁ b₁ c₁ 3) =
    [⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (sparseWM2 V₁ b₁ c₁ 4) =
    [⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (sparseWM2 V₁ b₁ c₁ 5) =
    [⊤, ⊤] := by
  decide +kernel

-- Second fixture: `W`.
unseal extW fragWM in
example : (List.range 7).map (extW V₂ 0) =
    [0, 0, 0, -2, -2, -4, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (extW V₂ 1) =
    [0, 0, -2, -2, -4, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (extW V₂ 2) =
    [0, 0, 0, -1, -2] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (extW V₂ 3) =
    [0, 0, 0, -2] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (extW V₂ 4) =
    [0, 0, -1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (extW V₂ 5) =
    [0, 0] := by
  decide +kernel

-- Second fixture: `WM` with `b = 2`, `c = 1`.
unseal extW fragWM in
example : (List.range 7).map (fragWM V₂ 2 1 0) =
    [⊤, ⊤, 3, 1, 2, -1, -1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (fragWM V₂ 2 1 1) =
    [⊤, ⊤, 0, 1, -2, -1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (fragWM V₂ 2 1 2) =
    [⊤, ⊤, ⊤, 1, 1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (fragWM V₂ 2 1 3) =
    [⊤, ⊤, ⊤, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (fragWM V₂ 2 1 4) =
    [⊤, ⊤, 1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (fragWM V₂ 2 1 5) =
    [⊤, ⊤] := by
  decide +kernel

-- Second fixture: `ŴM²`.
unseal extW fragWM in
example : (List.range 7).map (sparseWM2 V₂ 2 1 0) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 4, 1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (sparseWM2 V₂ 2 1 1) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (sparseWM2 V₂ 2 1 2) =
    [⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (sparseWM2 V₂ 2 1 3) =
    [⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (sparseWM2 V₂ 2 1 4) =
    [⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (sparseWM2 V₂ 2 1 5) =
    [⊤, ⊤] := by
  decide +kernel

-- Third fixture: one-base energies never enter `W`, `W^p` or `Ŵ^p`.
unseal extW fragWM in
example : (List.range 5).map (extW V₃ 0) =
    [0, 0, 0, -1, -2] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (extW V₃ 1) =
    [0, 0, -1, -1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (extW V₃ 2) =
    [0, 0, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (extW V₃ 3) =
    [0, 0] := by
  decide +kernel

-- Third fixture: `Ŵ^p`, scanning only right parts with `k < j`.
unseal extW fragWM in
example : (List.range 5).map (sparseWp V₃ 0) =
    [⊤, ⊤, 0, -1, -1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (sparseWp V₃ 1) =
    [⊤, ⊤, 0, -1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (sparseWp V₃ 2) =
    [⊤, ⊤, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (sparseWp V₃ 3) =
    [⊤, ⊤] := by
  decide +kernel

-- Third fixture: `WM` is `⊤` on one-base intervals.
unseal extW fragWM in
example : (List.range 5).map (fragWM V₃ 1 2 0) =
    [⊤, ⊤, ⊤, 0, -1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (fragWM V₃ 1 2 1) =
    [⊤, ⊤, 0, 2] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (fragWM V₃ 1 2 2) =
    [⊤, ⊤, 1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (fragWM V₃ 1 2 3) =
    [⊤, ⊤] := by
  decide +kernel

-- Third fixture: `ŴM²`.
unseal extW fragWM in
example : (List.range 5).map (sparseWM2 V₃ 1 2 0) =
    [⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (sparseWM2 V₃ 1 2 1) =
    [⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (sparseWM2 V₃ 1 2 2) =
    [⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (sparseWM2 V₃ 1 2 3) =
    [⊤, ⊤] := by
  decide +kernel

-- Zuker's `V` on a two-base interval that can be closed (minimum hairpin `0`) is the hairpin
-- energy, with no branch penalty.
example : zukerV (fun _ _ : Unit => True) 0 [(), ()]
    { hairpin := fun _ _ => 3, interior := fun _ _ _ _ => 0, multiA := 0, multiB := 1,
      multiC := 0 } 0 2 = ((3 : ℝ) : WithTop ℝ) := by
  rw [zukerV, Zuker.zukerVW]
  dsimp only
  rw [ite_eq_left (by decide)]
  refine min_eq_left (le_min ?_ ?_)
  · refine Finset.le_inf fun a _ => Finset.le_inf fun d _ => ?_
    rw [ite_eq_right (by omega)]
    exact le_top
  · refine Finset.le_inf fun a _ => ?_
    rw [ite_eq_right (by omega)]
    exact le_top

-- Fourth fixture: `W`.
unseal extW fragWM in
example : (List.range 8).map (extW V₄ 0) =
    [0, 0, 0, -4, -4, -4, -4, -8] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 7).map (extW V₄ 1) =
    [0, 0, -4, -4, -4, -4, -8] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (extW V₄ 2) =
    [0, 0, 0, -1, -1, -5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (extW V₄ 3) =
    [0, 0, 0, 0, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (extW V₄ 4) =
    [0, 0, 0, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (extW V₄ 5) =
    [0, 0, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (extW V₄ 6) =
    [0, 0] := by
  decide +kernel

-- Fourth fixture: `W^p`.
unseal extW fragWM in
example : (List.range 8).map (extWp V₄ 0) =
    [⊤, ⊤, 0, -4, -4, -4, -4, -8] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 7).map (extWp V₄ 1) =
    [⊤, ⊤, 0, -4, -4, -4, -8] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (extWp V₄ 2) =
    [⊤, ⊤, 0, 0, -1, -5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (extWp V₄ 3) =
    [⊤, ⊤, 0, 0, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (extWp V₄ 4) =
    [⊤, ⊤, 0, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (extWp V₄ 5) =
    [⊤, ⊤, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (extWp V₄ 6) =
    [⊤, ⊤] := by
  decide +kernel

-- Fourth fixture: `Ŵ^p`, the same rows as `W^p`.
unseal extW fragWM in
example : (List.range 8).map (sparseWp V₄ 0) =
    [⊤, ⊤, 0, -4, -4, -4, -4, -8] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 7).map (sparseWp V₄ 1) =
    [⊤, ⊤, 0, -4, -4, -4, -8] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (sparseWp V₄ 2) =
    [⊤, ⊤, 0, 0, -1, -5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (sparseWp V₄ 3) =
    [⊤, ⊤, 0, 0, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (sparseWp V₄ 4) =
    [⊤, ⊤, 0, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (sparseWp V₄ 5) =
    [⊤, ⊤, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (sparseWp V₄ 6) =
    [⊤, ⊤] := by
  decide +kernel

-- Fourth fixture: `WM`.
unseal extW fragWM in
example : (List.range 8).map (fragWM V₄ 1 ((-1 : ℤ) : WithTop ℤ) 0) =
    [⊤, ⊤, 3, -4, -5, -6, -7, -9] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 7).map (fragWM V₄ 1 ((-1 : ℤ) : WithTop ℤ) 1) =
    [⊤, ⊤, -3, -4, -5, -6, -8] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (fragWM V₄ 1 ((-1 : ℤ) : WithTop ℤ) 2) =
    [⊤, ⊤, ⊤, 0, -1, -6] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (fragWM V₄ 1 ((-1 : ℤ) : WithTop ℤ) 3) =
    [⊤, ⊤, 1, 0, -5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (fragWM V₄ 1 ((-1 : ℤ) : WithTop ℤ) 4) =
    [⊤, ⊤, ⊤, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (fragWM V₄ 1 ((-1 : ℤ) : WithTop ℤ) 5) =
    [⊤, ⊤, -3] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (fragWM V₄ 1 ((-1 : ℤ) : WithTop ℤ) 6) =
    [⊤, ⊤] := by
  decide +kernel

-- Fourth fixture: `WM^p`.
unseal extW fragWM in
example : (List.range 8).map (fragWMp V₄ 1 ((-1 : ℤ) : WithTop ℤ) 0) =
    [⊤, ⊤, ⊤, -4, -5, -6, -7, -9] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 7).map (fragWMp V₄ 1 ((-1 : ℤ) : WithTop ℤ) 1) =
    [⊤, ⊤, ⊤, -4, -5, -6, -8] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (fragWMp V₄ 1 ((-1 : ℤ) : WithTop ℤ) 2) =
    [⊤, ⊤, ⊤, 0, -1, -6] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (fragWMp V₄ 1 ((-1 : ℤ) : WithTop ℤ) 3) =
    [⊤, ⊤, ⊤, 0, -5] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (fragWMp V₄ 1 ((-1 : ℤ) : WithTop ℤ) 4) =
    [⊤, ⊤, ⊤, -4] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (fragWMp V₄ 1 ((-1 : ℤ) : WithTop ℤ) 5) =
    [⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (fragWMp V₄ 1 ((-1 : ℤ) : WithTop ℤ) 6) =
    [⊤, ⊤] := by
  decide +kernel

-- Fourth fixture: `ŴM²`.
unseal extW fragWM in
example : (List.range 8).map (sparseWM2 V₄ 1 ((-1 : ℤ) : WithTop ℤ) 0) =
    [⊤, ⊤, ⊤, ⊤, ⊤, -3, -4, -9] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 7).map (sparseWM2 V₄ 1 ((-1 : ℤ) : WithTop ℤ) 1) =
    [⊤, ⊤, ⊤, ⊤, -2, -3, -8] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (sparseWM2 V₄ 1 ((-1 : ℤ) : WithTop ℤ) 2) =
    [⊤, ⊤, ⊤, ⊤, ⊤, -3] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (sparseWM2 V₄ 1 ((-1 : ℤ) : WithTop ℤ) 3) =
    [⊤, ⊤, ⊤, ⊤, -2] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (sparseWM2 V₄ 1 ((-1 : ℤ) : WithTop ℤ) 4) =
    [⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (sparseWM2 V₄ 1 ((-1 : ℤ) : WithTop ℤ) 5) =
    [⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (sparseWM2 V₄ 1 ((-1 : ℤ) : WithTop ℤ) 6) =
    [⊤, ⊤] := by
  decide +kernel

-- Fourth fixture: interior loops over candidates.
unseal extW fragWM in
example : (List.range 8).map (candInterior V₄ 1 ((-1 : ℤ) : WithTop ℤ) I₁ 0) =
    [⊤, ⊤, ⊤, ⊤, -6, -3, -3, -3] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 7).map (candInterior V₄ 1 ((-1 : ℤ) : WithTop ℤ) I₁ 1) =
    [⊤, ⊤, ⊤, ⊤, ⊤, -3, 0] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (candInterior V₄ 1 ((-1 : ℤ) : WithTop ℤ) I₁ 2) =
    [⊤, ⊤, ⊤, ⊤, -2, 1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (candInterior V₄ 1 ((-1 : ℤ) : WithTop ℤ) I₁ 3) =
    [⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (candInterior V₄ 1 ((-1 : ℤ) : WithTop ℤ) I₁ 4) =
    [⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 3).map (candInterior V₄ 1 ((-1 : ℤ) : WithTop ℤ) I₁ 5) =
    [⊤, ⊤, ⊤] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 2).map (candInterior V₄ 1 ((-1 : ℤ) : WithTop ℤ) I₁ 6) =
    [⊤, ⊤] := by
  decide +kernel

-- Third fixture: interior loops over candidates skip one-base inner intervals.
unseal extW fragWM in
example : (List.range 5).map (candInterior V₃ 1 2 I₁ 0) =
    [⊤, ⊤, ⊤, ⊤, -3] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 4).map (candInterior V₃ 1 2 I₁ 1) =
    [⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

-- Third fixture: the candidate sets and term counts skip one-base intervals.
unseal extW fragWM in
example : wCandidates V₃ 4 = {(0, 4), (1, 2)} := by
  decide +kernel

unseal extW fragWM in
example : wmCandidates V₃ 1 2 4 = {(0, 3), (0, 4), (1, 2), (2, 2)} := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (sparseWpTerms V₃ 0) = [1, 1, 1, 2, 1] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 5).map (sparseWM2Terms V₃ 1 2 0) = [1, 1, 1, 2, 2] := by
  decide +kernel

-- Candidates of the first fixture: `[1, 5]` (length `5`) is a W-candidate but not a
-- WM-candidate, `[1, 2]`, `[3, 4]` and `[4, 5]` are WM-candidates but not W-candidates.
unseal extW fragWM in
example : wCandidates V₁ 6 = {(0, 3), (1, 5), (2, 2), (2, 3)} := by
  decide +kernel

unseal extW fragWM in
example : wmCandidates V₁ b₁ c₁ 6 = {(0, 3), (1, 2), (2, 2), (2, 3), (3, 2), (4, 2)} := by
  decide +kernel

unseal extW fragWM in
example : IsWCandidate V₁ 1 5 ∧ ¬ IsWMCandidate V₁ b₁ c₁ 1 5 := by
  decide +kernel

unseal extW fragWM in
example : ¬ IsWCandidate V₁ 3 2 ∧ IsWMCandidate V₁ b₁ c₁ 3 2 := by
  decide +kernel

-- Second fixture candidates.
unseal extW fragWM in
example : wCandidates V₂ 6 = {(1, 2), (1, 4), (2, 3), (3, 3), (4, 2)} := by
  decide +kernel

unseal extW fragWM in
example : wmCandidates V₂ 2 1 6 = {(0, 2), (0, 6), (1, 2), (1, 4), (2, 3), (3, 3), (4, 2)} := by
  decide +kernel

-- Term counts of the sparsified minimizations over all intervals of the first fixture, below
-- the bound `6² + 6 · Z` of `sum_sparseWpTerms_le` (`Z_W = 4`) and of
-- `sum_sparseWM2Terms_le` (`Z_WM = 6`).
unseal extW fragWM in
example :
    ∑ i ∈ Finset.range 6, ∑ len ∈ Finset.Icc 2 (6 - i), sparseWpTerms V₁ i len = 20 := by
  decide +kernel

unseal extW fragWM in
example :
    ∑ i ∈ Finset.range 6, ∑ len ∈ Finset.Icc 2 (6 - i), sparseWM2Terms V₁ b₁ c₁ i len = 27 := by
  decide +kernel

unseal extW fragWM in
example : (List.range 7).map (sparseWpTerms V₁ 0) = [1, 1, 1, 1, 2, 2, 2] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 7).map (sparseWM2Terms V₁ b₁ c₁ 0) =
    [1, 1, 1, 2, 2, 3, 2] := by
  decide +kernel

-- The unsparsified `W^p` reads `C(7, 3) = 35` terms on a sequence of length `6`.
example : ∑ i ∈ Finset.range 6, ∑ len ∈ Finset.Icc 2 (6 - i), (len - 1) = 35 := by
  rw [sum_extWpTerms]
  rfl

-- Interior loops over candidates only.
unseal extW fragWM in
example : (List.range 7).map (candInterior V₁ b₁ c₁ I₁ 0) =
    [⊤, ⊤, ⊤, ⊤, -1, -1, -3] := by
  decide +kernel

unseal extW fragWM in
example : (List.range 6).map (candInterior V₁ b₁ c₁ I₁ 1) =
    [⊤, ⊤, ⊤, ⊤, -4, -6] := by
  decide +kernel

end Cslib.Bioinformatics.RNA.SparseZuker
