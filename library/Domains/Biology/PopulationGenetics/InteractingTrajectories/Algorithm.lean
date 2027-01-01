/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Example
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computing the resident type at declared cost `3 n + 2`

This module states Theorem 3.3 of Friedl, Nemkin and Tóbiás in the form that declared costs allow
(`residentType_linear_time`): the residency computation has declared cost at most `3 n + 2` and
computes the resident type `t ↦ ϱ(t)` of every finite ordered input of size `n`, and for every
`n ≥ 1` some input of size `n` needs a residency list of at least `n` entries. Declared `TimeM`
costs are annotations under a cost model, not a machine's running time, so the source's `Θ(n)` is
not stated as such.

The residency computation (`residencies`, for Algorithm 1 of the source) processes the births in
order. It keeps an array `HL` of half-lines `(t_i, p_i, b_i, y_i)` and an array `R` of residencies
`(s_j, m_j)`: the half-line `m_j` is on top of the upper envelope from the time `s_j` until the next
residency starts. For each birth `(t_i, a_i)` a forward search moves a pointer to the residency
containing `t_i`, whose half-line `p_i` is the parent; the new half-line starts one below it with
slope `b_{p_i} + a_i`; a backward search removes the residencies on which the new half-line is above
the envelope and appends the residency of the new half-line from its crossing time with the last
remaining one, unless the new half-line is not steeper than it. The result is correct for every
ordered input (`residencies_correct`): the residency array represents the steepest top line of the
envelope at every `s ≥ 0`, which is `ϱ(s)` by the line-envelope representation, and the half-lines
are the continued lines.

## Cost model

One unit per birth, per forward move and per removed residency; comparisons, arithmetic and array
operations are free. The forward pointer only moves forward and each half-line is appended at most
once, so a list of `n` births costs at most `3 n + 2` (`residencies_time_le`).

## The lower bound

For every `n ≥ 1`, the quadratic-kinks input has `n` resident changes, with `ϱ(σ_k) = k` at its
resident change times `σ_1 < ⋯ < σ_n`; a residency list representing `ϱ` therefore holds each of the
types `1, …, n`, so it has at least `n` entries. Any algorithm that outputs such a list takes at
least one step per entry, which is the source's argument for the lower half of `Θ(n)`: the bound
proved here is a bound on the size of the output, not on the time of every algorithm.

## References

* K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*, Random Structures & Algorithms 69 (2026),
  e70087, https://doi.org/10.1002/rsa.70087; numbering of arXiv:2502.11561v4 (the version read).
-/

@[expose] public section

open Set Finset Cslib.Algorithms.Lean TimeM

namespace Domains.Biology.PopulationGenetics.InteractingTrajectories

-- A half-line `(t_i, p_i, b_i, y_i)`: it starts at `(t_i, y_i)` with slope `b_i`, and `p_i` is its
-- parent.
structure HalfLine where
  /-- The time `t_i` at which the half-line starts. -/
  start : ℝ
  /-- Its parent `p_i`. -/
  parent : ℕ
  /-- Its slope `b_i`. -/
  slope : ℝ
  /-- The height `y_i` at which it starts. -/
  y : ℝ

instance : Inhabited HalfLine := ⟨⟨0, 0, 0, 1⟩⟩

-- The time at which the lines through two half-lines meet.
noncomputable def HalfLine.cross (L M : HalfLine) : ℝ :=
  ((L.y - L.slope * L.start) - (M.y - M.slope * M.start)) / (M.slope - L.slope)

-- The forward search: move to the next residency while it starts at or before `τ`, one unit per
-- move.
noncomputable def forwardSearch (R : Array (ℝ × ℕ)) (τ : ℝ) (j : ℕ) : TimeM ℕ ℕ :=
  if h : j + 1 < R.size then
    if R[j + 1].1 ≤ τ then do
      ✓
      forwardSearch R τ (j + 1)
    else pure j
  else pure j
termination_by R.size - j

-- The backward search: remove the last residencies while the new half-line is steeper and crosses
-- their lines before they start, one unit per removal, then append the new residency at the
-- crossing time if the new half-line is steeper.
noncomputable def backwardSearch (HL : Array HalfLine) (M : HalfLine) (i : ℕ)
    (R : Array (ℝ × ℕ)) : TimeM ℕ (Array (ℝ × ℕ)) :=
  if h : 0 < R.size then
    if (HL.getD R[R.size - 1].2 default).slope < M.slope then
      if (HL.getD R[R.size - 1].2 default).cross M < R[R.size - 1].1 then do
        ✓
        backwardSearch HL M i R.pop
      else pure (R.push ((HL.getD R[R.size - 1].2 default).cross M, i))
    else pure R
  else pure R
termination_by R.size
decreasing_by simp only [Array.size_pop]; omega

-- The half-line of the birth `(τ, α)`: one below its parent at `τ`, with slope the parent's plus
-- `α`.
noncomputable def newHalfLine (HL : Array HalfLine) (R : Array (ℝ × ℕ)) (j' : ℕ) (τ α : ℝ) :
    HalfLine :=
  ⟨τ, (R.getD j' (0, 0)).2, (HL.getD (R.getD j' (0, 0)).2 default).slope + α,
    (HL.getD (R.getD j' (0, 0)).2 default).y +
      (HL.getD (R.getD j' (0, 0)).2 default).slope *
        (τ - (HL.getD (R.getD j' (0, 0)).2 default).start) - 1⟩

-- The main loop of the residency computation, one unit per birth.
noncomputable def residencyLoop :
    Array HalfLine → Array (ℝ × ℕ) → ℕ → List (ℝ × ℝ) →
      TimeM ℕ (Array (ℝ × ℕ) × Array HalfLine)
  | HL, R, _, [] => pure (R, HL)
  | HL, R, j, (τ, α) :: rest => do
      ✓
      let j' ← forwardSearch R τ j
      let M := newHalfLine HL R j' τ α
      let R' ← backwardSearch (HL.push M) M HL.size R
      residencyLoop (HL.push M) R' j' rest

/-- **Residency computation for interacting trajectories.** For the births
$(t_1, a_1), \ldots, (t_n, a_n)$, start from the half-line array holding $(0, 0, 0, 1)$ (start time,
parent, slope, height at the start) and the residency array holding $(0, 0)$ (start time, type), and
process the births in order. For the birth $(t_i, a_i)$: move a pointer forward, from where it was,
as long as the next residency starts at or before $t_i$, one unit per move; with $(s_j, m_j)$ the
residency reached and $P$ the half-line $m_j$, append the half-line
$(t_i, m_j, b_P + a_i, y_P + b_P (t_i - t_P) - 1)$; then, while the residency array is nonempty and
the new half-line $M$ is steeper than the half-line $L$ of its last residency $(s, m)$: if the lines
through $L$ and $M$ meet at a time $x < s$, remove that residency, one unit per removal, and
otherwise append the residency $(x, i)$ and stop. One unit is also charged per birth, and nothing
else is counted. The result is the residency array and the half-line array.

Source: introduced here, for Algorithm 1 of Friedl, Nemkin and Tóbiás (Random Structures &
Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Section 4.2, Algorithm 1; numbering
of arXiv:2502.11561v4 (the version read)), which is stated there as pseudocode for a nondegenerate
ordered input, without a cost model. -/
noncomputable def residencies (β : List (ℝ × ℝ)) : TimeM ℕ (Array (ℝ × ℕ) × Array HalfLine) :=
  residencyLoop #[default] #[(0, 0)] 0 β

/-- **Residency lookup for interacting trajectories.** The type of the last residency of the list
$R$ whose start time is at most $s$, and $0$ if there is none.

Source: introduced here, for the evaluation of $t \mapsto \varrho(t)$ from its ordered array of
breakpoints of Friedl, Nemkin and Tóbiás (Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Section 3 before Theorem 3.3; numbering of arXiv:2502.11561v4
(the version read)), which is done there by binary search. -/
noncomputable def residencyAt (R : List (ℝ × ℕ)) (s : ℝ) : ℕ :=
  R.foldl (fun d e => if e.1 ≤ s then e.2 else d) 0

/-! ### The cost -/

private theorem forwardSearch_spec (R : Array (ℝ × ℕ)) (τ : ℝ) (j : ℕ) :
    j ≤ (forwardSearch R τ j).ret ∧
      (forwardSearch R τ j).time + (R.size - (forwardSearch R τ j).ret) ≤ R.size - j := by
  rw [forwardSearch]
  split_ifs with h1 h2
  · have ih := forwardSearch_spec R τ (j + 1)
    simp only [time_bind, time_tick, ret_bind] at ih ⊢
    omega
  · simp
  · simp
termination_by R.size - j

private theorem backwardSearch_time (HL : Array HalfLine) (M : HalfLine) (i : ℕ)
    (R : Array (ℝ × ℕ)) :
    (backwardSearch HL M i R).time + (backwardSearch HL M i R).ret.size ≤ R.size + 1 := by
  rw [backwardSearch]
  split_ifs with h1 h2 h3
  · have ih := backwardSearch_time HL M i R.pop
    simp only [time_bind, time_tick, ret_bind, Array.size_pop] at ih ⊢
    omega
  · simp [Array.size_push]
  · simp
  · simp
termination_by R.size
decreasing_by simp only [Array.size_pop]; omega

private theorem residencyLoop_time : ∀ (HL : Array HalfLine) (R : Array (ℝ × ℕ)) (j : ℕ)
    (β : List (ℝ × ℝ)), (residencyLoop HL R j β).time ≤ 3 * β.length + (R.size - j) + R.size
  | HL, R, j, [] => by simp [residencyLoop]
  | HL, R, j, (τ, α) :: rest => by
    simp only [residencyLoop, time_bind, time_tick, List.length_cons]
    generalize hf : forwardSearch R τ j = f
    have h1 := forwardSearch_spec R τ j
    rw [hf] at h1
    generalize hM : newHalfLine HL R f.ret τ α = M
    generalize hb : backwardSearch (HL.push M) M HL.size R = b
    have h2 := backwardSearch_time (HL.push M) M HL.size R
    rw [hb] at h2
    have h3 := residencyLoop_time (HL.push M) b.ret f.ret rest
    omega

/-- **The residency computation for interacting trajectories has declared cost at most $3 n + 2$.**
For every list of $n$ births, the residency computation has declared cost at most $3 n + 2$ under
its cost model: one unit per birth, per forward move and per removed residency.

The cost model is chosen here, and the bound $3 n + 2$ is derived here.

Source's version: the proof of Theorem 3.3 states that Algorithm 1 has runtime $O(n)$, since both of
its searches pass each half-line at most once.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, proof of Theorem 3.3 (Section 4.2); numbering of
arXiv:2502.11561v4 (the version read). -/
theorem residencies_time_le (β : List (ℝ × ℝ)) : (residencies β).time ≤ 3 * β.length + 2 := by
  have := residencyLoop_time #[default] #[(0, 0)] 0 β
  simp only [List.size_toArray, List.length_cons, List.length_nil] at this
  unfold residencies
  omega

/-! ### Lookups in a residency list -/

private theorem residencyAt_append (L : List (ℝ × ℕ)) (e : ℝ × ℕ) (s : ℝ) :
    residencyAt (L ++ [e]) s = if e.1 ≤ s then e.2 else residencyAt L s := by
  simp [residencyAt, List.foldl_append]

private theorem foldl_of_gt (L : List (ℝ × ℕ)) (s : ℝ) (d : ℕ) (h : ∀ e ∈ L, s < e.1) :
    L.foldl (fun d e => if e.1 ≤ s then e.2 else d) d = d := by
  induction L generalizing d with
  | nil => rfl
  | cons e L ih =>
    simp only [List.foldl_cons]
    rw [ite_eq_right (not_le.2 (h e List.mem_cons_self))]
    exact ih _ fun e he => h e (List.mem_cons_of_mem _ he)

private theorem residencyAt_eq_of_index {L : List (ℝ × ℕ)} (hL : L.Pairwise fun e f => e.1 ≤ f.1)
    {j : ℕ} (hj : j < L.length) {s : ℝ} (h1 : L[j].1 ≤ s)
    (h2 : ∀ h : j + 1 < L.length, s < L[j + 1].1) : residencyAt L s = L[j].2 := by
  rw [residencyAt]
  conv_lhs => rw [← List.take_append_drop (j + 1) L]
  rw [List.foldl_append, List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons,
    List.foldl_nil, ite_eq_left h1]
  apply foldl_of_gt
  intro e he
  have hlen : j + 1 < L.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at he
    simp at he
  rw [List.drop_eq_getElem_cons hlen] at he
  rcases List.mem_cons.1 he with rfl | he
  · exact h2 hlen
  · have hp := (hL.drop (i := j + 1))
    rw [List.drop_eq_getElem_cons hlen] at hp
    exact (h2 hlen).trans_le ((List.pairwise_cons.1 hp).1 e he)

/-! ### Adding a line to the envelope -/

private theorem topIndex_succ (ℓ : ℕ → Line) (k : ℕ) (s : ℝ) :
    topIndex ℓ (k + 1) s =
      if env ℓ k s < (ℓ (k + 1)).eval s ∨
          (env ℓ k s = (ℓ (k + 1)).eval s ∧ envSlope ℓ k s < (ℓ (k + 1)).b)
      then k + 1 else topIndex ℓ k s := by
  have hE := env_succ ℓ k s
  set E := env ℓ k s
  set M := ℓ (k + 1)
  have hmemk : ∀ {j}, j ∈ tops ℓ (k + 1) s ↔ (j ≤ k ∧ (ℓ j).eval s = env ℓ (k + 1) s) ∨
      (j = k + 1 ∧ M.eval s = env ℓ (k + 1) s) := by
    intro j
    rw [mem_tops]
    constructor
    · rintro ⟨hj, he⟩
      rcases Nat.lt_or_eq_of_le hj with h | rfl
      · exact Or.inl ⟨by omega, he⟩
      · exact Or.inr ⟨rfl, he⟩
    · rintro (⟨hj, he⟩ | ⟨rfl, he⟩)
      · exact ⟨by omega, he⟩
      · exact ⟨le_rfl, he⟩
  -- the filter defining `topIndex`
  have key : ∀ F : Finset ℕ, ∀ hF : F.Nonempty,
      ((tops ℓ (k + 1) s).filter fun j => (ℓ j).b = envSlope ℓ (k + 1) s) = F →
        topIndex ℓ (k + 1) s = F.min' hF := by
    intro F hF h
    unfold topIndex
    simp only [h]
  split_ifs with hc
  · -- the new line is the top with the largest slope
    have hF : ((tops ℓ (k + 1) s).filter fun j => (ℓ j).b = envSlope ℓ (k + 1) s) = {k + 1} := by
      rcases hc with hlt | ⟨heq, hsl⟩
      · have hE' : env ℓ (k + 1) s = M.eval s := by rw [hE]; exact max_eq_right hlt.le
        have hT : tops ℓ (k + 1) s = {k + 1} := by
          ext j
          rw [hmemk, Finset.mem_singleton, hE']
          constructor
          · rintro (⟨hj, he⟩ | ⟨rfl, -⟩)
            · have := eval_le_env ℓ hj s; linarith
            · rfl
          · rintro rfl; exact Or.inr ⟨rfl, rfl⟩
        rw [hT, envSlope_of_tops_singleton ℓ hT, Finset.filter_singleton, ite_eq_left rfl]
      · have hE' : env ℓ (k + 1) s = M.eval s := by rw [hE, heq, max_self]
        have hS : envSlope ℓ (k + 1) s = M.b := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun j hj => ?_
            rcases hmemk.1 hj with ⟨hjk, he⟩ | ⟨rfl, -⟩
            · rw [hE', ← heq] at he
              exact (le_envSlope (mem_tops.2 ⟨hjk, he⟩)).trans hsl.le
            · exact le_rfl
          · exact le_envSlope (hmemk.2 (Or.inr ⟨rfl, hE'.symm⟩))
        ext j
        rw [Finset.mem_filter, hS, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, hb⟩
          rcases hmemk.1 hj with ⟨hjk, he⟩ | ⟨h, -⟩
          · rw [hE', ← heq] at he
            have := le_envSlope (mem_tops.2 ⟨hjk, he⟩)
            linarith
          · exact h
        · rintro rfl; exact ⟨hmemk.2 (Or.inr ⟨rfl, hE'.symm⟩), rfl⟩
    rw [key {k + 1} (Finset.singleton_nonempty _) hF, Finset.min'_singleton]
  · push Not at hc
    obtain ⟨hle, hsl⟩ := hc
    rcases hle.lt_or_eq with hlt | heq
    · -- the new line is below the envelope
      have hsl_eq : envSlope ℓ (k + 1) s = envSlope ℓ k s :=
        Finset.sup'_congr _ (tops_succ_of_lt ℓ hlt) fun _ _ => rfl
      unfold topIndex
      simp only [tops_succ_of_lt ℓ hlt, hsl_eq]
    · -- the new line touches the envelope, no steeper than it
      have hsl' := hsl heq.symm
      have hE' : env ℓ (k + 1) s = E := by rw [hE, heq, max_self]
      have hS : envSlope ℓ (k + 1) s = envSlope ℓ k s := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun j hj => ?_
          rcases hmemk.1 hj with ⟨hjk, he⟩ | ⟨rfl, -⟩
          · rw [hE'] at he; exact le_envSlope (mem_tops.2 ⟨hjk, he⟩)
          · exact hsl'
        · obtain ⟨r, hr, e1, e2⟩ := exists_top ℓ k s
          rw [← e2]
          exact le_envSlope (hmemk.2 (Or.inl ⟨hr, by rw [hE']; exact e1⟩))
      have hF : ((tops ℓ (k + 1) s).filter fun j => (ℓ j).b = envSlope ℓ (k + 1) s) =
          ((tops ℓ k s).filter fun j => (ℓ j).b = envSlope ℓ k s) ∪
            (if M.b = envSlope ℓ k s then {k + 1} else ∅) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_union, hS]
        constructor
        · rintro ⟨hj, hb⟩
          rcases hmemk.1 hj with ⟨hjk, he⟩ | ⟨rfl, -⟩
          · rw [hE'] at he; exact Or.inl ⟨mem_tops.2 ⟨hjk, he⟩, hb⟩
          · right; rw [ite_eq_left hb]; exact Finset.mem_singleton_self _
        · rintro (⟨hj, hb⟩ | h)
          · exact ⟨hmemk.2 (Or.inl ⟨(mem_tops.1 hj).1, by rw [hE']; exact (mem_tops.1 hj).2⟩), hb⟩
          · split_ifs at h with hb
            · rw [Finset.mem_singleton.1 h]
              exact ⟨hmemk.2 (Or.inr ⟨rfl, by rw [hE']; exact heq⟩), hb⟩
            · simp at h
      have hne : ((tops ℓ k s).filter fun j => (ℓ j).b = envSlope ℓ k s).Nonempty := by
        obtain ⟨r, hr, e1, e2⟩ := exists_top ℓ k s
        exact ⟨r, Finset.mem_filter.2 ⟨mem_tops.2 ⟨hr, e1⟩, e2⟩⟩
      rw [key _ (hne.mono Finset.subset_union_left) hF]
      unfold topIndex
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.min'_mem _ _))
      · refine Finset.le_min' _ _ _ fun j hj => ?_
        rcases Finset.mem_union.1 hj with hj | hj
        · exact Finset.min'_le _ _ hj
        · split_ifs at hj
          · rw [Finset.mem_singleton.1 hj]
            have := (mem_tops.1 (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1).1
            omega
          · simp at hj

/-! ### The forward search -/

private theorem forwardSearch_correct (R : Array (ℝ × ℕ)) (τ : ℝ) (j : ℕ) (hj : j < R.size)
    (hjτ : R[j].1 ≤ τ) :
    ∃ h : (forwardSearch R τ j).ret < R.size, R[(forwardSearch R τ j).ret].1 ≤ τ ∧
      ∀ h' : (forwardSearch R τ j).ret + 1 < R.size, τ < R[(forwardSearch R τ j).ret + 1].1 := by
  rw [forwardSearch]
  split_ifs with h1 h2
  · simp only [ret_bind]
    exact forwardSearch_correct R τ (j + 1) h1 h2
  · simp only [ret_pure]
    exact ⟨hj, hjτ, fun _ => not_le.1 h2⟩
  · simp only [ret_pure]
    exact ⟨hj, hjτ, fun h' => absurd h' h1⟩
termination_by R.size - j

/-! ### The backward search -/

-- The line through a half-line.
def HalfLine.toLine (H : HalfLine) : Line := ⟨H.start, H.y, H.slope⟩

private theorem HalfLine.cross_spec {L M : HalfLine} (h : L.slope < M.slope) (s : ℝ) :
    M.toLine.eval s - L.toLine.eval s = (M.slope - L.slope) * (s - L.cross M) := by
  have hne : M.slope - L.slope ≠ 0 := by linarith
  unfold HalfLine.toLine HalfLine.cross Line.eval
  field_simp
  ring

private theorem toList_eq_pop_append {R : Array (ℝ × ℕ)} (h : 0 < R.size) :
    R.toList = R.pop.toList ++ [R[R.size - 1]] := by
  rw [Array.toList_pop]
  have hne : R.toList ≠ [] := by
    rw [Ne, ← List.length_eq_zero_iff, Array.length_toList]; omega
  have e : R.toList.getLast hne = R[R.size - 1] := by
    rw [List.getLast_eq_getElem]; simp
  conv_lhs => rw [← List.dropLast_append_getLast hne, e]

-- The shape of a residency list for the envelope of `ℓ_0, …, ℓ_i`: it starts with `(0, 0)`, its
-- start times are sorted, each residency's line is on the envelope at its start, and the slopes
-- increase strictly along it.
private structure Shape (ℓ : ℕ → Line) (i : ℕ) (L : List (ℝ × ℕ)) : Prop where
  head : L.head? = some (0, 0)
  sorted : L.Pairwise fun e f => e.1 ≤ f.1
  on_env : ∀ e ∈ L, e.2 ≤ i ∧ (ℓ e.2).eval e.1 = env ℓ i e.1
  slopes : L.Pairwise fun e f => (ℓ e.2).b < (ℓ f.2).b

private theorem Shape.starts_nonneg {ℓ : ℕ → Line} {i : ℕ} {L : List (ℝ × ℕ)} (h : Shape ℓ i L) :
    ∀ e ∈ L, 0 ≤ e.1 := by
  intro e he
  cases L with
  | nil => simp at he
  | cons f L =>
    have hf : f = (0, 0) := by simpa using h.head
    rcases List.mem_cons.1 he with rfl | he
    · rw [hf]
    · have := (List.pairwise_cons.1 h.sorted).1 e he
      rw [hf] at this
      exact this

private theorem backwardSearch_correct (ℓ : ℕ → Line) (i : ℕ) (HL : Array HalfLine) (Mh : HalfLine)
    (hHL : ∀ m ≤ i, (HL.getD m default).toLine = ℓ m) (hM : Mh.toLine = ℓ (i + 1))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hbelow : ∀ s ≤ τ, (ℓ (i + 1)).eval s < env ℓ i s)
    (hstart : (ℓ (i + 1)).eval τ = env ℓ i τ - 1)
    (halive : ∀ m ≤ i, ∀ s, τ ≤ s → (ℓ m).eval s = env ℓ i s → env ℓ i τ - 1 < (ℓ m).eval τ)
    (R : Array (ℝ × ℕ)) (σo : Option ℝ) (hS : Shape ℓ i R.toList)
    (hP1 : ∀ s, 0 ≤ s → (∀ σ ∈ σo, s < σ) → topIndex ℓ i s = residencyAt R.toList s)
    (hP2 : ∀ σ ∈ σo, ∀ s, σ ≤ s → env ℓ i s < (ℓ (i + 1)).eval s)
    (hP5 : ∀ σ ∈ σo, ∀ e ∈ R.toList, (ℓ e.2).b < (ℓ (i + 1)).b ∧ e.1 ≤ σ) :
    Shape ℓ (i + 1) (backwardSearch HL Mh (i + 1) R).ret.toList ∧
      (∀ s, 0 ≤ s → topIndex ℓ (i + 1) s =
        residencyAt (backwardSearch HL Mh (i + 1) R).ret.toList s) ∧
      (∀ k, k < R.size → (R.toList.getD k (0, 0)).1 ≤ τ →
        k < (backwardSearch HL Mh (i + 1) R).ret.size ∧
          (backwardSearch HL Mh (i + 1) R).ret.toList.getD k (0, 0) = R.toList.getD k (0, 0)) := by
  have hne : 0 < R.size := by
    have h := hS.head
    rw [← Array.length_toList]
    cases hR : R.toList with
    | nil => rw [hR] at h; simp at h
    | cons _ _ => simp
  have hsplit := toList_eq_pop_append hne
  obtain ⟨e, he⟩ : ∃ e, R[R.size - 1] = e := ⟨_, rfl⟩
  rw [he] at hsplit
  have he_mem : e ∈ R.toList := by rw [hsplit]; simp
  obtain ⟨hm_le, hm_env⟩ := hS.on_env e he_mem
  have hLine := hHL e.2 hm_le
  have hLb : (HL.getD e.2 default).slope = (ℓ e.2).b := by rw [← hLine]; rfl
  have hMb : Mh.slope = (ℓ (i + 1)).b := by rw [← hM]; rfl
  have hstarts := hS.starts_nonneg
  have hsorted := hS.sorted
  have hslopes := hS.slopes
  rw [hsplit, List.pairwise_append] at hsorted hslopes
  have hlast : ∀ f ∈ R.pop.toList, f.1 ≤ e.1 ∧ (ℓ f.2).b < (ℓ e.2).b := fun f hf =>
    ⟨hsorted.2.2 f hf e (List.mem_singleton_self e), hslopes.2.2 f hf e (List.mem_singleton_self e)⟩
  -- the value of the lookup at and after the last start
  have hlook : ∀ s, residencyAt R.toList s = if e.1 ≤ s then e.2 else residencyAt R.pop.toList s :=
    fun s => by rw [hsplit, residencyAt_append]
  -- residencies starting where the new line is above the envelope come after `τ`
  have hafter : ∀ s, env ℓ i s < (ℓ (i + 1)).eval s → τ < s := fun s hs => by
    by_contra h
    push Not at h
    exact absurd hs (not_lt.2 (hbelow s h).le)
  rw [backwardSearch]
  split_ifs with h2 h3
  · -- remove the last residency
    simp only [ret_bind]
    rw [he] at h2 h3
    rw [hLb, hMb] at h2
    have hcross : ∀ s, (ℓ (i + 1)).eval s - (ℓ e.2).eval s =
        ((ℓ (i + 1)).b - (ℓ e.2).b) * (s - (HL.getD e.2 default).cross Mh) := fun s => by
      have := HalfLine.cross_spec (L := HL.getD e.2 default) (M := Mh)
        (by rw [hLb, hMb]; exact h2) s
      rw [hM, hLine, hLb, hMb] at this
      exact this
    -- the new line is above the envelope from `e.1` on
    have habove : ∀ s, e.1 ≤ s → env ℓ i s < (ℓ (i + 1)).eval s := by
      intro s hs
      by_cases hσ : ∀ σ ∈ σo, s < σ
      · have hti := hP1 s ((hstarts e he_mem).trans hs) hσ
        rw [hlook, ite_eq_left hs] at hti
        have hmem := (topIndex_mem ℓ i s).1
        rw [hti] at hmem
        rw [← (mem_tops.1 hmem).2]
        have := hcross s
        nlinarith [mul_pos (sub_pos.2 h2) (show 0 < s - (HL.getD e.2 default).cross Mh by linarith)]
      · push Not at hσ
        obtain ⟨σ, hσ1, hσ2⟩ := hσ
        exact hP2 σ hσ1 s hσ2
    have hτe : τ < e.1 := hafter e.1 (habove e.1 le_rfl)
    have hlen : 2 ≤ R.toList.length := by
      by_contra hc
      have h1' : R.toList = [e] := by
        rw [hsplit] at hc ⊢
        have : R.pop.toList = [] := by
          rw [List.length_append] at hc
          simp only [List.length_singleton] at hc
          exact List.eq_nil_of_length_eq_zero (by omega)
        rw [this]; rfl
      have := hS.head
      rw [h1'] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      rw [this] at hτe
      simp only at hτe
      linarith
    have hS' : Shape ℓ i R.pop.toList := by
      refine ⟨?_, hsorted.1,
        fun f hf => hS.on_env f (by rw [hsplit]; exact List.mem_append_left _ hf),
        hslopes.1⟩
      have := hS.head
      rw [hsplit] at this
      cases hp : R.pop.toList with
      | nil =>
        rw [hsplit, hp] at hlen
        simp at hlen
      | cons f L => rw [hp] at this; simpa using this
    have := backwardSearch_correct ℓ i HL Mh hHL hM hτ0 hbelow hstart halive R.pop (some e.1) hS'
      (fun s hs hσ => by
        have hs' : s < e.1 := hσ e.1 rfl
        rw [hP1 s hs (fun σ hσo => hs'.trans_le (by
          rcases hP5 σ hσo e he_mem with ⟨-, h⟩; exact h)), hlook, ite_eq_right (not_le.2 hs')])
      (fun σ hσ s hs => by
        simp only [Option.mem_def, Option.some.injEq] at hσ
        subst hσ
        exact habove s hs)
      (fun σ hσ f hf => by
        simp only [Option.mem_def, Option.some.injEq] at hσ
        subst hσ
        exact ⟨(hlast f hf).2.trans h2, (hlast f hf).1⟩)
    refine ⟨this.1, this.2.1, fun k hk hkτ => ?_⟩
    have hplen : R.pop.toList.length = R.size - 1 := by simp
    have hkpop : k < R.pop.size := by
      rw [Array.size_pop]
      by_contra hc
      have hk' : k = R.pop.toList.length := by omega
      rw [hsplit, hk', List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self] at hkτ
      simp only [List.getD_cons_zero] at hkτ
      linarith
    have hget : R.toList.getD k (0, 0) = R.pop.toList.getD k (0, 0) := by
      rw [hsplit, List.getD_append _ _ _ _ (by simpa using hkpop)]
    obtain ⟨hk', hk''⟩ := this.2.2 k hkpop (by rw [← hget]; exact hkτ)
    exact ⟨hk', by rw [hk'', hget]⟩
  · -- append the new residency
    simp only [ret_pure]
    generalize hxg : (HL.getD R[R.size - 1].2 default).cross Mh = x
    rw [he] at h2 h3 hxg
    rw [hLb, hMb] at h2
    push Not at h3
    rw [hxg] at h3
    have hcross : ∀ s, (ℓ (i + 1)).eval s - (ℓ e.2).eval s =
        ((ℓ (i + 1)).b - (ℓ e.2).b) * (s - x) :=
      fun s => by
        have := HalfLine.cross_spec (L := HL.getD e.2 default) (M := Mh)
          (by rw [hLb, hMb]; exact h2) s
        rw [hM, hLine, hLb, hMb, hxg] at this
        exact this
    have hx0 : 0 ≤ x := (hstarts e he_mem).trans h3
    -- `x` is before the start of the last removed residency
    have hxσ : ∀ σ ∈ σo, x < σ := by
      intro σ hσ
      have h1' := hP2 σ hσ σ le_rfl
      have h2' := eval_le_env ℓ hm_le σ
      have := hcross σ
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (sub_pos.2 h2).le (sub_nonneg.2 hc)]
    -- on `[x, σ)` the envelope is `ℓ_{e.2}`
    have hon : ∀ s, x ≤ s → (∀ σ ∈ σo, s < σ) →
        topIndex ℓ i s = e.2 := fun s hs hσ => by
      rw [hP1 s (hx0.trans hs) hσ, hlook, ite_eq_left (h3.trans hs)]
    have hbelowx : ∀ s, s ≤ x → (ℓ (i + 1)).eval s ≤ env ℓ i s := fun s hs => by
      have := hcross s
      have h2' := eval_le_env ℓ hm_le s
      nlinarith [mul_nonneg (sub_pos.2 h2).le (sub_nonneg.2 hs)]
    have hEx : env ℓ i x = (ℓ e.2).eval x := by
      have hmem := (topIndex_mem ℓ i x).1
      rw [hon x le_rfl hxσ] at hmem
      exact (mem_tops.1 hmem).2.symm
    have hMx : (ℓ (i + 1)).eval x = (ℓ e.2).eval x := by
      have := hcross x; rw [sub_self, mul_zero] at this; linarith
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [Array.toList_push]
      have := hS.head
      cases hR : R.toList with
      | nil => rw [hR] at this; simp at this
      | cons f L => rw [hR] at this; simpa using this
    · rw [Array.toList_push, List.pairwise_append]
      refine ⟨hS.sorted, List.pairwise_singleton _ _, fun f hf g hg => ?_⟩
      rw [List.mem_singleton.1 hg]
      rw [hsplit] at hf
      rcases List.mem_append.1 hf with hf | hf
      · exact (hlast f hf).1.trans h3
      · rw [List.mem_singleton.1 hf]; exact h3
    · intro f hf
      rw [Array.toList_push] at hf
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨hf1, hf2⟩ := hS.on_env f hf
        refine ⟨by omega, ?_⟩
        rw [env_succ, max_eq_left (by
          have hfx : f.1 ≤ x := by
            rw [hsplit] at hf
            rcases List.mem_append.1 hf with hf | hf
            · exact (hlast f hf).1.trans h3
            · rw [List.mem_singleton.1 hf]; exact h3
          exact hbelowx f.1 hfx), hf2]
      · rw [List.mem_singleton.1 hf]
        refine ⟨le_rfl, ?_⟩
        simp only
        rw [env_succ, hEx, hMx, max_self]
    · rw [Array.toList_push, List.pairwise_append]
      refine ⟨hS.slopes, List.pairwise_singleton _ _, fun f hf g hg => ?_⟩
      rw [List.mem_singleton.1 hg]
      simp only
      rw [hsplit] at hf
      rcases List.mem_append.1 hf with hf | hf
      · exact (hlast f hf).2.trans h2
      · rw [List.mem_singleton.1 hf]; exact h2
    · intro s hs
      rw [Array.toList_push, residencyAt_append, topIndex_succ]
      simp only
      by_cases hxs : x ≤ s
      · rw [ite_eq_left hxs, ite_eq_left]
        by_cases hσ : ∀ σ ∈ σo, s < σ
        · have hti := hon s hxs hσ
          have hmem := topIndex_mem ℓ i s
          rw [hti] at hmem
          have hEs := (mem_tops.1 hmem.1).2
          rcases hxs.lt_or_eq with hlt | heq
          · left
            rw [← hEs]
            have := hcross s
            nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 hlt)]
          · right
            subst heq
            exact ⟨by rw [hEx, hMx], by rw [← hmem.2]; exact h2⟩
        · push Not at hσ
          obtain ⟨σ, hσ1, hσ2⟩ := hσ
          exact Or.inl (hP2 σ hσ1 s hσ2)
      · push Not at hxs
        rw [ite_eq_right (not_le.2 hxs), ite_eq_right]
        · exact hP1 s hs fun σ hσ => hxs.trans (hxσ σ hσ)
        · rintro (h | ⟨h, -⟩)
          · have := hbelowx s hxs.le; linarith
          · have := hcross s
            have h2' := eval_le_env ℓ hm_le s
            nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 hxs)]
    · intro k hk hkτ
      refine ⟨by rw [Array.size_push]; omega, ?_⟩
      rw [Array.toList_push, List.getD_append _ _ _ _ (by simpa using hk)]
  · -- the new line is not steeper: nothing changes
    simp only [ret_pure]
    rw [he] at h2
    rw [hLb, hMb] at h2
    push Not at h2
    have hnone : σo = none := by
      cases σo with
      | none => rfl
      | some σ =>
        have := (hP5 σ rfl e he_mem).1
        linarith
    subst hnone
    -- the last residency's line stays above the new line
    have hτm : (ℓ (i + 1)).eval τ < (ℓ e.2).eval τ := by
      rw [hstart]
      rcases le_or_gt e.1 τ with hle | hlt
      · have hti := hP1 τ hτ0 (fun σ hσ => by simp at hσ)
        rw [hlook, ite_eq_left hle] at hti
        have hmem := (topIndex_mem ℓ i τ).1
        rw [hti] at hmem
        rw [(mem_tops.1 hmem).2]; linarith
      · exact halive e.2 hm_le e.1 hlt.le hm_env
    have hbelow' : ∀ s, (ℓ (i + 1)).eval s < env ℓ i s := by
      intro s
      rcases le_or_gt s τ with hs | hs
      · exact hbelow s hs
      · have := Line.eval_sub_eval (ℓ (i + 1)) (ℓ e.2) τ s
        have h3' := eval_le_env ℓ hm_le s
        nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_pos.2 hs).le]
    refine ⟨⟨hS.head, hS.sorted, fun f hf => ?_, hS.slopes⟩, fun s hs => ?_,
      fun k hk _ => ⟨hk, trivial⟩⟩
    · obtain ⟨hf1, hf2⟩ := hS.on_env f hf
      exact ⟨by omega, by rw [env_succ, max_eq_left (hbelow' f.1).le, hf2]⟩
    · rw [topIndex_succ, ite_eq_right]
      · exact hP1 s hs fun σ hσ => by simp at hσ
      · rintro (h | ⟨h, -⟩)
        · linarith [hbelow' s]
        · linarith [hbelow' s]
termination_by R.size
decreasing_by simp only [Array.size_pop]; omega

/-! ### Correctness -/

-- The birth time `t_i` of the `i`-th entry of an input list, for `1 ≤ i`.
noncomputable def inT (β : List (ℝ × ℝ)) (i : ℕ) : ℝ := (β.getD (i - 1) (0, 0)).1

-- The initial slope `a_i` of the `i`-th entry of an input list, for `1 ≤ i`.
noncomputable def inA (β : List (ℝ × ℝ)) (i : ℕ) : ℝ := (β.getD (i - 1) (0, 0)).2

private theorem IsOrderedInput.mono {n m : ℕ} {t a : ℕ → ℝ} (ht : IsOrderedInput n t a)
    (h : m ≤ n) :
    IsOrderedInput m t a :=
  ⟨fun h1 => ht.1 (by omega), fun i j hi hij hjm => ht.2.1 i j hi hij (by omega),
    fun i hi him => ht.2.2 i hi (by omega)⟩

private theorem array_getD_of_lt {α : Type} {xs : Array α} {i : ℕ} {d : α} (h : i < xs.size) :
    xs.getD i d = xs[i] := by
  simp [h]

private theorem array_toList_getD {α : Type} {xs : Array α} {i : ℕ} {d : α} :
    xs.toList.getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD]

private theorem array_getD_push_lt {α : Type} {xs : Array α} {x : α} {i : ℕ} {d : α}
    (h : i < xs.size) :
    (xs.push x).getD i d = xs.getD i d := by
  simp [Array.getElem?_push, h, Nat.ne_of_lt h]

private theorem array_getD_push_eq {α : Type} {xs : Array α} {x : α} {d : α} :
    (xs.push x).getD xs.size d = x := by
  simp

-- A line on the envelope of `ℓ_0, …, ℓ_i` at a time after `t_{i+1}` is alive at `t_{i+1}`.
private theorem alive_of_on_env {t a : ℕ → ℝ} {n i : ℕ} (ht : IsOrderedInput n t a) (hi : i < n)
    {m : ℕ}
    (hm : m ≤ i) {s : ℝ} (hs : t (i + 1) ≤ s) (he : (line t a m).eval s = env (line t a) i s) :
    env (line t a) i (t (i + 1)) - 1 < (line t a m).eval (t (i + 1)) := by
  have hti := ht.mono hi.le
  by_contra hc
  push Not at hc
  have hq : (line t a m).eval (t (i + 1)) - env (line t a) i (t (i + 1)) + 1 ≤ 0 := by linarith
  have hb := quantity_birth_nonneg (n := i) hti hm
  have ht1 : 0 ≤ t (i + 1) := t_nonneg ht (by omega) (by omega)
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have hb0 : birth t 0 = 0 := by simp [birth]
    rw [hb0] at hb
    rcases ht1.lt_or_eq with hlt | heq
    · have := quantity_nonpos (n := i) 0 hb hlt hs hq
      rw [he] at this; linarith
    · rw [← heq] at hq
      rw [env_eq_of_le hti (k := 0) (Nat.zero_le _) le_rfl fun h => hti.1 h, env_zero] at hq
      norm_num at hq
  · have hbm : birth t m = t m := by simp [birth]; omega
    have hlt : t m < t (i + 1) := ht.2.1 m (i + 1) hpos (by omega) (by omega)
    rw [hbm] at hb
    have := quantity_nonpos (n := i) m hb hlt hs hq
    rw [he] at this; linarith

-- The invariant of the main loop after the births `1, …, i` of `β`.
private structure LoopInv (β : List (ℝ × ℝ)) (i : ℕ) (HL : Array HalfLine) (R : Array (ℝ × ℕ))
    (j : ℕ) : Prop where
  hl_size : HL.size = i + 1
  hl_line : ∀ m ≤ i, (HL.getD m default).toLine = line (inT β) (inA β) m
  shape : Shape (line (inT β) (inA β)) i R.toList
  lookup : ∀ s, 0 ≤ s → topIndex (line (inT β) (inA β)) i s = residencyAt R.toList s
  ptr_lt : j < R.size
  ptr_le : (R.toList.getD j (0, 0)).1 ≤ birth (inT β) i

private theorem loopInv_init (β : List (ℝ × ℝ)) : LoopInv β 0 #[default] #[(0, 0)] 0 := by
  refine ⟨rfl, fun m hm => ?_, ⟨rfl, List.pairwise_singleton _ _, fun e he => ?_,
    List.pairwise_singleton _ _⟩, fun s hs => ?_, by simp, by simp [birth]⟩
  · obtain rfl : m = 0 := by omega
    rfl
  · obtain rfl : e = (0, 0) := by simpa using he
    exact ⟨le_rfl, (env_zero _ _).symm⟩
  · have := topIndex_le (line (inT β) (inA β)) 0 s
    rw [show topIndex (line (inT β) (inA β)) 0 s = 0 by omega]
    simp [residencyAt]

private theorem loopInv_step (β : List (ℝ × ℝ)) (ht : IsOrderedInput β.length (inT β) (inA β))
    {i : ℕ}
    (hi : i < β.length) {HL : Array HalfLine} {R : Array (ℝ × ℕ)} {j : ℕ}
    (hI : LoopInv β i HL R j) :
    LoopInv β (i + 1)
      (HL.push (newHalfLine HL R (forwardSearch R (inT β (i + 1)) j).ret (inT β (i + 1))
        (inA β (i + 1))))
      (backwardSearch
        (HL.push (newHalfLine HL R (forwardSearch R (inT β (i + 1)) j).ret (inT β (i + 1))
          (inA β (i + 1))))
        (newHalfLine HL R (forwardSearch R (inT β (i + 1)) j).ret (inT β (i + 1)) (inA β (i + 1)))
        HL.size R).ret
      (forwardSearch R (inT β (i + 1)) j).ret := by
  set t := inT β
  set a := inA β
  set ℓ := line t a
  set τ := t (i + 1)
  have hτ0 : 0 ≤ τ := t_nonneg ht (by omega) (by omega)
  -- the forward search
  have hjτ : (R[j]'hI.ptr_lt).1 ≤ τ := by
    have h := hI.ptr_le
    rw [array_toList_getD, array_getD_of_lt hI.ptr_lt] at h
    refine h.trans ?_
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp only [birth, ite_true]; exact hτ0
    · have hb : birth t i = t i := by simp [birth]; omega
      rw [hb]
      exact (ht.2.1 i (i + 1) hpos (by omega) (by omega)).le
  obtain ⟨hj'lt, hj'le, hj'next⟩ := forwardSearch_correct R τ j hI.ptr_lt hjτ
  set j' := (forwardSearch R τ j).ret
  -- the parent is the top line at `τ` with the largest slope
  have hsorted := hI.shape.sorted
  have hp : residencyAt R.toList τ = R[j'].2 :=
    residencyAt_eq_of_index hsorted (by simpa using hj'lt) (by simpa using hj'le)
      (fun h => by simpa using hj'next (by simpa using h))
  have hpar : (R.getD j' (0, 0)).2 = topIndex ℓ i τ := by
    rw [array_getD_of_lt hj'lt, ← hp, hI.lookup τ hτ0]
  set p := (R.getD j' (0, 0)).2
  have hpi : p ≤ i := hpar ▸ topIndex_le ℓ i τ
  have hP := hI.hl_line p hpi
  have hpmem := topIndex_mem ℓ i τ
  rw [← hpar] at hpmem
  -- the new half-line is `ℓ_{i+1}`
  have hM : (newHalfLine HL R j' τ (a (i + 1))).toLine = ℓ (i + 1) := by
    have hPl : (HL.getD p default).toLine = ℓ p := hP
    have hev : (ℓ p).eval τ = env ℓ i τ := (mem_tops.1 hpmem.1).2
    have hb : (ℓ p).b = envSlope ℓ i τ := hpmem.2
    have e1 : (HL.getD p default).y + (HL.getD p default).slope * (τ - (HL.getD p default).start) =
        (ℓ p).eval τ := by rw [← hPl]; rfl
    have e2 : (HL.getD p default).slope = (ℓ p).b := by rw [← hPl]; rfl
    rw [show ℓ (i + 1) = line t a (i + 1) from rfl, line_succ]
    change (⟨τ, (HL.getD p default).y +
        (HL.getD p default).slope * (τ - (HL.getD p default).start) - 1,
      (HL.getD p default).slope + a (i + 1)⟩ : Line) =
        ⟨τ, env (line t a) i τ - 1, envSlope (line t a) i τ + a (i + 1)⟩
    rw [e1, e2, hev, hb]
  -- the half-lines after the push
  have hHL' : ∀ m ≤ i, ((HL.push (newHalfLine HL R j' τ (a (i + 1)))).getD m default).toLine =
      ℓ m := fun m hm => by
    rw [array_getD_push_lt (by rw [hI.hl_size]; omega)]; exact hI.hl_line m hm
  have hsize : HL.size = i + 1 := hI.hl_size
  have hback := backwardSearch_correct ℓ i (HL.push (newHalfLine HL R j' τ (a (i + 1))))
    (newHalfLine HL R j' τ (a (i + 1))) hHL' hM hτ0
    (fun s hs => eval_succ_lt_env (ht.2.2 (i + 1) (by omega) (by omega)) hs)
    (eval_succ_start (t := t) (a := a) i)
    (fun m hm s hs he => alive_of_on_env ht hi hm hs he)
    R none hI.shape (fun s hs _ => hI.lookup s hs) (fun σ hσ => by simp at hσ)
    (fun σ hσ => by simp at hσ)
  rw [hsize]
  obtain ⟨hS', hL', hptr⟩ := hback
  have hj'getD : (R.toList.getD j' (0, 0)).1 ≤ τ := by
    rw [array_toList_getD, array_getD_of_lt hj'lt]; exact hj'le
  obtain ⟨hlt', heq'⟩ := hptr j' hj'lt hj'getD
  refine ⟨by rw [Array.size_push, hsize], fun m hm => ?_, hS', hL', hlt', ?_⟩
  · rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · exact hHL' m (by omega)
    · rw [← hsize, array_getD_push_eq, hsize]; exact hM
  · rw [heq']
    have hb : birth t (i + 1) = τ := by simp [birth]; rfl
    rw [hb]
    exact hj'getD

private theorem residencyLoop_inv (β : List (ℝ × ℝ))
    (ht : IsOrderedInput β.length (inT β) (inA β)) :
    ∀ (k i : ℕ) (HL : Array HalfLine) (R : Array (ℝ × ℕ)) (j : ℕ), i + k = β.length →
      LoopInv β i HL R j →
        ∃ j'', LoopInv β β.length (residencyLoop HL R j (β.drop i)).ret.2
          (residencyLoop HL R j (β.drop i)).ret.1 j''
  | 0, i, HL, R, j, hk, hI => by
    have : i = β.length := by omega
    subst this
    rw [List.drop_length]
    exact ⟨j, by simpa [residencyLoop] using hI⟩
  | k + 1, i, HL, R, j, hk, hI => by
    have hi : i < β.length := by omega
    rw [List.drop_eq_getElem_cons hi]
    have hx : β[i] = (inT β (i + 1), inA β (i + 1)) := by
      simp only [inT, inA, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]
    rw [hx]
    simp only [residencyLoop, ret_bind]
    exact residencyLoop_inv β ht k (i + 1) _ _ _ (by omega) (loopInv_step β ht hi hI)

private theorem birth_nonneg {n : ℕ} {t a : ℕ → ℝ} (ht : IsOrderedInput n t a) {j : ℕ}
    (hj : j ≤ n) :
    0 ≤ birth t j := by
  unfold birth
  split_ifs with h
  · exact le_rfl
  · exact t_nonneg ht (by omega) hj

/-- **The residency computation for interacting trajectories is correct.** For an ordered input list
$\beta$ of size $n$: for every $s \ge 0$, the lookup at $s$ of the residency array is the resident
type $\varrho(s)$; and for every $m \le n$, the line of the half-line with index $m$ of the
half-line array is the continued line $\ell_m$.

The source states this for non-degenerate ordered inputs; here every ordered input is covered
(derived here).

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, proof of Theorem 3.3 and Algorithm 1; numbering of
arXiv:2502.11561v4 (the version read). -/
theorem residencies_correct (β : List (ℝ × ℝ)) (ht : IsOrderedInput β.length (inT β) (inA β)) :
    (∀ s, 0 ≤ s → residencyAt (residencies β).ret.1.toList s =
      residentType β.length (inT β) (inA β) s) ∧
    ∀ m ≤ β.length, ((residencies β).ret.2.getD m default).toLine = line (inT β) (inA β) m := by
  obtain ⟨j'', hI⟩ := residencyLoop_inv β ht β.length 0 _ _ 0 (by omega) (loopInv_init β)
  simp only [List.drop_zero] at hI
  refine ⟨fun s hs => ?_, hI.hl_line⟩
  rw [residencies, ← hI.lookup s hs]
  rcases hs.lt_or_eq with hpos | rfl
  · exact (residentType_eq_topIndex ht hpos).symm
  · rw [residentType, ite_eq_left le_rfl]
    have hm := (topIndex_mem (line (inT β) (inA β)) β.length 0).1
    rcases birth_le_of_mem_tops ht hm with hb | h0
    · exact absurd hb (not_lt.2 (birth_nonneg ht (topIndex_le _ _ _)))
    · exact h0

/-! ### The output-size lower bound -/

private theorem foldl_mem (L : List (ℝ × ℕ)) (s : ℝ) (d : ℕ) :
    L.foldl (fun d e => if e.1 ≤ s then e.2 else d) d = d ∨
      L.foldl (fun d e => if e.1 ≤ s then e.2 else d) d ∈ L.map Prod.snd := by
  induction L generalizing d with
  | nil => exact Or.inl rfl
  | cons e L ih =>
    simp only [List.foldl_cons, List.map_cons, List.mem_cons]
    rcases ih (if e.1 ≤ s then e.2 else d) with h | h
    · rw [h]
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

private theorem residencyAt_mem (L : List (ℝ × ℕ)) (s : ℝ) :
    residencyAt L s = 0 ∨ residencyAt L s ∈ L.map Prod.snd :=
  foldl_mem L s 0

-- **Output-size lower bound.** For every `n ≥ 1`, the input `t_k = 1 - 1/k + (k - 1)/n²`, `a_k = k`
-- is ordered and nondegenerate, and every residency list whose lookup is the resident type `ϱ(s)`
-- at all times `s ≥ 0` has at least `n` entries.
private theorem residency_length_ge (n : ℕ) (L : List (ℝ × ℕ))
    (hL : ∀ s, 0 ≤ s → residencyAt L s = residentType n (exampleT n) exampleA s) :
    n ≤ L.length := by
  have hsub : Finset.Icc 1 n ⊆ (L.map Prod.snd).toFinset := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
    have h := hL (exampleSwitch n k) (exampleSwitch_pos hk1).le
    rw [residentType_switch hk1 hkn] at h
    rcases residencyAt_mem L (exampleSwitch n k) with h0 | hmem
    · omega
    · rw [h] at hmem; exact List.mem_toFinset.2 hmem
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact this.trans ((List.toFinset_card_le _).trans (by simp))

/-- **Computing the resident type of interacting trajectories at declared cost at most $3 n + 2$.**
The following hold:

* on every list of $n$ births, the residency computation has declared cost at most $3 n + 2$ under
  its cost model (one unit per birth, per forward move and per removed residency);
* on every ordered list of births, the lookup of its residency array at every $s \ge 0$ is the
  resident type $\varrho(s)$;
* for every $n \ge 1$, some ordered non-degenerate input of size $n$ has the property that every
  residency list whose lookup at every $s \ge 0$ is $\varrho(s)$ has at least $n$ entries.

The last clause is an output-size lower bound. The cost model is chosen here; the bound $3 n + 2$,
and the correctness on every ordered input, not only on non-degenerate ones, are derived here.

Source's version: Theorem 3.3 states that the algorithmic complexity of finding
$t \mapsto \varrho(t)$, $t \ge 0$, for any finite, nondegenerate, ordered input of size $n$ is
$\Theta(n)$. Its proof gives Algorithm 1, of runtime $O(n)$, and derives the lower bound from the
size of the output, $\Omega(n)$ in the worst case.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Theorem 3.3 and its proof (Section 4.2, Algorithm 1); numbering
of arXiv:2502.11561v4 (the version read). -/
theorem residentType_linear_time :
    (∀ β : List (ℝ × ℝ), (residencies β).time ≤ 3 * β.length + 2) ∧
    (∀ β : List (ℝ × ℝ), IsOrderedInput β.length (inT β) (inA β) → ∀ s, 0 ≤ s →
      residencyAt (residencies β).ret.1.toList s = residentType β.length (inT β) (inA β) s) ∧
    ∀ n, 1 ≤ n → ∃ t a : ℕ → ℝ, IsOrderedInput n t a ∧ ¬IsDegenerate n t a ∧
      ∀ L : List (ℝ × ℕ), (∀ s, 0 ≤ s → residencyAt L s = residentType n t a s) → n ≤ L.length :=
  ⟨residencies_time_le, fun β ht => (residencies_correct β ht).1, fun n hn =>
    ⟨exampleT n, exampleA, isOrderedInput_example, not_isDegenerate_example hn,
      residency_length_ge n⟩⟩

end Domains.Biology.PopulationGenetics.InteractingTrajectories
