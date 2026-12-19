/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.HalfOpenExecution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Order.DenselyOrdered

/-!
# With closed domains, an execution stays in its domain at each switching time

An execution of a hybrid automaton (`ControlTheory.Hybrid.Automaton.IsExecution`) asks for the
domain condition only on the half-open part `[τ_i, τ'_i)` of each segment. On a segment of
positive length whose interval is closed and whose domain is closed, the condition then also holds
at the switching time `τ'_i`, by continuity. On a segment of length zero the half-open condition is
vacuous, and a reset may land outside a closed domain when another jump follows at once; with an
open domain the switching state can leave the domain.

## Main results

* `ControlTheory.Hybrid.execution_domain_at_switching_times`: the three statements, and the
  agreement of the half-open and the closed domain conditions for closed domains and segments of
  positive length.

## Implementation notes

The one-dimensional examples live in `EuclideanSpace ℝ (Fin 1)`, where the real number `a` is the
point `EuclideanSpace.single 0 a`. The example with a zero-length segment has one mode, the zero
vector field, the closed domain `{0}`, every jump allowed and every reset value allowed: from `0`
on `[0, 1]` it jumps to the point `1` for the instant `t = 1` and back to `0` on `[1, 2)`. The
example with an open domain is the one of the statement, continued by `x(t) = t - 1` on `[1, 2)`.
-/

public section

universe u

namespace ControlTheory.Hybrid

open Set

variable {Q : Type*} {n : ℕ} {N : WithTop ℕ}

/- On a closed segment of positive length with a closed domain, an execution satisfies the domain
condition on the whole closed interval, by continuity at the right endpoint. -/
private theorem domain_mem_Icc_of_isClosed {H : Automaton Q n} {tr : Trajectory Q n N}
    (hex : H.IsExecution tr) (i : {i : ℕ // (i : WithTop ℕ) ≤ N}) {b : ℝ}
    (hclosed : IsClosed (H.domain (tr.mode i (tr.time.interval i).start)))
    (hc : (tr.time.interval i).rightClosed) (hb : (tr.time.interval i).stop = b)
    (hlt : (tr.time.interval i).start < b) :
    ∀ t ∈ Icc (tr.time.interval i).start b, tr.state i t ∈ H.domain (tr.mode i t) := by
  have htimes := (tr.time.interval i).times_eq_Icc hc hb
  have hmode : ∀ t ∈ Icc (tr.time.interval i).start b,
      tr.mode i t = tr.mode i (tr.time.interval i).start := fun t ht =>
    hex.mode_eq i t (htimes ▸ ht)
  have hsub : tr.state i '' Ico (tr.time.interval i).start b ⊆
      H.domain (tr.mode i (tr.time.interval i).start) := by
    rintro _ ⟨t, ht, rfl⟩
    have h := hex.domain_mem i t ht.1 (by rw [hb]; exact_mod_cast ht.2)
    rwa [hmode t (Ico_subset_Icc_self ht)] at h
  have hbIcc : b ∈ Icc (tr.time.interval i).start b := right_mem_Icc.2 hlt.le
  have hbmem : tr.state i b ∈ H.domain (tr.mode i (tr.time.interval i).start) := by
    have hcont : ContinuousWithinAt (tr.state i) (Icc (tr.time.interval i).start b) b := by
      have := (hex.flow i b (htimes ▸ hbIcc)).continuousWithinAt
      rwa [htimes] at this
    have hcl : b ∈ closure (Ico (tr.time.interval i).start b) := by
      rw [closure_Ico hlt.ne]
      exact hbIcc
    exact hclosed.closure_subset_iff.2 hsub
      ((hcont.mono Ico_subset_Icc_self).mem_closure_image hcl)
  intro t ht
  rw [hmode t ht]
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]
    exact hbmem
  · exact hsub ⟨t, ⟨ht.1, h⟩, rfl⟩

/- The point `a` of the real line as a point of `EuclideanSpace ℝ (Fin 1)` moves with unit speed. -/
private theorem hasDerivWithinAt_single_sub (c : ℝ) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) (t - c))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) s t := by
  have h : (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) (t - c)) =
      fun t => (t - c) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext t
    ext j
    fin_cases j
    simp
  rw [h]
  simpa using (HasDerivAt.smul_const (HasDerivAt.sub_const c (hasDerivAt_id t))
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasDerivWithinAt

/-- **With closed domains, an execution stays in its domain at each switching time.** Let
$(\tau, q, x)$ be an execution of a hybrid automaton $H$, so that each continuous segment satisfies
$x_i(t) \in \mathrm{Dom}(q_i)$ for $t \in [\tau_i, \tau'_i)$.

If $\mathrm{Dom}(q_i)$ is closed, $\tau_i < \tau'_i$ and the interval $I_i = [\tau_i, \tau'_i]$ is
closed, that is, $I_i$ is not a half-open final interval $[\tau_N, \tau'_N)$, then
$x_i(\tau'_i) \in \mathrm{Dom}(q_i)$: the segment satisfies the domain condition on the whole
closed interval $[\tau_i, \tau'_i]$.

If $\tau_i = \tau'_i$, the half-open condition is vacuous, and the closed condition
$x_i(\tau_i) \in \mathrm{Dom}(q_i)$ can fail even for a closed domain: a reset may land outside
$\mathrm{Dom}(q_{i+1})$ provided another discrete transition follows at the same instant.

Without closedness, the first statement fails: for one mode with $f = 1$,
$\mathrm{Dom} = \{x < 1\}$, a self-loop with guard $\{1\}$ and reset $\{0\}$, and
$\mathrm{Init} = \{(q, 0)\}$, the segment $x_0(t) = t$ on $[0, 1]$ is part of an execution, and
$x_0(1) = 1 \notin \mathrm{Dom}$.

So the half-open and the closed formulations of the domain condition give the same executions
without zero-length segments whenever every domain is closed, and they differ in general: in the
first case the state lies in the domain at every time of every segment.

Source: [J. Lygeros, *Lecture Notes on Hybrid Systems* (Definition 3.4, p. 25;
pp. 42–43) (not read; unverified)][lygeros2004hybrid]. The source uses the half-open condition
for executions and the closed condition for the continuous transitions of its transition system;
the comparison of the two is derived here. -/
theorem execution_domain_at_switching_times :
    (∀ {Q : Type u} {n : ℕ} {N : WithTop ℕ} (H : Automaton Q n) (tr : Trajectory Q n N),
      H.IsExecution tr → ∀ (i : {i : ℕ // (i : WithTop ℕ) ≤ N}) (b : ℝ),
        IsClosed (H.domain (tr.mode i (tr.time.interval i).start)) →
        (tr.time.interval i).rightClosed → (tr.time.interval i).stop = b →
        (tr.time.interval i).start < b →
        tr.state i b ∈ H.domain (tr.mode i b) ∧
          ∀ t ∈ Icc (tr.time.interval i).start b, tr.state i t ∈ H.domain (tr.mode i t)) ∧
    (∀ {Q : Type u} {n : ℕ} {N : WithTop ℕ} (tr : Trajectory Q n N)
      (i : {i : ℕ // (i : WithTop ℕ) ≤ N}) (t : ℝ),
      ((tr.time.interval i).start : WithTop ℝ) = (tr.time.interval i).stop →
      ¬ ((tr.time.interval i).start ≤ t ∧ (t : WithTop ℝ) < (tr.time.interval i).stop)) ∧
    (∃ (H' : Automaton Unit 1) (tr' : Trajectory Unit 1 2), (∀ q, IsClosed (H'.domain q)) ∧
      H'.IsExecution tr' ∧ ∃ (i : {i : ℕ // (i : WithTop ℕ) ≤ (2 : WithTop ℕ)})
        (hi : ((i.val + 1 : ℕ) : WithTop ℕ) ≤ 2), 1 ≤ i.val ∧
        ((tr'.time.interval i).start : WithTop ℝ) = (tr'.time.interval i).stop ∧
        (tr'.time.interval ⟨i.val + 1, hi⟩).start = (tr'.time.interval i).start ∧
        tr'.state i (tr'.time.interval i).start ∉
          H'.domain (tr'.mode i (tr'.time.interval i).start)) ∧
    (∀ H' : Automaton Unit 1,
      (∀ q x, H'.field q x = EuclideanSpace.single 0 1) →
      (∀ q, H'.domain q = {x | x 0 < 1}) → H'.edges = {((), ())} →
      (∀ he, H'.guard he = {EuclideanSpace.single 0 1}) → (∀ he x, H'.reset he x = {0}) →
      H'.init = {((), 0)} →
      ¬ IsClosed (H'.domain ()) ∧ ∃ tr' : Trajectory Unit 1 1, H'.IsExecution tr' ∧
        (tr'.time.interval ⟨0, zero_le⟩).start = 0 ∧ (tr'.time.interval ⟨0, zero_le⟩).stop = 1 ∧
        (tr'.time.interval ⟨0, zero_le⟩).rightClosed ∧
        (∀ t ∈ Icc (0 : ℝ) 1, tr'.state ⟨0, zero_le⟩ t = EuclideanSpace.single 0 t) ∧
        tr'.state ⟨0, zero_le⟩ 1 ∉ H'.domain (tr'.mode ⟨0, zero_le⟩ 1)) ∧
    (∀ {Q : Type u} {n : ℕ} {N : WithTop ℕ} (H : Automaton Q n) (tr : Trajectory Q n N),
      H.IsExecution tr → (∀ q, IsClosed (H.domain q)) →
      (∀ i : {i : ℕ // (i : WithTop ℕ) ≤ N},
        ((tr.time.interval i).start : WithTop ℝ) < (tr.time.interval i).stop) →
      ∀ (i : {i : ℕ // (i : WithTop ℕ) ≤ N}), ∀ t ∈ (tr.time.interval i).times,
        tr.state i t ∈ H.domain (tr.mode i t)) := by
  refine ⟨fun H tr hex i b hclosed hc hb hlt => ?_, fun tr i t heq ⟨h1, h2⟩ => ?_, ?_, ?_, ?_⟩
  · -- the closed segment of positive length
    have h := domain_mem_Icc_of_isClosed hex i hclosed hc hb hlt
    exact ⟨h b (right_mem_Icc.2 hlt.le), h⟩
  · -- the half-open condition on a zero-length segment
    rw [← heq] at h2
    exact absurd (WithTop.coe_lt_coe.1 h2) (not_lt.2 h1)
  · -- a closed domain left for an instant
    let I : ℕ → TimeInterval := fun k =>
      if k = 0 then
        ⟨0, (1 : ℝ), True, WithTop.coe_le_coe.2 zero_le_one, fun _ => WithTop.coe_ne_top⟩
      else if k = 1 then ⟨1, (1 : ℝ), True, le_rfl, fun _ => WithTop.coe_ne_top⟩
      else ⟨1, (2 : ℝ), False, WithTop.coe_le_coe.2 one_le_two, fun h => h.elim⟩
    refine ⟨{ field := fun _ _ => 0
              locallyLipschitz := fun _ => (LipschitzWith.const 0).locallyLipschitz
              init := {((), 0)}
              domain := fun _ => {0}
              edges := univ
              guard := fun _ => univ
              reset := fun _ _ => univ },
      { time := { interval := fun i => I i.val
                  joins := ?_ }
        mode := fun _ _ => ()
        state := fun i _ => if i.val = 1 then EuclideanSpace.single 0 1 else 0 },
      fun _ => isClosed_singleton, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨1, by norm_num⟩, by norm_num, ?_⟩
    · rintro ⟨k, hk⟩ hi
      have hk' : k ≤ 1 := by
        have : k + 1 ≤ 2 := by exact_mod_cast hi
        omega
      interval_cases k <;> simp [I]
    · rintro ⟨k, hk⟩
      have hk' : k ≤ 2 := by exact_mod_cast hk
      interval_cases k <;> simp [I, TimeInterval.mem_times_iff]
    · simp
    · intro i hi
      exact ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _⟩
    · intro i t ht
      rfl
    · intro i t ht
      exact hasDerivWithinAt_const _ _ _
    · rintro ⟨k, hk⟩ t h1 h2
      have hk' : k ≤ 2 := by exact_mod_cast hk
      interval_cases k
      · simp
      · have h1' : (1 : ℝ) ≤ t := h1
        have h2' : (t : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ) := h2
        exact absurd (WithTop.coe_lt_coe.1 h2') (not_lt.2 h1')
      · simp
    · simp [I]
  · -- the open-domain example
    intro H' hf hd hed hg hr hinit
    let I : ℕ → TimeInterval := fun k =>
      if k = 0 then
        ⟨0, (1 : ℝ), True, WithTop.coe_le_coe.2 zero_le_one, fun _ => WithTop.coe_ne_top⟩
      else ⟨1, (2 : ℝ), False, WithTop.coe_le_coe.2 one_le_two, fun h => h.elim⟩
    let tr' : Trajectory Unit 1 1 :=
      { time := { interval := fun i => I i.val
                  joins := by
                    rintro ⟨k, hk⟩ hi
                    have hk' : k ≤ 0 := by
                      have : k + 1 ≤ 1 := by exact_mod_cast hi
                      omega
                    interval_cases k
                    simp [I] }
        mode := fun _ _ => ()
        state := fun i t => EuclideanSpace.single 0 (t - (i.val : ℝ)) }
    have hex' : H'.IsExecution tr' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨k, hk⟩
        have hk' : k ≤ 1 := by exact_mod_cast hk
        interval_cases k <;> simp [tr', I, TimeInterval.mem_times_iff]
      · rw [hinit]
        simp [tr', I]
      · rintro ⟨k, hk⟩ hi
        have hk' : k ≤ 0 := by
          have : k + 1 ≤ 1 := by exact_mod_cast hi
          omega
        interval_cases k
        have he : (((), ()) : Unit × Unit) ∈ H'.edges := by
          rw [hed]
          rfl
        refine ⟨he, ?_, ?_⟩
        · rw [hg]
          simp [tr', I]
        · rw [hr]
          simp [tr', I]
      · intro i t ht
        rfl
      · intro i t ht
        rw [hf]
        exact hasDerivWithinAt_single_sub _ _ _
      · rintro ⟨k, hk⟩ t h1 h2
        have hk' : k ≤ 1 := by exact_mod_cast hk
        rw [hd]
        interval_cases k
        · have h2' : (t : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ) := h2
          have h2'' := WithTop.coe_lt_coe.1 h2'
          simpa [tr'] using h2''
        · have h2' : (t : WithTop ℝ) < ((2 : ℝ) : WithTop ℝ) := h2
          have h2'' := WithTop.coe_lt_coe.1 h2'
          simp [tr']
          linarith
    refine ⟨fun hcl => ?_, tr', hex', by simp [tr', I], by simp [tr', I], by simp [tr', I],
      fun t _ => by simp [tr'], ?_⟩
    · have h := domain_mem_Icc_of_isClosed hex' ⟨0, zero_le⟩ (b := 1) hcl (by simp [tr', I])
        (by simp [tr', I]) (by simp [tr', I]) 1 (by simp [tr', I])
      rw [hd] at h
      simp [tr'] at h
    · rw [hd]
      simp [tr']
  · -- closed domains and segments of positive length
    intro Q n N H tr hex hall hpos i t ht
    rw [TimeInterval.mem_times_iff] at ht
    rcases ht with ⟨h1, h2 | ⟨hc, h2⟩⟩
    · exact hex.domain_mem i t h1 h2
    · have hlt : (tr.time.interval i).start < t := by
        have := hpos i
        rw [← h2] at this
        exact_mod_cast this
      exact domain_mem_Icc_of_isClosed hex i (hall _) hc h2.symm hlt t (right_mem_Icc.2 hlt.le)

end ControlTheory.Hybrid
