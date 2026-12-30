/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# First failure over finitely many adaptive rounds

Uniform bounds on the mass of the first failure within each history fibre can be added over
rounds. The histories and failures of different rounds need not be independent.
-/

@[expose] public section

namespace FourFiveColouring

namespace HistoryUnion

open Finset

/-- **Mass of an event in a finite table.** For a finite sample space with weights $w$, the mass
of a predicate $P$ is $\sum_{x:P(x)}w(x)$. Normalization and nonnegativity are not required for
this definition.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def mass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (q : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if q ω then w ω else 0

/- Round `t` fails and all earlier rounds pass. -/
private def FirstBad {Ω : Type*} {T : ℕ} (bad : Fin T → Ω → Prop) (t : Fin T) (ω : Ω) : Prop :=
  bad t ω ∧ ∀ u < t, ¬ bad u ω

private theorem first_bad_exists {Ω : Type*} {T : ℕ} (bad : Fin T → Ω → Prop) {ω : Ω}
    (h : ∃ t, bad t ω) : ∃ t, FirstBad bad t ω := by
  classical
  let S := univ.filter fun t => bad t ω
  obtain ⟨s,hs⟩ := h
  have hS : S.Nonempty := ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  refine ⟨S.min' hS, (mem_filter.mp (S.min'_mem hS)).2, ?_⟩
  intro u hu hfail
  exact (not_lt_of_ge (S.min'_le u (mem_filter.mpr ⟨mem_univ _,hfail⟩))) hu

/- Over `T` rounds with finite histories, if the first-failure mass in each fibre is at most
`δ` times that fibre's mass, then the probability of ever failing is at most `T * δ`.
The weights must be nonnegative and sum to one. -/
private theorem failure_le {Ω H : Type*} [Fintype Ω] [Finite H] {T : ℕ}
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hnorm : ∑ ω, w ω = 1) (history : Fin T → Ω → H)
    (bad : Fin T → Ω → Prop) (δ : ℝ) (hstep : ∀ t h,
      mass w (fun ω => history t ω = h ∧ FirstBad bad t ω) ≤
        δ * mass w (fun ω => history t ω = h)) :
    mass w (fun ω => ∃ t, bad t ω) ≤ T * δ := by
  classical
  let instHistories := Fintype.ofFinite H
  have split (g : Ω → H) (q : Ω → Prop) :
      (∑ h, mass w (fun ω => g ω = h ∧ q ω)) = mass w q := by
    unfold mass
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : q ω <;> simp [h]
  have ht (t : Fin T) : mass w (FirstBad bad t) ≤ δ := by
    rw [← split (history t)]
    refine (sum_le_sum (fun h _ => hstep t h)).trans_eq ?_
    rw [← mul_sum]
    suffices hh : (∑ h, mass w (fun ω => history t ω = h)) = 1 by rw [hh, mul_one]
    have he (h : H) : (fun ω => history t ω = h ∧ True) = (fun ω => history t ω = h) := by
      funext ω; simp
    have hr := split (history t) (fun _ => True)
    simp_rw [he] at hr
    exact hr.trans (by simp only [mass, ite_true]; exact hnorm)
  calc
    _ ≤ ∑ ω, ∑ t : Fin T, if FirstBad bad t ω then w ω else 0 := by
      unfold mass
      refine sum_le_sum fun ω _ => ?_
      by_cases hh : ∃ t, bad t ω
      · obtain ⟨t,ht'⟩ := first_bad_exists bad hh
        rw [ite_eq_left hh]
        exact (ite_eq_left (t := w ω) (e := 0) ht').symm.le.trans
          (single_le_sum (f := fun t => if FirstBad bad t ω then w ω else 0)
            (fun j _ => by split <;> first | exact hw ω | rfl) (mem_univ t))
      · rw [ite_eq_right hh]
        exact sum_nonneg (fun j _ => by split <;> first | exact hw ω | rfl)
    _ = ∑ t, mass w (FirstBad bad t) := sum_comm
    _ ≤ ∑ _t : Fin T, δ := sum_le_sum (fun t _ => ht t)
    _ = _ := by simp

/- A deterministic recurrence with one-step multiplicative factor `ρ ≥ 1` and additive budget
`c ≥ 0` has total error at most `ρ^T * (e 0 + T*c)` after `T` rounds. -/
private theorem propagate (e : ℕ → ℝ) {ρ c : ℝ} (hρ : 1 ≤ ρ) (hc : 0 ≤ c) (T : ℕ)
    (hstep : ∀ t < T, e (t + 1) ≤ ρ * e t + c) : e T ≤ ρ ^ T * (e 0 + T * c) := by
  induction T with
  | zero => simp
  | succ t ih =>
    have h := ih (fun s hs => hstep s (Nat.lt_succ_of_lt hs))
    have hm := mul_le_mul_of_nonneg_left h (zero_le_one.trans hρ)
    have hp := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := t + 1) hρ) hc
    have hs := hstep t (Nat.lt_succ_self t)
    rw [pow_succ] at hp ⊢
    push_cast
    nlinarith only [hm,hp,hs]

end HistoryUnion

attribute [inherit_doc HistoryUnion.mass] HistoryUnion.mass.eq_1

end FourFiveColouring
