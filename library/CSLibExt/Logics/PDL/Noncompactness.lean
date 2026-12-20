/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Noncompactness of propositional dynamic logic

On the path counting down to zero, each formula of the counterexample holds at every
sufficiently large starting point. Finiteness gives a common starting point.
-/

public section

namespace Cslib.PDL

open Filter

universe u

/-- **Noncompactness of propositional dynamic logic.** For any atomic program $a$ and atom $p$,
let $\delta_0 = p$ and $\delta_{n+1} = \langle a\rangle\delta_n$. Every finite subset of
$\{\langle a^*\rangle p\} \cup \{\neg\delta_n : n \in \mathbb{N}\}$ holds at a common world
of some standard PDL model, but the entire set holds at no world of any such model.
The universe of worlds is arbitrary.

Source: [D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*
(§5.6, equation (5.6.1), p. 181)][harel2000dynamic] (not read; unverified). -/
theorem noncompactness {Atom Label : Type*} (a : Label) (p : Atom) :
    let δ : ℕ → Formula Atom Label := fun n => (Formula.dia (.atomic a))^[n] (.atom p)
    let Γ := insert (Formula.dia (.star (.atomic a)) (.atom p))
      (Set.range fun n => Formula.imp (δ n) .bot)
    let satisfiable := fun S : Set (Formula Atom Label) =>
      ∃ (W : Type u) (M : Model W Atom Label) (w : W), ∀ φ ∈ S, Sat M φ w
    (∀ Δ ⊆ Γ, Δ.Finite → satisfiable Δ) ∧ ¬ satisfiable Γ := by
  intro δ Γ satisfiable
  have δ_succ (n : ℕ) : δ (n + 1) = .dia (.atomic a) (δ n) :=
    Function.iterate_succ_apply' ..
  constructor
  · intro Δ hsub hfin
    let M : Model (ULift.{u} ℕ) Atom Label :=
      { rel := fun _ w v => w.down = v.down + 1
        valuation := fun w _ => w.down = 0 }
    have reach (n : ℕ) : ProgRel M (.star (.atomic a)) (.up n) (.up 0) := by
      induction n with
      | zero => exact Relation.ReflTransGen.refl
      | succ n ih => exact Relation.ReflTransGen.head rfl ih
    have far (k : ℕ) : ∀ w, k < w.down → ¬ Sat M (δ k) w := by
      induction k with
      | zero => exact fun _ h hp => h.ne' hp
      | succ k ih =>
        intro w h hd
        rw [δ_succ] at hd
        apply hd
        intro v hv
        rw [show w.down = v.down + 1 from hv] at h
        exact ih v (Nat.lt_of_succ_lt_succ h)
    have h : ∀ᶠ n : ℕ in atTop, ∀ φ ∈ Δ, Sat M φ (.up n) := by
      rw [hfin.eventually_all]
      intro φ hφ
      rcases hsub hφ with rfl | ⟨k, rfl⟩
      · exact Eventually.of_forall fun n hbox => hbox (.up 0) (reach n) rfl
      · exact (eventually_gt_atTop k).mono fun _ hk => far k _ hk
    obtain ⟨n, hn⟩ := h.exists
    exact ⟨_, M, .up n, hn⟩
  · rintro ⟨W, M, w, hw⟩
    -- Each step preserves the exclusion of all finite lengths, by shifting the index.
    have avoid (v : W) (h : ProgRel M (.star (.atomic a)) w v) : ∀ n, ¬ Sat M (δ n) v := by
      change Relation.ReflTransGen (ProgRel M (.atomic a)) w v at h
      induction h with
      | refl => exact fun n => hw _ (Set.mem_insert_of_mem _ (Set.mem_range_self n))
      | @tail _ y _ step ih =>
        intro n hn
        apply ih (n + 1)
        rw [δ_succ]
        exact fun hbox => hbox y step hn
    exact hw _ (Set.mem_insert _ _) fun v hv => avoid v hv 0

end Cslib.PDL
