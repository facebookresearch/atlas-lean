/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver

/-!
# Sequential composition of Busy Beaver machines
-/

@[expose] public section

namespace Cslib.BusyBeaverWanted

open Cslib.BusyBeaver

private def handover {a : ℕ} (b : ℕ) : Option (Fin a) → Option (Fin (a + b))
  | none => (initialState b).map (Fin.natAdd a)
  | some q => some (Fin.castAdd b q)

private def compose {a b : ℕ} (M : Machine a) (M' : Machine b) : Machine (a + b) :=
  Fin.addCases (fun q s => ((M q s).1, (M q s).2.1, handover b (M q s).2.2))
    (fun q s => ((M' q s).1, (M' q s).2.1, (M' q s).2.2.map (Fin.natAdd a)))

private def first {a : ℕ} (b : ℕ) (c : Config a) : Config (a + b) :=
  ⟨handover b c.state, c.head, c.tape⟩

private def second (a : ℕ) {b : ℕ} (c : Config b) : Config (a + b) :=
  ⟨c.state.map (Fin.natAdd a), c.head, c.tape⟩

private theorem first_initial (a b : ℕ) : first b (initial a) = initial (a + b) := by
  cases a with
  | zero => cases b <;> simp [first, handover, initial, initialState]
  | succ a => simp [first, handover, initial, initialState, Fin.castAdd]; rfl

private theorem step_first {a b : ℕ} (M : Machine a) (M' : Machine b)
    (c : Config a) (h : c.state ≠ none) :
    step (compose M M') (first b c) = first b (step M c) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  simp [step, first, hq, handover, compose]

private theorem step_second {a b : ℕ} (M : Machine a) (M' : Machine b) (c : Config b) :
    step (compose M M') (second a c) = second a (step M' c) := by
  cases hs : c.state <;> simp [step, second, hs, compose]

/-- **Running one Busy Beaver machine after another.** Given machines $M$ and $M'$ with
$a$ and $b$ working states, there is a machine with $a+b$ working states. Its first $a$ states
use the transitions of $M$, except that a halt transfers control to the initial state of $M'$;
its remaining states use the transitions of $M'$ with state numbers shifted by $a$.

If $M$ halts on the blank tape at time $T$, the composite agrees with its run before $T$.
From $T$ onward it agrees, up to renumbering, with the run of $M'$ from the head and tape
left by $M$. It halts exactly when this second run does, with the same final head and tape.
A phase with no working states starts halted and takes no steps.

Source: T. Radó, "On non-computable functions", Bell System Technical Journal
41(3):877–884 (1962), Section V, p. 881, the symbolic diagram in the proof of the
Theorem, whose cards are written out with consecutive indices.
Pascal Michel, *The Busy Beaver Competition: a historical survey*, v7 (30 November 2022),
§2, p. 4, <https://arxiv.org/pdf/0906.3749v7>. Michel counts only working states and requires a
halting instruction to write one and move right. Here a halt may write either bit and move either
way. Sequential composition with $a+b$ working states, preserving the head and tape at handover
and allowing a phase with no working states, is proved here. -/
theorem sequentialComposition_wanted (a b : ℕ) (M : Machine a) (M' : Machine b) :
    ∃ N : Machine (a + b),
      (∀ (q : Fin a) (s : Fin 2),
        let transition := M q s
        N (Fin.castAdd b q) s =
          (transition.1, transition.2.1,
            match transition.2.2 with
            | none => (initialState b).map (Fin.natAdd a)
            | some r => some (Fin.castAdd b r))) ∧
      (∀ (q : Fin b) (s : Fin 2),
        let transition := M' q s
        N (Fin.natAdd a q) s =
          (transition.1, transition.2.1, transition.2.2.map (Fin.natAdd a))) ∧
      (∀ hM : Halts M,
        let T := haltTime M hM
        let c : Config b := ⟨initialState b, (run M T).head, (run M T).tape⟩
        (∀ t : ℕ, t < T →
          run N t =
            ⟨(run M t).state.map (Fin.castAdd b), (run M t).head, (run M t).tape⟩) ∧
        (∀ t : ℕ,
          let c' := (step M')^[t] c
          run N (T + t) = ⟨c'.state.map (Fin.natAdd a), c'.head, c'.tape⟩) ∧
        (Halts N ↔ ∃ t : ℕ, ((step M')^[t] c).state = none) ∧
        (∀ (hN : Halts N) (t : ℕ), ((step M')^[t] c).state = none →
          (run N (haltTime N hN)).head = ((step M')^[t] c).head ∧
          (run N (haltTime N hN)).tape = ((step M')^[t] c).tape)) := by
  let N := compose M M'
  refine ⟨N, ?_, ?_, ?_⟩
  · intro q s
    cases h : (M q s).2.2 <;> simp [N, compose, handover, h]
  · intro q s
    simp [N, compose]
  intro hM
  let T := haltTime M hM
  let c : Config b := ⟨initialState b, (run M T).head, (run M T).tape⟩
  have live (t : ℕ) (ht : t < T) : (run M t).state ≠ none :=
    fun h => ht.not_ge (haltTime_le M hM h)
  have hfirst (t : ℕ) (ht : t ≤ T) : run N t = first b (run M t) := by
    induction t with
    | zero => exact (first_initial a b).symm
    | succ t ih =>
      rw [run_succ, run_succ, ih (by omega)]
      exact step_first M M' _ (live t (by omega))
  have suffix (t : ℕ) : run N (T + t) = second a ((step M')^[t] c) := by
    induction t with
    | zero =>
      have hT : (run M T).state = none := haltsWithin_haltTime M hM
      simp [hfirst T le_rfl, first, second, handover, hT, c]
    | succ t ih =>
      rw [← Nat.add_assoc, run_succ, ih, Function.iterate_succ_apply']
      exact step_second M M' _
  have halted (t : ℕ) : HaltsWithin N (T + t) ↔ ((step M')^[t] c).state = none := by
    simp [HaltsWithin, suffix, second]
  refine ⟨?_, suffix, ?_, ?_⟩
  · intro t ht
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (live t ht)
    simp [hfirst t ht.le, first, handover, hq]
  · constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, (halted t).mp (haltsWithin_mono ht (by omega))⟩
    · rintro ⟨t, ht⟩
      exact ⟨T + t, (halted t).mpr ht⟩
  · intro hN t ht
    have hle := haltTime_le N hN ((halted t).mpr ht)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have fixed (j : ℕ) : run N (haltTime N hN + j) = run N (haltTime N hN) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← Nat.add_assoc, run_succ, ih, step_of_state_none N (haltsWithin_haltTime N hN)]
    have eq := (fixed k).symm
    rw [← hk, suffix] at eq
    exact ⟨congrArg Config.head eq, congrArg Config.tape eq⟩

end Cslib.BusyBeaverWanted
