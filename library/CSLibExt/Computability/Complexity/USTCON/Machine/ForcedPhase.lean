/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.CoreClock
public import CSLibExt.Computability.Complexity.USTCON.Machine.Segments
import Mathlib.Tactic

/-! # Timing forced segments of the register table

Before its first arrival a deterministic segment cannot revisit a configuration. Its
nonterminal outputs are empty, so its readable cores suffice for counting.
-/

public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal

variable {R : ℕ} {L : Type} {x : List Bool}

local notation "RC" => Cfg R Bool (CompState R L) x

private abbrev fixed (hR : 0 < R) (P : RegProg R L) : RC → RC :=
  Cslib.Turing.MultiTapeTM.stepWith (rawTable hR P false)

private theorem no_read_of_unique (hR : 0 < R) (P : RegProg R L) {u v : RC}
    (det : ∀ s, (compile hR P).Step u s ↔ s = v) : readsCoin u = false := by
  unfold readsCoin
  cases h : u.state with
  | none => rfl
  | some q =>
    cases q <;> try rfl
    case guessRun i dest =>
      cases hw : u.workTapeSymbols i with
      | none => simp [hw]
      | some w =>
        have ht := (det _).mp (raw_step hR P true u)
        have hf := (det _).mp (raw_step hR P false u)
        have he := congrArg (fun c => c.workTapes i (u.workTapePos i)) (ht.trans hf.symm)
        simp [Cslib.Turing.MultiTapeTM.stepWith, h, rawTable, hw, Action.apply, workOne] at he

private theorem boolHalt_running {Q : Type} (a : Action R Bool Q) (hs : a.state ≠ none)
    (ho : a.output = none) : boolHalt a = a := by
  cases a with | mk i w o s => simpa [boolHalt, Option.isNone_iff_eq_none, hs] using ho.symm

private theorem normalized_next (hR : 0 < R) (P : RegProg R L) (c : RC)
    (hn : ¬ (fixed hR P c).Halted) (out : c.output = []) (out' : (fixed hR P c).output = []) :
    Cslib.Turing.MultiTapeTM.stepWith (table hR P false) c = fixed hR P c := by
  cases h : c.state with
  | none => simp [fixed, Cslib.Turing.MultiTapeTM.stepWith, h]
  | some q =>
    let a := rawTable hR P false q c.inputSymbol c.workTapeSymbols
    have hstep : fixed hR P c = a.apply c := by
      simp [fixed, Cslib.Turing.MultiTapeTM.stepWith, h, a]
    have ha : a.state ≠ none := by simpa only [hstep, Cfg.Halted, Action.apply_state] using hn
    have ho : a.output = none := by
      cases he : a.output with
      | none => rfl
      | some b => simp [hstep, Action.apply, out, he] at out'
    rw [Cslib.Turing.MultiTapeTM.stepWith, h, hstep]
    change (boolHalt a).apply c = a.apply c
    rw [boolHalt_running a ha ho]

private theorem det_trace (hR : 0 < R) (P : RegProg R L) {u v : RC}
    {n : ℕ} (path : DetPath (compile hR P) x n u v) (hv : ¬ v.Halted) (hov : v.output = []) :
    (fixed hR P)^[n] u = v ∧ ∀ j ≤ n, ((fixed hR P)^[j] u).output = [] ∧
      ∀ r off, (machineStep hR P r)^[j] (u, off) = ((fixed hR P)^[j] u, off) := by
  induction path with
  | zero c =>
    refine ⟨rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact ⟨hov, fun _ _ => rfl⟩
  | @succ n c d v det hc ho tail ih =>
    obtain ⟨endpt, pref⟩ := ih hv hov
    have hstep : fixed hR P c = d := (det _).mp (raw_step hR P false c)
    have hnd : ¬ d.Halted := by cases tail <;> assumption
    have hod : d.output = [] := (pref 0 (by omega)).1
    have norm := normalized_next hR P c (hstep ▸ hnd) ho (hstep ▸ hod)
    refine ⟨by rw [Function.iterate_succ_apply, hstep, endpt], ?_⟩
    intro j hj
    cases j with
    | zero => exact ⟨ho, fun _ _ => rfl⟩
    | succ j =>
      rw [Function.iterate_succ_apply, hstep]
      obtain ⟨hs, hp⟩ := pref j (by omega)
      refine ⟨hs, fun r off => ?_⟩
      rw [Function.iterate_succ_apply]
      have first : machineStep hR P r (c, off) = (d, off) := by
        simp [machineStep, streamStep, no_read_of_unique hR P det, norm, hstep]
      rw [first, hp]

/-- **Configurations reachable by the raw compiler.** A configuration is reachable if a
finite computation path from the initial configuration ends there. -/
@[expose] def Accessible (hR : 0 < R) (P : RegProg R L) (u : RC) : Prop :=
  ∃ path : (compile hR P).ComputationPath x, path.last = u

private theorem accessible_iterate (hR : 0 < R) (P : RegProg R L) {u : RC}
    (ha : Accessible hR P u) (j : ℕ) : Accessible hR P ((fixed hR P)^[j] u) := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    obtain ⟨p, hp⟩ := ih
    let p' := p.toRunPath.snoc (fixed hR P p.last) (raw_step hR P false p.last)
    refine ⟨⟨p', by simpa [p'] using p.head_eq⟩, ?_⟩
    simp only [p', RelSeries.last_snoc, hp, Function.iterate_succ_apply']

private theorem cfg_eq_of_core {u v : RC} (h : u.core = v.core) (ho : u.output = v.output) :
    u = v := by
  cases u; cases v
  simp_all [Cfg.core, Cfg.storage]

/-- **Bounding a forced phase by the number of reachable cores.** A deterministic compiler
segment from a reachable configuration to a running, silent endpoint can reach that endpoint
within a bound on the number of reachable cores. Its duration is independent of the coin
stream, and the logical coin cursor does not advance. -/
theorem forced_phase_bound (hR : 0 < R) (P : RegProg R L) {u v : RC} {n B : ℕ}
    (ha : Accessible hR P u) (path : DetPath (compile hR P) x n u v)
    (hv : ¬ v.Halted) (hov : v.output = [])
    (hB : (Set.range fun p : (compile hR P).ComputationPath x => p.last.core).encard ≤ (B : ℕ∞)) :
    ∃ k ≤ B, ∀ r off, (machineStep hR P r)^[k] (u, off) = (v, off) := by
  classical
  obtain ⟨endpt, pref⟩ := det_trace hR P path hv hov
  let f := fixed hR P (x := x)
  have ex : ∃ j, f^[j] u = v := ⟨n, endpt⟩
  let k := Nat.find ex
  have he : f^[k] u = v := Nat.find_spec ex
  have hk : k ≤ n := Nat.find_min' ex endpt
  have distinct (i j : Fin k) (hij : i.val < j.val) (eq : (f^[i.val] u).core = (f^[j.val] u).core) :
      False := by
    have same := cfg_eq_of_core eq (((pref _ (i.isLt.le.trans hk)).1).trans
      (pref _ (j.isLt.le.trans hk)).1.symm)
    have eq' := congrArg (f^[k - j.val]) same
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel j.isLt.le, he] at eq'
    exact Nat.find_min ex (show k - j.val + i.val < k by omega) eq'
  have inj : Function.Injective (fun i : Fin k => (f^[i.val] u).core) := by
    intro i j h
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact (distinct i j hij h).elim
    · exact Fin.ext hij
    · exact (distinct j i hij h.symm).elim
  have bound : (k : ℕ∞) ≤ (B : ℕ∞) := calc
    _ = (Set.univ : Set (Fin k)).encard := by simp
    _ ≤ _ := Set.encard_le_encard_of_injOn (f := fun i : Fin k => (f^[i.val] u).core)
      (fun i _ => by obtain ⟨path, e⟩ := accessible_iterate hR P ha i.val
                     exact ⟨path, congrArg Cfg.core e⟩) inj.injOn
    _ ≤ _ := hB
  exact ⟨k, by exact_mod_cast bound, fun r off => (pref k hk).2 r off |>.trans (by rw [← he])⟩

/-- **Reachability after a deterministic phase.** A forced compiler path ending in a running,
silent configuration preserves reachability from the raw machine's initial state. -/
theorem Accessible.after_forced (hR : 0 < R) (P : RegProg R L) {u v : RC} {n : ℕ}
    (ha : Accessible hR P u) (path : DetPath (compile hR P) x n u v) (hv : ¬ v.Halted)
    (hov : v.output = []) : Accessible hR P v :=
  (det_trace hR P path hv hov).1 ▸ accessible_iterate hR P ha n

/-- **Bounded initialization of register tapes.** For a fixed finite control there is one
polynomial clock by which the compiler finishes formatting every nonempty input's registers.
The resulting configuration is reachable, with all registers zero and the head on the first
input bit; formatting consumes no logical coins. -/
theorem bounded_initialization (hR : 0 < R) (L : Type) [Finite L] :
    ∃ p : Polynomial ℕ, ∀ (P : RegProg R L) (x : List Bool), x ≠ [] →
      ∃ (u : Cfg R Bool (CompState R L) x), Accessible hR P u ∧
        u.state = some (.exec P.start) ∧ u.inputPos = 1 ∧ ReadyCfg (fun _ => 0) u ∧
        ∃ k ≤ p.eval x.length, ∀ r off,
          (machineStep hR P r)^[k] ((compile hR P).initCfg x, off) = (u, off) := by
  obtain ⟨p, hc⟩ := exists_core_polynomial hR L
  refine ⟨p, fun P x hx => ?_⟩
  obtain ⟨j, u, _, path, hq, hi, hr⟩ := detPath_init_nonempty hR P hx
  have ha : Accessible hR P ((compile hR P).initCfg x) := ⟨⟨RelSeries.singleton _ _, rfl⟩, rfl⟩
  have hn : ¬ u.Halted := by simp [Cfg.Halted, hq]
  have he := (det_trace hR P path hn hr.2).1
  exact ⟨u, he ▸ accessible_iterate hR P ha j, hq, hi, hr,
    forced_phase_bound hR P ha path hn hr.2 (hc P x)⟩

end Cslib.Complexity.USTCON.Machine
