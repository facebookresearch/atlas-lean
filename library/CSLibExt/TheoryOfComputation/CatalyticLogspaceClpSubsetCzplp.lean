/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.CatalyticLogspace
public import CSLibExt.Computability.Complexity.Classes

import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes

/-!
# CLP is contained in CZPLP

`Cslib.CatalyticLogspaceWanted.clp_subset_czplp`: every decision problem in $\mathsf{CLP}$ lies
in $\mathsf{CZPLP}$.

The proof turns a $\mathsf{CLP}$ machine with tapes $0, 1, \dots, k$ into a randomized catalytic
machine with tapes $0, 1, \dots, k + 1$ by CSLib's `Turing.MultiTapeTM.extendTapes` along the
embedding `Fin.succAboveEmb 1`, which sends tape $0$ to tape $0$ and tape $j + 1$ to tape $j + 2$.
The new machine runs the old one on tapes $0, 2, \dots, k + 1$ and never writes on or moves the
random tape $1$. Every step of the old machine maps to a step of the new one
(`Turing.MultiTapeTM.embedHom`), so the new machine has the same work space, catalytic space,
step bound and output; in particular its output after the polynomial step bound is always the
answer, never $\bot$, so the set of random strings giving $\bot$ is empty.

## Main results

* `Cslib.CatalyticLogspaceWanted.clp_subset_czplp`: $\mathsf{CLP} \subseteq \mathsf{CZPLP}$.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read): §1.2 before Theorem 1.2, and §1.3 (p. 555); Definitions 2.1, 2.3 and 2.4
(pp. 558–559).
-/

public section

set_option autoImplicit false

namespace Cslib.CatalyticLogspaceWanted

open Cslib.Complexity.Catalytic _root_.Turing _root_.Turing.MultiTapeTM

variable {k : ℕ} {State : Type*}

/-- Tape $1$ lies outside the range of `Fin.succAboveEmb 1`. -/
private lemma one_notMem_range_succAboveEmb :
    (1 : Fin (k + 2)) ∉ Set.range (Fin.succAboveEmb (1 : Fin (k + 2))) :=
  fun ⟨j, hj⟩ ↦ Fin.succAbove_ne 1 j hj

/-- The catalytic start configuration, placed on tapes $0, 2, \dots, k + 1$ next to the random
tape $1$, is the randomized start configuration. -/
private lemma embed_catalyticStart (q₀ : State) (x τ ρ : List Bool) :
    embed (Fin.succAboveEmb 1) (catalyticStart (k := k) q₀ x τ)
      (randomizedStart (k := k) q₀ x τ ρ).workTapes
      (randomizedStart (k := k) q₀ x τ ρ).workTapePos = randomizedStart q₀ x τ ρ := by
  refine (embed_eq_of_forall_embed _ _ (fun j ↦ ?_) fun _ ↦ rfl).trans rfl
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rfl
  · simp only [randomizedStart, catalyticStart, wordsCfg, Fin.coe_succAboveEmb,
      Fin.one_succAbove_succ, Fin.cons_succ]

/-- The run of the extended machine from the randomized start configuration is the run of the
original machine from the catalytic start configuration, placed on tapes $0, 2, \dots, k + 1$. -/
private lemma runFrom_extendTapes (tm : MultiTapeTM (k + 1) Bool State) (x τ ρ : List Bool)
    (j : ℕ) :
    (tm.extendTapes (Fin.succAboveEmb 1)).runFrom
        (randomizedStart (tm.extendTapes (Fin.succAboveEmb 1)).q₀ x τ ρ) j =
      embed (Fin.succAboveEmb 1) (tm.runFrom (catalyticStart tm.q₀ x τ) j)
        (randomizedStart (k := k) tm.q₀ x τ ρ).workTapes
        (randomizedStart (k := k) tm.q₀ x τ ρ).workTapePos := by
  have h := runFrom_map (embedHom tm (Fin.succAboveEmb 1)
    (randomizedStart (k := k) tm.q₀ x τ ρ).workTapes
    (randomizedStart (k := k) tm.q₀ x τ ρ).workTapePos) (catalyticStart tm.q₀ x τ) j
  rw [embedHom_apply, embedHom_apply, embed_catalyticStart] at h
  exact h

/-- Placing a configuration on tapes $0, 2, \dots, k + 1$ keeps its tape $0$. -/
private lemma embed_workTapes_zero {x : List Bool} (cfg : Cfg (k + 1) Bool State x)
    (tapes : Fin (k + 2) → ℤ → Option Bool) (heads : Fin (k + 2) → ℤ) :
    (embed (Fin.succAboveEmb 1) cfg tapes heads).workTapes 0 = cfg.workTapes 0 :=
  embed_workTapes_embed _ cfg tapes heads 0

/-- Placing a configuration on tapes $0, 2, \dots, k + 1$ keeps the head of its tape $0$. -/
private lemma embed_workTapePos_zero {x : List Bool} (cfg : Cfg (k + 1) Bool State x)
    (tapes : Fin (k + 2) → ℤ → Option Bool) (heads : Fin (k + 2) → ℤ) :
    (embed (Fin.succAboveEmb 1) cfg tapes heads).workTapePos 0 = cfg.workTapePos 0 :=
  embed_workTapePos_embed _ cfg tapes heads 0

/-- A halted catalytic run reaches the same configuration at any later halted time. -/
private lemma runFrom_eq_of_runsCatalytically {tm : MultiTapeTM (k + 1) Bool State}
    {s c t T : ℕ} {x τ o : List Bool} (h : RunsCatalytically tm s c x τ T o)
    (ht : (tm.runFrom (catalyticStart tm.q₀ x τ) t).Halted) :
    tm.runFrom (catalyticStart tm.q₀ x τ) t = tm.runFrom (catalyticStart tm.q₀ x τ) T := by
  rcases le_total T t with hle | hle
  · exact tm.runFrom_eq_of_halt _ hle h.halted
  · exact (tm.runFrom_eq_of_halt _ hle ht).symm

/-- The extended machine outputs the answer of the catalytic run after any step bound at which the
original machine is halted. -/
private lemma output_extendTapes {tm : MultiTapeTM (k + 1) Bool State} {s c t T : ℕ}
    {x τ o : List Bool} (h : RunsCatalytically tm s c x τ T o)
    (ht : (tm.runFrom (catalyticStart tm.q₀ x τ) t).Halted) (ρ : List Bool) :
    ((tm.extendTapes (Fin.succAboveEmb 1)).runFrom
        (randomizedStart (tm.extendTapes (Fin.succAboveEmb 1)).q₀ x τ ρ) t).output = o := by
  rw [runFrom_extendTapes, embed_output, runFrom_eq_of_runsCatalytically h ht, h.output_eq]

/-- **The extended machine runs with zero error.** If the original machine runs catalytically
with answer $[b]$ in $T$ steps and is halted after $t$ steps, the extended machine makes a
zero-error run with answer $b$ and $t$ steps from every random string. -/
private lemma runsZeroError_extendTapes {tm : MultiTapeTM (k + 1) Bool State} {s c t T : ℕ}
    {x τ : List Bool} {b : Bool} (h : RunsCatalytically tm s c x τ T [b])
    (ht : (tm.runFrom (catalyticStart tm.q₀ x τ) t).Halted) (ρ : List Bool) :
    RunsZeroError (tm.extendTapes (Fin.succAboveEmb 1)) s c x τ ρ t b where
  halted := by
    rw [runFrom_extendTapes]
    exact ht
  answers := Or.inl (output_extendTapes h ht ρ)
  restores := by
    rw [runFrom_extendTapes, embed_workTapes_zero, runFrom_eq_of_runsCatalytically h ht]
    exact h.restores
  work_space := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ : ∃ q : tm.RunPath x, q.head = catalyticStart tm.q₀ x τ ∧
        p = q.map (embedHom tm (Fin.succAboveEmb 1)
          (randomizedStart (k := k) tm.q₀ x τ ρ).workTapes
          (randomizedStart (k := k) tm.q₀ x τ ρ).workTapePos) := by
      refine ⟨.ofDeterministic tm (catalyticStart tm.q₀ x τ) p.length, rfl, ?_⟩
      rw [MultiTapeNTM.RunPath.map_ofDeterministic, embedHom_apply, embed_catalyticStart]
      exact p.eq_ofDeterministic.trans (by rw [hp]; rfl)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) (h.work_space q hq)
    refine congrArg Finset.card (q.visitedByTapeHead_map _ fun cfg _ ↦ ?_)
    change (embed (Fin.succAboveEmb 1) cfg _ _).workTapePos (Fin.succAboveEmb 1 i.succ) = _
    exact embed_workTapePos_embed _ cfg _ _ i.succ
  catalytic_tape j := by
    obtain ⟨⟨w, hw, htape⟩, hlo, hhi⟩ := h.catalytic_tape j
    rw [runFrom_extendTapes]
    exact ⟨⟨w, hw, (embed_workTapes_zero ..).trans htape⟩,
      (embed_workTapePos_zero ..).symm ▸ hlo, (embed_workTapePos_zero ..).symm ▸ hhi⟩
  random_read_only j := by
    rw [runFrom_extendTapes, embed_workTapes_of_notMem_range _ _ _ _ one_notMem_range_succAboveEmb]
    simp only [randomizedStart, wordsCfg, Fin.cons_one, Fin.cons_zero]
  random_one_way j := by
    rw [runFrom_extendTapes, runFrom_extendTapes,
      embed_workTapePos_of_notMem_range _ _ _ _ one_notMem_range_succAboveEmb,
      embed_workTapePos_of_notMem_range _ _ _ _ one_notMem_range_succAboveEmb]

/-- If every output equals the same singleton `[b]`, twice the `⊥`-count is at most `2 ^ t`. -/
private lemma two_mul_ncard_bot_le {tm : MultiTapeTM (k + 2) Bool State} {t : ℕ}
    {x τ : List Bool} {b : Bool}
    (hout : ∀ ρ : List Bool, (tm.runFrom (randomizedStart tm.q₀ x τ ρ) t).output = [b]) :
    2 * Set.ncard {ρ : Fin t → Bool |
      (tm.runFrom (randomizedStart tm.q₀ x τ (List.ofFn ρ)) t).output = []} ≤ 2 ^ t := by
  have hempty : {ρ : Fin t → Bool |
      (tm.runFrom (randomizedStart tm.q₀ x τ (List.ofFn ρ)) t).output = []} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ρ hρ ↦ by simp [hout] at hρ
  rw [hempty, Set.ncard_empty]
  exact (Nat.mul_zero 2).trans_le (Nat.zero_le _)

/-- **CLP is contained in CZPLP.** Every decision problem in $\mathsf{CLP}$ lies in
$\mathsf{CZPLP}$: $\mathsf{CLP} \subseteq \mathsf{CZPLP}$.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), Definitions 2.1, 2.3 and 2.4 (pp. 558–559), for the classes.
The source does not state this inclusion separately. -/
public theorem clp_subset_czplp : CLP ⊆ CZPLP := by
  rintro L ⟨d, p, k, State, hState, tm, hcomp, htime⟩
  refine ⟨d, p, k, State, hState, tm.extendTapes (Fin.succAboveEmb 1), fun x τ ↦ ?_⟩
  obtain ⟨T, hT⟩ := hcomp x τ
  exact ⟨fun ρ ↦ runsZeroError_extendTapes hT (htime x τ) _,
    two_mul_ncard_bot_le fun ρ ↦ output_extendTapes hT (htime x τ) ρ⟩

end Cslib.CatalyticLogspaceWanted
