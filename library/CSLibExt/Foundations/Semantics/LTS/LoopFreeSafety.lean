/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.LoopFreePaths
public import Mathlib.Logic.Relator
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Safety by induction over loop-free paths

For a finite-state transition system whose transition relation is left-total,
induction over loop-free paths decides safety by length at most the number of
states, returning a shortest counterexample when unsafe. Dropping both
loop-free restrictions loses completeness.

## Main results

* `Cslib.LTS.loopFree_induction_decides_safety`: induction over loop-free paths
  terminates within `Nat.card State` steps, decides `Cslib.LTS.IsPSafe`, returns
  a shortest counterexample when unsafe, and cannot omit the loop-free
  restrictions.

## References

* [M. Sheeran, S. Singh and G. Stålmarck, *Checking safety properties using
  induction and a SAT-solver* (author's copy, §§2, 2.1 and 2.2, pp. 1–4 for
  paths and safety; §3, Algorithm 1 and its analysis, pp. 5–6 for the tests,
  shortest trace, termination and need for loop freedom)][sheeran2000safetyAuthor].
  Published in FMCAD 2000, LNCS 1954, Springer, §3, Algorithm 1 (not read;
  unverified).
  https://www.cse.chalmers.se/~ms/FMCAD00.pdf
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.LTS

private theorem loopFreePath_length_le_card {State : Type*} [Finite State]
    {T : LTS State Unit} {s : ℕ → State} {n : ℕ} (h : T.LoopFreePath s n) :
    n + 1 ≤ Nat.card State := by
  have hcard := Nat.card_le_card_of_injective (fun k : Fin (n + 1) => s k) h.2
  simpa [Nat.card_fin] using hcard

private theorem exists_finiteRun_of_leftTotal {State : Type*}
    {T : LTS State Unit} (htotal : Relator.LeftTotal T.UnlabelledTr)
    (x : State) (n : ℕ) : ∃ s, T.FiniteRun s n ∧ s 0 = x := by
  induction n with
  | zero => exact ⟨fun _ => x, finiteRun_zero, rfl⟩
  | succ n ih =>
    obtain ⟨s, hrun, h0⟩ := ih
    obtain ⟨y, hy⟩ := htotal (s n)
    let s' : ℕ → State := fun k => if k ≤ n then s k else y
    refine ⟨s', fun k hk => ?_, ?_⟩
    · by_cases hkn : k < n
      · have hk1 : s' k = s k := ite_eq_left hkn.le
        have hk2 : s' (k + 1) = s (k + 1) := ite_eq_left hkn
        rw [hk1, hk2]
        exact hrun k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        have hk1 : s' k = s k := ite_eq_left le_rfl
        have hk2 : s' (k + 1) = y := ite_eq_right (by omega)
        rw [hk1, hk2]
        exact hy
    · simp [s', h0]

/-- **Induction over loop-free paths decides safety.** Consider a finite state space with a
transition relation giving every state a successor, an initial set $I$ and a property $P$.
At each length $i$ starting at zero, answer safe if no loop-free path of that length starts
in $I$ or none ends outside $P$. Otherwise return any path of that length from $I$ to outside
$P$ if one exists, and advance to the next length if not. A path of length $i$ uses the first
$i+1$ states of a sequence. Only the safety test requires distinct states.

A loop-free path visits at most the number of states. The first return occurs by the length
equal to that number, even for an empty state space or initial set. The answer is safe exactly
when every state reachable from $I$ belongs to $P$. Every returned path is a shortest
counterexample. From each state there are unrestricted paths of every length. Dropping both
loop-free restrictions loses completeness: some finite system with a successor at each state
is safe yet has, at every length, a path starting in its initial set and a possibly different
path ending outside its property.

Source: [M. Sheeran, S. Singh and G. Stålmarck, *Checking safety properties using induction
and a SAT-solver* (author's copy, §§2, 2.1 and 2.2, pp. 1–4 for paths and safety; §3,
Algorithm 1 and its analysis, pp. 5–6 for the tests, shortest trace, termination and need
for loop freedom)][sheeran2000safetyAuthor]. Published in FMCAD 2000, LNCS 1954, Springer,
§3, Algorithm 1 (not read; unverified). -/
theorem loopFree_induction_decides_safety {State : Type*} [hfin : Finite State]
    (T : LTS State Unit) (htotal : Relator.LeftTotal T.UnlabelledTr) (I P : Set State) :
    let safeAt (i : ℕ) :=
      (¬ ∃ s, T.LoopFreePath s i ∧ s 0 ∈ I) ∨ (¬ ∃ s, T.LoopFreePath s i ∧ s i ∉ P)
    let counterexample (i : ℕ) (s : ℕ → State) := T.FiniteRun s i ∧ s 0 ∈ I ∧ s i ∉ P
    let returns (i : ℕ) (result : Option (ℕ → State)) :=
      match result with
      | none => safeAt i
      | some s => ¬ safeAt i ∧ counterexample i s
    (∀ s n, T.LoopFreePath s n → n + 1 ≤ Nat.card State) ∧
    (∃ i ≤ Nat.card State, (∀ j < i, ¬ ∃ result, returns j result) ∧
      (∃ result, returns i result) ∧
      (returns i none ↔ T.IsPSafe I P) ∧
      ∀ s, returns i (some s) → ∀ n t, counterexample n t → i ≤ n) ∧
    (∀ x : State, ∀ n : ℕ, ∃ s, T.FiniteRun s n ∧ s 0 = x) ∧
    ∃ (S : Type) (U : LTS S Unit) (J Q : Set S),
      Finite S ∧ Relator.LeftTotal U.UnlabelledTr ∧ U.IsPSafe J Q ∧
      ∀ n : ℕ, (∃ s, U.FiniteRun s n ∧ s 0 ∈ J) ∧ (∃ t, U.FiniteRun t n ∧ t n ∉ Q) := by
  classical
  dsimp only
  let safeAt (i : ℕ) : Prop :=
    (¬ ∃ s, T.LoopFreePath s i ∧ s 0 ∈ I) ∨ (¬ ∃ s, T.LoopFreePath s i ∧ s i ∉ P)
  let counterexample (i : ℕ) (s : ℕ → State) : Prop := T.FiniteRun s i ∧ s 0 ∈ I ∧ s i ∉ P
  let returns (i : ℕ) (result : Option (ℕ → State)) : Prop :=
    match result with
    | none => safeAt i
    | some s => ¬ safeAt i ∧ counterexample i s
  have hsafe_card : safeAt (Nat.card State) := Or.inl fun ⟨s, hlf, _⟩ => by
    have hle := loopFreePath_length_le_card hlf
    omega
  have hex : ∃ k, ∃ result, returns k result := ⟨Nat.card State, none, hsafe_card⟩
  let i : ℕ := Nat.find hex
  have hi_le : i ≤ Nat.card State := Nat.find_min' hex ⟨none, hsafe_card⟩
  have hprev : ∀ j < i, ¬ ∃ result, returns j result := fun j hj => Nat.find_min hex hj
  have hres : ∃ result, returns i result := Nat.find_spec hex
  have hshortest : ∀ n t, counterexample n t → i ≤ n := by
    intro n t hct
    have hex_ce : ∃ m, ∃ s, counterexample m s := ⟨n, t, hct⟩
    let m : ℕ := Nat.find hex_ce
    have hm_le : m ≤ n := Nat.find_min' hex_ce ⟨t, hct⟩
    obtain ⟨s, hs_run, hs_init, hs_bad⟩ := Nat.find_spec hex_ce
    have hs_lf : T.LoopFreePath s m :=
      shortest_loopFreePath hs_run fun tt k htt hstart hend =>
        Nat.find_min' hex_ce ⟨tt, htt, hstart.symm ▸ hs_init, hend.symm ▸ hs_bad⟩
    have hnsafe_m : ¬ safeAt m := fun h =>
      h.elim (fun h1 => h1 ⟨s, hs_lf, hs_init⟩) (fun h2 => h2 ⟨s, hs_lf, hs_bad⟩)
    have hret_m : ∃ result, returns m result := ⟨some s, hnsafe_m, hs_run, hs_init, hs_bad⟩
    have hi_le_m : i ≤ m := by
      by_contra hlt
      exact hprev m (Nat.lt_of_not_ge hlt) hret_m
    omega
  have hiff : returns i none ↔ T.IsPSafe I P := by
    constructor
    · intro hsafe_i
      rw [isPSafe_iff_forall_finiteRun]
      intro t n hinit hrun
      by_contra hbad
      have hex_ce : ∃ m, ∃ s, counterexample m s := ⟨n, t, hrun, hinit, hbad⟩
      let m : ℕ := Nat.find hex_ce
      obtain ⟨s, hs_run, hs_init, hs_bad⟩ := Nat.find_spec hex_ce
      have hs_lf : T.LoopFreePath s m :=
        shortest_loopFreePath hs_run fun tt k htt hstart hend =>
          Nat.find_min' hex_ce ⟨tt, htt, hstart.symm ▸ hs_init, hend.symm ▸ hs_bad⟩
      have hi_le_m : i ≤ m := hshortest m s ⟨hs_run, hs_init, hs_bad⟩
      have hpre : T.LoopFreePath (fun k => s (k + 0)) i := hs_lf.subpath (by omega)
      have hsuf : T.LoopFreePath (fun k => s (k + (m - i))) i := hs_lf.subpath (by omega)
      rcases hsafe_i with h1 | h2
      · exact h1 ⟨fun k => s (k + 0), hpre, hs_init⟩
      · refine h2 ⟨fun k => s (k + (m - i)), hsuf, ?_⟩
        simpa [show i + (m - i) = m by omega] using hs_bad
    · intro hsafe
      obtain ⟨result, hresult⟩ := hres
      cases result with
      | none => exact hresult
      | some s =>
        exact False.elim (hresult.2.2.2
          (isPSafe_iff_forall_finiteRun.mp hsafe s i hresult.2.2.1 hresult.2.1))
  refine ⟨fun _ _ => loopFreePath_length_le_card, ?_, exists_finiteRun_of_leftTotal htotal, ?_⟩
  · exact ⟨i, hi_le, hprev, hres, hiff, fun _ _ n t hct => hshortest n t hct⟩
  · let U : LTS (Fin 2) Unit := ⟨fun s _ t => s = t⟩
    refine ⟨Fin 2, U, {0}, {0}, inferInstance, fun s => ⟨s, (), rfl⟩, ?_, fun n => ?_⟩
    · rw [isPSafe_iff_forall_finiteRun]
      intro s n hinit hrun
      have heq : ∀ k ≤ n, s k = s 0 := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          obtain ⟨_, hstep⟩ := hrun k (by omega)
          exact hstep.symm.trans (ih (by omega))
      rw [heq n le_rfl]
      exact hinit
    · exact ⟨⟨fun _ => 0, fun _ _ => ⟨(), rfl⟩, rfl⟩,
             ⟨fun _ => 1, fun _ _ => ⟨(), rfl⟩, by simp⟩⟩

end Cslib.LTS
