/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.CounterNets

/-!
# Tests for zero-dimensional counter nets

The language of Boolean words starting with `true` is regular: it is accepted
by an explicit three-state DFA, hence by some `0`-counter net, and an explicit
two-state `0`-counter net accepts it, hence it is regular. Both directions of
the correspondence are exercised on this non-degenerate instance.

Source: Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun,
"Dimension-Minimality and Primality of Counter Nets", in *Foundations of
Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in
Computer Science, Springer, 2024, pp. 229–249,
https://doi.org/10.1007/978-3-031-57231-9_11; read in arXiv:2307.14492v2:
Section 1 and Remark 1 (the result), Section 2 (counter nets, runs and languages).
-/

namespace MathlibExtTest.TheoryOfComputation.CounterNets

open Cslib.CounterNetsWanted

/-- Step function of the DFA for words starting with `true`: from the start
state `0`, `true` moves to the accepting state `1` and `false` to the rejecting
state `2`; both `1` and `2` loop. -/
private def dfaStep (q : Fin 3) (a : Bool) : Fin 3 :=
  if q = 0 then (if a then 1 else 2) else q

/-- The DFA for words starting with `true`. -/
private def startsTrueDFA : DFA Bool (Fin 3) where
  step := dfaStep
  start := 0
  accept := {1}

/-- The accepting state of the DFA loops on every word. -/
private theorem evalFrom_one :
    ∀ (x : List Bool), startsTrueDFA.evalFrom 1 x = 1 := by
  intro x
  induction x with
  | nil => exact DFA.evalFrom_nil startsTrueDFA 1
  | cons a x' ih =>
    rw [DFA.evalFrom_cons]
    have hstep : startsTrueDFA.step 1 a = 1 := by cases a <;> rfl
    rw [hstep]
    exact ih

/-- The rejecting state of the DFA loops on every word. -/
private theorem evalFrom_two :
    ∀ (x : List Bool), startsTrueDFA.evalFrom 2 x = 2 := by
  intro x
  induction x with
  | nil => exact DFA.evalFrom_nil startsTrueDFA 2
  | cons a x' ih =>
    rw [DFA.evalFrom_cons]
    have hstep : startsTrueDFA.step 2 a = 2 := by cases a <;> rfl
    rw [hstep]
    exact ih

/-- The DFA accepts exactly the words starting with `true`. -/
private theorem dfa_accepts :
    startsTrueDFA.accepts = {w | w.head? = some true} := by
  ext w
  change w ∈ startsTrueDFA.accepts ↔ w.head? = some true
  cases w with
  | nil =>
    have hP : ([] : List Bool) ∉ startsTrueDFA.accepts := by
      intro hcon
      have he := (DFA.mem_acceptsFrom startsTrueDFA).mp hcon
      simp only [startsTrueDFA, DFA.evalFrom_nil, Set.mem_singleton_iff] at he
      exact absurd he (by decide)
    simp [hP]
  | cons a x =>
    cases a with
    | true =>
      have e1 : startsTrueDFA.evalFrom startsTrueDFA.start (true :: x) = 1 := by
        rw [DFA.evalFrom_cons,
          show startsTrueDFA.step startsTrueDFA.start true = 1 from rfl]
        exact evalFrom_one x
      have hP : (true :: x) ∈ startsTrueDFA.accepts := by
        apply (DFA.mem_acceptsFrom startsTrueDFA).mpr
        rw [e1]
        simp [startsTrueDFA, Set.mem_singleton_iff]
      simp [hP]
    | false =>
      have e2 : startsTrueDFA.evalFrom startsTrueDFA.start (false :: x) = 2 := by
        rw [DFA.evalFrom_cons,
          show startsTrueDFA.step startsTrueDFA.start false = 2 from rfl]
        exact evalFrom_two x
      have hP : (false :: x) ∉ startsTrueDFA.accepts := by
        intro hcon
        have he := (DFA.mem_acceptsFrom startsTrueDFA).mp hcon
        rw [e2] at he
        simp only [startsTrueDFA, Set.mem_singleton_iff] at he
        exact absurd he (by decide)
      simp [hP]

/-- Words starting with `true` form a regular language, via the DFA above. -/
private theorem startsTrue_isRegular :
    Language.IsRegular ({w : List Bool | w.head? = some true} : Language Bool) :=
  Language.isRegular_iff.mpr ⟨Fin 3, inferInstance, startsTrueDFA, dfa_accepts⟩

/-- Words starting with `true` are accepted by some `0`-counter net. -/
private theorem startsTrue_hasZeroCN :
    ∃ (Q : Type*) (_hQ : Finite Q) (A : CounterNet Bool Q 0),
      A.language = {w | w.head? = some true} :=
  (isRegular_iff_exists_zeroCN_language _).mp startsTrue_isRegular

open scoped Classical in
/-- The `0`-counter net for words starting with `true`: from the start state
`false`, `true` moves to the accepting state `true`, which loops on both
letters. -/
private noncomputable def startsTrueCN : CounterNet Bool Bool 0 where
  init := {false}
  final := {true}
  trans := {(false, true, 0, true), (true, true, 0, true), (true, false, 0, true)}

/-- The effect of a step between `0`-dimensional vectors is `0`. -/
private theorem vecDiff0_zero :
    CounterNet.vecDiff (0 : Fin 0 → ℕ) (0 : Fin 0 → ℕ) = 0 :=
  funext fun j => Fin.elim0 j

/-- Configurations staying in the accepting state: one per letter plus one. -/
private def tailCfgs : List Bool → List (Bool × (Fin 0 → ℕ))
  | [] => [(true, 0)]
  | _ :: x => (true, 0) :: tailCfgs x

/-- The staying configurations always start with the accepting state. -/
private theorem tailCfgs_shape (x : List Bool) :
    ∃ q v rest, tailCfgs x = (q, v) :: rest ∧ q = true ∧ v = 0 := by
  cases x with
  | nil => exact ⟨true, 0, [], rfl, rfl, rfl⟩
  | cons a x' => exact ⟨true, 0, _, rfl, rfl, rfl⟩

/-- The staying configurations form a run of the counter net. -/
private theorem tailRun : ∀ (x : List Bool), startsTrueCN.IsRun x (tailCfgs x) := by
  intro x
  induction x with
  | nil => exact CounterNet.IsRun.single _
  | cons a x' ih =>
    cases x' with
    | nil =>
      have hδ : (true, a, CounterNet.vecDiff (0 : Fin 0 → ℕ) 0, true) ∈
          startsTrueCN.trans := by
        rw [vecDiff0_zero]
        cases a <;> simp [startsTrueCN]
      exact CounterNet.IsRun.step hδ (CounterNet.IsRun.single _)
    | cons _a'' _x'' =>
      have hδ : (true, a, CounterNet.vecDiff (0 : Fin 0 → ℕ) 0, true) ∈
          startsTrueCN.trans := by
        rw [vecDiff0_zero]
        cases a <;> simp [startsTrueCN]
      exact CounterNet.IsRun.step hδ ih

/-- The staying configurations end in the accepting state. -/
private theorem tailLast :
    ∀ (x : List Bool), (tailCfgs x).getLast? = some (true, 0) := by
  intro x
  induction x with
  | nil => rfl
  | cons a x' ih =>
    obtain ⟨q, v, rest, htail, rfl, rfl⟩ := tailCfgs_shape x'
    change ((true, 0) :: tailCfgs x').getLast? = some (true, 0)
    rw [htail, List.getLast?_cons_cons, ← htail]
    exact ih

/-- The counter net accepts exactly the words starting with `true`. -/
private theorem startsTrueCN_language :
    startsTrueCN.language = {w | w.head? = some true} := by
  ext w
  simp only [CounterNet.language]
  constructor
  · rintro ⟨cfgs, hrun, ⟨q₀, v₀, hhead, hq₀, _hv₀⟩, ⟨qₙ, vₙ, hlast, hqn⟩⟩
    cases hrun with
    | single c =>
      have h1 : c = (q₀, v₀) := by simpa using hhead
      have h2 : c = (qₙ, vₙ) := by simpa using hlast
      have h00 : q₀ = false := by simpa [startsTrueCN] using hq₀
      have h11 : qₙ = true := by simpa [startsTrueCN] using hqn
      have h12 : (q₀, v₀) = (qₙ, vₙ) := h1.symm.trans h2
      have hqq : q₀ = qₙ := congrArg Prod.fst h12
      have hcon : (false : Bool) = true := h00.symm.trans (hqq.trans h11)
      exact absurd hcon (by decide)
    | step hδ _h =>
      have hpu : _ = (q₀, v₀) := Option.some_inj.mp hhead
      have hp : _ = q₀ := congrArg Prod.fst hpu
      dsimp only at hp
      have h00 : q₀ = false := by simpa [startsTrueCN] using hq₀
      simp only [startsTrueCN, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hδ
      obtain h1 | h2 | h3 := hδ
      · obtain ⟨-, hσ, -, -⟩ := h1
        rw [hσ]
        rfl
      · obtain ⟨hp1, -, -, -⟩ := h2
        have hcon : (true : Bool) = false := hp1.symm.trans (hp.trans h00)
        exact absurd hcon (by decide)
      · obtain ⟨hp1', -, -, -⟩ := h3
        have hcon : (true : Bool) = false := hp1'.symm.trans (hp.trans h00)
        exact absurd hcon (by decide)
  · intro hw
    cases w with
    | nil =>
      have hw' : ([] : List Bool).head? = some true := hw
      exact absurd hw' (by decide)
    | cons a x' =>
      have hw' : (a :: x').head? = some true := hw
      have ha : a = true := Option.some_inj.mp hw'
      subst ha
      obtain ⟨q, v, rest, htail, hq1, hv0⟩ := tailCfgs_shape x'
      subst hq1
      subst hv0
      have hδ0 : (false, true, CounterNet.vecDiff (0 : Fin 0 → ℕ) 0, true) ∈
          startsTrueCN.trans := by
        rw [vecDiff0_zero]
        simp [startsTrueCN]
      have htail_run := tailRun x'
      rw [htail] at htail_run
      have hrun : startsTrueCN.IsRun (true :: x')
          ((false, 0) :: (true, 0) :: rest) :=
        CounterNet.IsRun.step hδ0 htail_run
      have htl := tailLast x'
      have hlast' : ((false, 0) :: (true, 0) :: rest).getLast? =
          some (true, 0) := by
        rw [List.getLast?_cons_cons]
        rwa [← htail]
      exact ⟨_, hrun, ⟨false, 0, rfl, by simp [startsTrueCN], rfl⟩,
        true, 0, hlast', by simp [startsTrueCN]⟩

/-- Words starting with `true` form a regular language, via the counter net. -/
private theorem startsTrue_isRegular_of_CN :
    Language.IsRegular ({w : List Bool | w.head? = some true} : Language Bool) :=
  (isRegular_iff_exists_zeroCN_language _).mpr
    ⟨Bool, inferInstance, startsTrueCN, startsTrueCN_language⟩

end MathlibExtTest.TheoryOfComputation.CounterNets
