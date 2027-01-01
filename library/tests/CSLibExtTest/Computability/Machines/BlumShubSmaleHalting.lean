/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.BlumShubSmaleHalting

/-!
# Tests for oracle machines and halting problems of Blum-Shub-Smale machines

Checks of `CSLibExt.Computability.Machines.BlumShubSmaleHalting`, through its public equations
and characterizations with an ordinary import:

* the machine that halts at once with its input computes the identity, so every set of real
  vectors is BSS many-one reducible to itself and the set of all vectors is BSS-semidecidable;
* the set of all vectors is BSS-decidable, by a machine that loads the constant `1`;
* the code of a plain machine is the code of its oracle lift, which makes no query;
* the code of the halting machine followed by any input lies in the halting problem, while the code
  of the empty program, which gets stuck at once, followed by any input does not, since distinct
  machines have distinct codes;
* the oracle machine that queries its input and halts on the answer yes has the oracle set as its
  halting domain, so every set is semidecidable with itself as oracle;
* a query whose length register holds a negative integer gets stuck;
* the iterate number `1` of the halting problems is the halting problem relative to `ℍ`.
-/

namespace BSS

/-- The vector of the first `x.length` registers of the initial tape of `x` is `x`. -/
private theorem range_map_init_tape (x : List ℝ) :
    (List.range x.length).map (Configuration.init (k := 0) x).tape = x := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range, Configuration.init]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  rfl

/-- The machine that halts at once and outputs its input. -/
private def echo : Machine 0 0 := ⟨[.halt 0], Fin.elim0⟩

private theorem echo_computes (x : List ℝ) : echo.Computes x x := by
  refine ⟨1, ?_⟩
  have h := range_map_init_tape x
  simp only [Machine.runFrom, Machine.step, echo] at h ⊢
  simp [Configuration.init] at h ⊢
  exact h

-- The halting machine computes the identity, so every set reduces to itself.
example (S : Set (List ℝ)) : ManyOneReducible S S :=
  (manyOneReducible_iff S S).2 ⟨id, (isComputable_iff id).2 ⟨0, 0, echo, echo_computes⟩, rfl⟩

-- The set of all vectors is semidecidable: the halting machine halts on every input.
example : IsSemidecidable Set.univ :=
  (isSemidecidable_iff _).2 ⟨0, 0, echo, Set.eq_univ_of_forall fun x ↦ ⟨x, echo_computes x⟩⟩

/-- The machine that writes the constant `1` and outputs it. -/
private def one : Machine 1 1 :=
  ⟨[.load (.direct 0) 0, .clearIndex 1, .incrementIndex 1, .halt 1], fun _ ↦ 1⟩

-- The set of all vectors is decidable: the machine reports `[1]` on every input.
example : IsDecidable Set.univ := by
  refine (isDecidable_iff _).2 ⟨1, 1, one, fun x ↦ ⟨fun _ ↦ ⟨4, ?_⟩, fun h ↦ absurd trivial h⟩⟩
  simp [Machine.runFrom, Machine.step, one, Configuration.init]

-- The code of a plain machine is the code of its oracle lift, which makes no query.
example : echo.programCode = (⟨[.base (.halt 0)], Fin.elim0⟩ : OracleMachine 0 0).programCode := by
  rw [Machine.programCode_eq]
  rfl

-- The code of the halting machine followed by any input lies in the halting problem.
example (x : List ℝ) : (echo.programCode : ℝ) :: x ∈ haltingProblem :=
  mem_haltingProblem.2 ⟨0, echo, x, ⟨x, echo_computes x⟩, rfl⟩

/-- The empty program, which gets stuck at once. -/
private def idle : Machine 0 0 := ⟨[], Fin.elim0⟩

-- The code of the empty program followed by any input is not in the halting problem: a machine
-- with that code is the empty program, which halts on no input.
example (x : List ℝ) : (idle.programCode : ℝ) :: x ∉ haltingProblem := by
  intro hv
  obtain ⟨k, m, y, ⟨output, fuel, hrun⟩, hcons⟩ := mem_haltingProblem.1 hv
  obtain ⟨hcode, -⟩ := List.cons.inj hcons
  have hm : (⟨0, idle⟩ : Σ k, Machine k 0) = ⟨k, m⟩ :=
    Machine.programCode_injective (Nat.cast_injective hcode)
  obtain ⟨rfl, hm'⟩ := Sigma.mk.inj hm
  subst hm'
  cases fuel with
  | zero => simp [Machine.runFrom] at hrun
  | succ n => simp [Machine.runFrom, Machine.step, idle] at hrun

/-- The oracle machine that asks whether its input lies in the oracle set and halts with its input
on the answer yes; on the answer no it continues outside its program and gets stuck. -/
private def ask : OracleMachine 0 0 := ⟨[.query 0 1 2, .base (.halt 0)], Fin.elim0⟩

private theorem ask_haltingDomain (O : Set (List ℝ)) : ask.haltingDomain O = O := by
  ext x
  have hq : ask.code[(Configuration.init (k := 0) x).pc]? = some (.query 0 1 2) := rfl
  have hn : (Configuration.init (k := 0) x).index 0 = (x.length : ℤ) := by
    simp [Configuration.init]
  rw [OracleMachine.mem_haltingDomain]
  constructor
  · rintro ⟨output, hc⟩
    obtain ⟨fuel, hrun⟩ := OracleMachine.computes_iff.1 hc
    by_contra hx
    have hstep := OracleMachine.step_query_of_not_mem (O := O) hq hn
      (by rwa [range_map_init_tape])
    cases fuel with
    | zero => simp [OracleMachine.runFrom_zero] at hrun
    | succ n =>
      rw [OracleMachine.runFrom_succ, hstep] at hrun
      dsimp only at hrun
      cases n with
      | zero => simp [OracleMachine.runFrom_zero] at hrun
      | succ n =>
        rw [OracleMachine.runFrom_succ, OracleMachine.step_of_none (by rfl)] at hrun
        simp at hrun
  · intro hx
    refine ⟨x, OracleMachine.computes_iff.2 ⟨2, ?_⟩⟩
    have hstep := OracleMachine.step_query_of_mem (O := O) hq hn (by rwa [range_map_init_tape])
    rw [OracleMachine.runFrom_succ, hstep]
    dsimp only
    rw [OracleMachine.runFrom_succ,
      OracleMachine.step_base (i := .halt 0) rfl ⟨[.jump 0, .halt 0], Fin.elim0⟩ rfl rfl]
    have h := range_map_init_tape x
    simp only [Machine.step] at h ⊢
    simp [Configuration.init] at h ⊢
    exact h

-- Every set of real vectors is semidecidable with itself as the oracle.
example (O : Set (List ℝ)) : IsSemidecidableWith O O :=
  (isSemidecidableWith_iff O O).2 ⟨0, 0, ask, ask_haltingDomain O⟩

/-- An oracle machine that makes its length register negative before a query. -/
private def negativeQuery : OracleMachine 0 0 :=
  ⟨[.base (.decrementIndex 0), .query 0 0 0], Fin.elim0⟩

-- A query whose length register holds a negative integer gets stuck.
example (O : Set (List ℝ)) : negativeQuery.runFrom O (Configuration.init []) 2 = .stuck := by
  let p : Machine 0 0 := ⟨[.decrementIndex 0, .jump 0], Fin.elim0⟩
  obtain ⟨s, hs, hpc, hidx⟩ : ∃ s, p.step (Configuration.init []) = .running s ∧ s.pc = 1 ∧
      s.index 0 = -1 := ⟨_, rfl, rfl, rfl⟩
  rw [OracleMachine.runFrom_succ, OracleMachine.step_base (i := .decrementIndex 0) rfl p rfl rfl,
    hs]
  dsimp only
  rw [OracleMachine.runFrom_succ, OracleMachine.step_query_of_neg (yes := 0) (no := 0)
    (by rw [hpc]; rfl) (by rw [hidx]; norm_num)]

-- The iterate number `1` of the halting problems is the halting problem relative to `ℍ`.
example : iteratedHaltingProblem 1 = haltingProblemWith haltingProblem := by
  rw [iteratedHaltingProblem_succ, iteratedHaltingProblem_zero]

end BSS
