/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.SeveralIndependentKeys.RAM
import CSLibExt.Crypto.Framework.Negligible
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.EncodingConverters
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Joint security for independently keyed pseudorandom functions

Concrete and uniform RAM bounds for several keys, in the model of `SeveralIndependentKeys.RAM`.
-/

/-! ## Machine primitives -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.PRF Cslib.Crypto.Framework Finset

/-! ### Basic facts about the machine -/

theorem execute_nil (Q b k : ℕ) (coins : List Bool) (fuel : ℕ) (c : Configuration) :
    execute [] Q b k coins fuel c = .pure (some c) := by
  rw [execute]
  simp

theorem runsWithin_nil (n Q b k t : ℕ) : RunsWithin [] n Q b k 0 t := by
  intro coins oracle
  refine ⟨initial n Q b k, ?_, le_of_eq rfl⟩
  rw [execute_nil]
  rfl

theorem queryBounded_nil (n Q b k t q : ℕ) : QueryBounded [] n Q b k 0 t q := by
  intro coins
  change FreeM.IsQueryBounded q (PFunctor.FreeM.bind _ _)
  rw [execute_nil]
  trivial

-- The fuel bounds the number of queries along every path.
theorem isQueryBounded_execute (program : Program) (Q b k : ℕ) (coins : List Bool) :
    ∀ (fuel : ℕ) (c : Configuration),
      FreeM.IsQueryBounded fuel (execute program Q b k coins fuel c) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro c
  rw [execute]
  split
  · exact FreeM.isQueryBounded_pure _ _
  · split
    · exact FreeM.isQueryBounded_pure _ _
    · split
      · split
        · exact FreeM.isQueryBounded_liftBind fun _ => ih _ (by omega) _
        · exact FreeM.isQueryBounded_pure _ _
      · dsimp only
        split
        · split
          · exact FreeM.isQueryBounded_pure _ _
          · exact (ih _ (by omega) _).mono (by omega)
        · exact FreeM.isQueryBounded_pure _ _
      · exact (ih _ (by omega) _).mono (by omega)

theorem queryBounded_denote (program : Program) (n Q b k r t : ℕ) (coins : Bits r) :
    FreeM.IsQueryBounded t (denote program n Q b k r t coins) := by
  refine FreeM.isQueryBounded_bind ?_
  exact FreeM.IsQueryBoundedWith.mono (fun _ _ _ => trivial)
    (isQueryBounded_execute program Q b k _ t _)

theorem localStep_steps {instruction : Instruction} (coins : List Bool) (c : Configuration)
    (h₁ : instruction ≠ .halt) (h₂ : ∀ i a o, instruction ≠ .query i a o)
    (h₃ : ∀ p r x y z w, instruction ≠ .evaluate p r x y z w) :
    (localStep instruction coins c).steps = c.steps + 1 := by
  cases instruction with
  | halt => exact absurd rfl h₁
  | query i a o => exact absurd rfl (h₂ i a o)
  | evaluate p r x y z w => exact absurd rfl (h₃ p r x y z w)
  | bank region idx => dsimp only [localStep]; split <;> rfl
  | writeBank region idx a src => dsimp only [localStep, putBank]; split <;> rfl
  | writeBankWord region idx a src => dsimp only [localStep, putBank]; split <;> rfl
  | _ => rfl

-- A successful run uses exactly its step count as fuel: it succeeds with any fuel at least the
-- number of steps it takes, and takes at most the fuel it is given.
theorem run_execute_steps {b k : ℕ} :
    ∀ (fuel : ℕ) (program : Program) (Q : ℕ) (O : Fin Q × Bits b → Bits k)
      (coins : List Bool) (c c' : Configuration),
      (execute program Q b k coins fuel c).run O = some c' →
      c.steps ≤ c'.steps ∧ c'.steps ≤ c.steps + fuel ∧
      ∀ fuel', c'.steps ≤ c.steps + fuel' →
        (execute program Q b k coins fuel' c).run O = some c' := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro program Q O coins c c' h
  rw [execute] at h
  split at h
  · rename_i hhalt
    simp only [OracleComp.run, Option.some.injEq] at h
    subst h
    refine ⟨le_rfl, by omega, fun fuel' _ => ?_⟩
    rw [execute]
    simp only [hhalt]
    rfl
  · rename_i instruction hnot
    split at h
    · simp [OracleComp.run] at h
    · rename_i f
      split at h
      · rename_i index inA outA hinst
        split at h
        · rename_i hidx
          simp only [OracleComp.run] at h
          obtain ⟨h1, h2, h3⟩ := ih f (by omega) _ _ _ _ _ _ h
          dsimp only at h1 h2
          refine ⟨by omega, by omega, fun fuel' hf => ?_⟩
          obtain ⟨g, rfl⟩ : ∃ g, fuel' = g + 1 := ⟨fuel' - 1, by omega⟩
          rw [execute]
          simp only [hinst, hidx, ↓reduceDIte, OracleComp.run]
          exact h3 g (by dsimp only; omega)
        · simp [OracleComp.run] at h
      · rename_i callee kR kI kA iA oA hinst
        dsimp only at h
        split at h
        · rename_i htc
          split at h
          · simp [OracleComp.run] at h
          · rename_i ev hev
            obtain ⟨e1, e2, e3⟩ := ih _ (by omega) _ _ _ _ _ _ hev
            obtain ⟨h1, h2, h3⟩ := ih _ (by omega) _ _ _ _ _ _ h
            simp only [initial] at e1 e2
            dsimp only at h1 h2
            refine ⟨by omega, by omega, fun fuel' hf => ?_⟩
            obtain ⟨g, rfl⟩ : ∃ g, fuel' = g + 1 := ⟨fuel' - 1, by omega⟩
            rw [execute]
            simp only [hinst]
            rw [ite_eq_left (by omega)]
            rw [e3 (g + 1 - (1 + b + 2 * k)) (by simp only [initial]; omega)]
            exact h3 _ (by dsimp only; omega)
        · simp [OracleComp.run] at h
      · rename_i hq he
        have hs := localStep_steps (c := c) coins hnot (fun i a o hh => hq i a o hh)
          (fun p r x y z w hh => he p r x y z w hh)
        obtain ⟨h1, h2, h3⟩ := ih f (by omega) _ _ _ _ _ _ h
        refine ⟨by omega, by omega, fun fuel' hf => ?_⟩
        obtain ⟨g, rfl⟩ : ∃ g, fuel' = g + 1 := ⟨fuel' - 1, by omega⟩
        rw [execute]
        split
        · rename_i hh
          exact absurd hh hnot
        · split
          · rename_i hh
            omega
          · rename_i n hn
            obtain rfl : n = g := by omega
            split
            · rename_i hh
              exact absurd hh (hq _ _ _)
            · rename_i hh
              exact absurd hh (he _ _ _ _ _ _)
            · exact h3 n (by omega)

theorem localStep_coinPosition {instruction : Instruction} (coins : List Bool)
    (c : Configuration) :
    (localStep instruction coins c).coinPosition =
      c.coinPosition + (match instruction with | .coin _ => 1 | _ => 0) := by
  cases instruction with
  | bank region idx => dsimp only [localStep]; split <;> rfl
  | writeBank region idx a src => dsimp only [localStep, putBank]; split <;> rfl
  | writeBankWord region idx a src => dsimp only [localStep, putBank]; split <;> rfl
  | _ => rfl

-- An instruction other than a coin read does not look at the coin tape or its position.
theorem localStep_shift {instruction : Instruction} (coins coins' : List Bool)
    (c : Configuration) (pos : ℕ) (h : ∀ d, instruction ≠ .coin d) :
    localStep instruction coins' { c with coinPosition := pos } =
      { localStep instruction coins c with coinPosition := pos } := by
  cases instruction with
  | coin d => exact absurd rfl (h d)
  | bank region idx => dsimp only [localStep]; split <;> rfl
  | writeBank region idx a src => dsimp only [localStep, putBank, getBank]; split <;> rfl
  | writeBankWord region idx a src => dsimp only [localStep, putBank, getBank]; split <;> rfl
  | _ => rfl

-- The coin position never decreases, and a run that reads no coin runs the same way on any
-- coin tape from any position.
theorem run_execute_coinFree {b k : ℕ} :
    ∀ (fuel : ℕ) (program : Program) (Q : ℕ) (O : Fin Q × Bits b → Bits k)
      (coins : List Bool) (c c' : Configuration),
      (execute program Q b k coins fuel c).run O = some c' →
      c.coinPosition ≤ c'.coinPosition ∧
      (c'.coinPosition = c.coinPosition → ∀ (coins' : List Bool) (pos : ℕ),
        (execute program Q b k coins' fuel { c with coinPosition := pos }).run O =
          some { c' with coinPosition := pos }) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro program Q O coins c c' h
  rw [execute] at h
  split at h
  · rename_i hhalt
    simp only [OracleComp.run, Option.some.injEq] at h
    subst h
    refine ⟨le_rfl, fun _ coins' pos => ?_⟩
    rw [execute]
    simp only [hhalt]
    rfl
  · rename_i instruction hnot
    split at h
    · simp [OracleComp.run] at h
    · rename_i f
      split at h
      · rename_i index inA outA hinst
        split at h
        · rename_i hidx
          simp only [OracleComp.run] at h
          obtain ⟨h1, h2⟩ := ih f (by omega) _ _ _ _ _ _ h
          dsimp only at h1 h2
          refine ⟨h1, fun heq coins' pos => ?_⟩
          rw [execute]
          simp only [hinst, hidx, ↓reduceDIte, OracleComp.run]
          exact h2 heq coins' pos
        · simp [OracleComp.run] at h
      · rename_i callee kR kI kA iA oA hinst
        dsimp only at h
        split at h
        · rename_i htc
          split at h
          · simp [OracleComp.run] at h
          · rename_i ev hev
            obtain ⟨e1, e2⟩ := ih _ (by omega) _ _ _ _ _ _ hev
            obtain ⟨h1, h2⟩ := ih _ (by omega) _ _ _ _ _ _ h
            simp only [initial] at e1 e2
            dsimp only at h1 h2
            refine ⟨by omega, fun heq coins' pos => ?_⟩
            have hev' := e2 (by omega) coins' pos
            rw [execute]
            simp only [hinst]
            rw [ite_eq_left htc]
            split
            · rename_i hnone
              exact absurd (hev'.symm.trans hnone) (by simp)
            · rename_i ev2 hsome
              have hev2 : ev2 = { ev with coinPosition := pos } := by
                have := hev'.symm.trans hsome
                simpa using this.symm
              subst hev2
              exact h2 (by omega) coins' pos
        · simp [OracleComp.run] at h
      · rename_i hq he
        obtain ⟨h1, h2⟩ := ih f (by omega) _ _ _ _ _ _ h
        have hc := localStep_coinPosition (instruction := List.getD program c.pc .halt) coins c
        refine ⟨by omega, fun heq coins' pos => ?_⟩
        have hnc : ∀ d, List.getD program c.pc .halt ≠ .coin d := by
          intro d hd
          simp only [hd] at hc h1
          omega
        rw [execute]
        split
        · rename_i hh
          exact absurd hh hnot
        · split
          · rename_i hh
            omega
          · rename_i n hn
            obtain rfl : n = f := by omega
            split
            · rename_i hh
              exact absurd hh (hq _ _ _)
            · rename_i hh
              exact absurd hh (he _ _ _ _ _ _)
            · rw [localStep_shift coins coins' c pos hnc]
              exact h2 (by omega) coins' pos

-- The evaluator of `F`, run from any coin position on any tape with any fuel above its step
-- count, returns the configuration of its coin-free run.
theorem evaluatesWithin_run {evaluator : Program} {n b k T : ℕ} {F : Bits k → Bits b → Bits k}
    (h : EvaluatesWithin evaluator n b k T F) (key : Bits k) (input : Bits b) :
    ∃ c : Configuration, c.steps ≤ T ∧ readBlock c.memory 0 k = F key input ∧
      ∀ (coins : List Bool) (pos fuel : ℕ), c.steps ≤ fuel →
        (execute evaluator 0 b k coins fuel
          { initial n 0 b k (writeBlock (writeBlock (fun _ => false) 0 key) k input) with
            coinPosition := pos }).run (fun query => Fin.elim0 query.1) =
          some { c with coinPosition := pos } := by
  obtain ⟨c, hrun, hpos, hval⟩ := h key input
  obtain ⟨-, hsteps, -⟩ := run_execute_steps _ _ _ _ _ _ _ hrun
  obtain ⟨-, hshift⟩ := run_execute_coinFree _ _ _ _ _ _ _ hrun
  refine ⟨c, by simpa [initial] using hsteps, hval, fun coins pos fuel hf => ?_⟩
  have h₁ := hshift (by simpa [initial] using hpos) coins pos
  obtain ⟨-, -, h₂⟩ := run_execute_steps _ _ _ _ _ _ _ h₁
  exact h₂ fuel (by simpa [initial] using hf)

-- Prefixing the coin tape and shifting the coin position by its length changes nothing else.
theorem localStep_offset (ins : Instruction) (pre coins : List Bool) (c : Configuration) :
    localStep ins (pre ++ coins) { c with coinPosition := pre.length + c.coinPosition } =
      { localStep ins coins c with
        coinPosition := pre.length + (localStep ins coins c).coinPosition } := by
  by_cases h : ∃ d, ins = .coin d
  · obtain ⟨d, rfl⟩ := h
    simp only [localStep, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    rfl
  · push Not at h
    rw [localStep_shift coins (pre ++ coins) c _ h]
    have hc : (localStep ins coins c).coinPosition = c.coinPosition := by
      cases ins with
      | coin d => exact absurd rfl (h d)
      | bank region idx => dsimp only [localStep]; split <;> rfl
      | writeBank region idx a src => dsimp only [localStep, putBank]; split <;> rfl
      | writeBankWord region idx a src => dsimp only [localStep, putBank]; split <;> rfl
      | _ => rfl
    rw [hc]

theorem run_execute_offset {b k : ℕ} (pre : List Bool) :
    ∀ (fuel : ℕ) (program : Program) (Q : ℕ) (O : Fin Q × Bits b → Bits k)
      (coins : List Bool) (c c' : Configuration),
      (execute program Q b k coins fuel c).run O = some c' →
      (execute program Q b k (pre ++ coins) fuel
          { c with coinPosition := pre.length + c.coinPosition }).run O =
        some { c' with coinPosition := pre.length + c'.coinPosition } := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro program Q O coins c c' h
  rw [execute] at h
  split at h
  · rename_i hhalt
    simp only [OracleComp.run, Option.some.injEq] at h
    subst h
    rw [execute]
    simp only [hhalt]
    rfl
  · rename_i instruction hnot
    split at h
    · simp [OracleComp.run] at h
    · rename_i f
      split at h
      · rename_i index inA outA hinst
        split at h
        · rename_i hidx
          simp only [OracleComp.run] at h
          have h2 := ih f (by omega) _ _ _ _ _ _ h
          rw [execute]
          simp only [hinst, hidx, ↓reduceDIte, OracleComp.run]
          exact h2
        · simp [OracleComp.run] at h
      · rename_i callee kR kI kA iA oA hinst
        dsimp only at h
        split at h
        · rename_i htc
          split at h
          · simp [OracleComp.run] at h
          · rename_i ev hev
            have e2 := ih _ (by omega) _ _ _ _ _ _ hev
            have h2 := ih _ (by omega) _ _ _ _ _ _ h
            rw [execute]
            simp only [hinst]
            rw [ite_eq_left htc]
            split
            · rename_i hnone
              exact absurd (e2.symm.trans hnone) (by simp)
            · rename_i ev2 hsome
              have hev2 : ev2 = { ev with coinPosition := pre.length + ev.coinPosition } := by
                have := e2.symm.trans hsome
                simpa using this.symm
              subst hev2
              exact h2
        · simp [OracleComp.run] at h
      · rename_i hq he
        have h2 := ih f (by omega) _ _ _ _ _ _ h
        rw [execute]
        split
        · rename_i hh
          exact absurd hh hnot
        · split
          · rename_i hh
            omega
          · rename_i n hn
            obtain rfl : n = f := by omega
            split
            · rename_i hh
              exact absurd hh (hq _ _ _)
            · rename_i hh
              exact absurd hh (he _ _ _ _ _ _)
            · rw [localStep_offset]
              exact h2

/-! ### Straight-line code -/

-- Instructions executed by `localStep`, and those among them that advance the counter by one.
def IsLocal : Instruction → Prop
  | .halt | .query _ _ _ | .evaluate _ _ _ _ _ _ => False
  | _ => True

def Straight : Instruction → Prop
  | .halt | .branch _ _ _ | .query _ _ _ | .evaluate _ _ _ _ _ _ => False
  | _ => True

theorem Straight.isLocal {ins : Instruction} (h : Straight ins) : IsLocal ins := by
  cases ins <;> simp_all [Straight, IsLocal]

theorem localStep_pc {ins : Instruction} (h : Straight ins) (coins : List Bool)
    (c : Configuration) : (localStep ins coins c).pc = c.pc + 1 := by
  cases ins with
  | halt | branch | query | evaluate => exact h.elim
  | bank region idx => dsimp only [localStep]; split <;> rfl
  | writeBank region idx a src => dsimp only [localStep, putBank]; split <;> rfl
  | writeBankWord region idx a src => dsimp only [localStep, putBank]; split <;> rfl
  | _ => rfl

theorem execute_local {program : Program} {Q b k : ℕ} {coins : List Bool} {f : ℕ}
    {c : Configuration} {ins : Instruction} (h : program.getD c.pc .halt = ins)
    (hl : IsLocal ins) :
    execute program Q b k coins (f + 1) c =
      execute program Q b k coins f (localStep ins coins c) := by
  subst h
  rw [execute]
  split
  · rename_i hh
    rw [hh] at hl
    exact hl.elim
  · split
    · rename_i hh
      omega
    · rename_i n hn
      obtain rfl : n = f := by omega
      split
      · rename_i hh
        rw [hh] at hl
        exact hl.elim
      · rename_i hh
        rw [hh] at hl
        exact hl.elim
      · rfl

theorem execute_branch {program : Program} {Q b k : ℕ} {coins : List Bool} {f : ℕ}
    {c : Configuration} {reg z nz : ℕ} (h : program.getD c.pc .halt = .branch reg z nz) :
    execute program Q b k coins (f + 1) c = execute program Q b k coins f
      { c with pc := if c.registers reg = 0 then z else nz, steps := c.steps + 1 } :=
  execute_local h trivial

-- Run a list of straight-line instructions.
def runLocal (coins : List Bool) : List Instruction → Configuration → Configuration
  | [], c => c
  | ins :: rest, c => runLocal coins rest (localStep ins coins c)

theorem execute_block {program : Program} {Q b k : ℕ} {coins : List Bool} :
    ∀ (block : List Instruction) (f : ℕ) (c : Configuration),
      (∀ j (hj : j < block.length), program.getD (c.pc + j) .halt = block[j]) →
      (∀ ins ∈ block, Straight ins) →
      execute program Q b k coins (f + block.length) c =
        execute program Q b k coins f (runLocal coins block c)
  | [], f, c, _, _ => rfl
  | ins :: rest, f, c, hfetch, hs => by
    have h0 := hfetch 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have hins : Straight ins := hs ins (by simp)
    rw [show f + (ins :: rest).length = (f + rest.length) + 1 by
        simp only [List.length_cons]; omega,
      execute_local h0 hins.isLocal]
    refine execute_block rest f _ (fun j hj => ?_) (fun x hx => hs x (by simp [hx]))
    rw [localStep_pc hins]
    have := hfetch (j + 1) (by simp only [List.length_cons]; omega)
    simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getElem_cons_succ] using this

theorem runLocal_append (coins : List Bool) :
    ∀ (l₁ l₂ : List Instruction) (c : Configuration),
      runLocal coins (l₁ ++ l₂) c = runLocal coins l₂ (runLocal coins l₁ c)
  | [], _, _ => rfl
  | _ :: l₁, l₂, _ => runLocal_append coins l₁ l₂ _

/-! ### Advantages -/

theorem prfAdvantage_congr_equiv {K X Y S₁ S₂ : Type*} [Fintype K] [Nonempty K] [Fintype X]
    [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype S₁] [Nonempty S₁] [Fintype S₂]
    [Nonempty S₂] (F : K → X → Y) (e : S₁ ≃ S₂) {D₁ : S₁ → OracleComp X Y Bool}
    {D₂ : S₂ → OracleComp X Y Bool} (h : ∀ s O, (D₁ s).run O = (D₂ (e s)).run O) :
    prfAdvantage F D₁ = prfAdvantage F D₂ := by
  have hreal : prfReal F D₁ = prfReal F D₂ := by
    rw [prfReal, prfReal, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv
      ((Equiv.refl K).prodCongr e), PMF.map_comp]
    congr 1
    funext ω
    simp [h]
  have hrand : prfRand D₁ = prfRand D₂ := by
    rw [prfRand, prfRand, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv
      ((Equiv.refl (X → Y)).prodCongr e), PMF.map_comp]
    congr 1
    funext ω
    simp [h]
  rw [prfAdvantage, prfAdvantage, hreal, hrand]

theorem le_bestSingleAdvantage {n b k q t r : ℕ} {F : Bits k → Bits b → Bits k} {p : Program}
    (h₁ : RunsWithin p n 1 b k r t) (h₂ : QueryBounded p n 1 b k r t q) :
    prfAdvantage F (fun coins => singleTree (denote p n 1 b k r t coins)) ≤
      bestSingleAdvantage n b k q t F := by
  refine le_csSup ⟨1, ?_⟩ ⟨p, r, h₁, h₂, rfl⟩
  rintro _ ⟨p', r', -, -, rfl⟩
  exact advantage_le_one _ _

-- With a single possible output, the two worlds of the PRF experiment coincide.
theorem prfAdvantage_eq_zero_of_subsingleton {K X Y S : Type*} [Fintype K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Subsingleton Y] [Fintype S]
    [Nonempty S] (F : K → X → Y) (D : S → OracleComp X Y Bool) : prfAdvantage F D = 0 := by
  obtain ⟨g⟩ : Nonempty (X → Y) := inferInstance
  have hreal : prfReal F D = (Cslib.Probability.PMF.uniformOfFintype S).map
      fun s => (D s).run g := by
    rw [prfReal, uniformOfFintype_map_prod]
    simp only [Subsingleton.elim _ g, PMF.bind_const]
  have hrand : prfRand D = (Cslib.Probability.PMF.uniformOfFintype S).map
      fun s => (D s).run g := by
    rw [prfRand, uniformOfFintype_map_prod]
    simp only [Subsingleton.elim _ g, PMF.bind_const]
  rw [prfAdvantage, hreal, hrand, sub_self, abs_zero]

/-! ### Planted runs -/

theorem run_singleTree {b k : ℕ} (O : Bits b → Bits k) :
    ∀ c : OracleComp (Fin 1 × Bits b) (Bits k) Bool,
      (singleTree c).run O = c.run (fun p => O p.2)
  | .pure _ => rfl
  | .liftBind p k => run_singleTree O (k (O p.2))

section Plant

open Cslib.Crypto.Framework.LazySampling

variable {K X Y : Type*} [DecidableEq X] {Q : ℕ}

-- The run of an oracle computation with `Q` positions against the oracles that
-- `multiKeyPlant` simulates, with its own oracle `O`: the output, the counter and the table.
def plantRun (F : K → X → Y) (i : ℕ) (ks : Fin Q → K) {t : ℕ} (tape : Fin t → Y) (O : X → Y)
    {α : Type*} :
    ℕ → Table (Fin Q × X) Y → OracleComp (Fin Q × X) Y α →
      Option (α × ℕ × Table (Fin Q × X) Y)
  | n, T, .pure a => some (a, n, T)
  | n, T, .liftBind p k =>
    if (p.1 : ℕ) < i then
      match T p with
      | some y => plantRun F i ks tape O (n + 1) T (k y)
      | none =>
        if h : n < t then
          plantRun F i ks tape O (n + 1) (Function.update T p (some (tape ⟨n, h⟩)))
            (k (tape ⟨n, h⟩))
        else none
    else if (p.1 : ℕ) = i then plantRun F i ks tape O n T (k (O p.2))
    else plantRun F i ks tape O n T (k (F (ks p.1) p.2))

theorem run_multiKeyPlant_bind (F : K → X → Y) (i : ℕ) (ks : Fin Q → K) {t : ℕ}
    (tape : Fin t → Y) (O : X → Y) {α : Type*} (g : α → OracleComp (Fin Q × X) Y Bool) :
    ∀ (c : OracleComp (Fin Q × X) Y α) (n : ℕ) (T : Table (Fin Q × X) Y),
      (multiKeyPlant F i ks tape n T (PFunctor.FreeM.bind c g)).run O =
        match plantRun F i ks tape O n T c with
        | some (a, n', T') => (multiKeyPlant F i ks tape n' T' (g a)).run O
        | none => false
  | .pure a, n, T => rfl
  | .liftBind p k, n, T => by
    change (multiKeyPlant F i ks tape n T (.liftBind p fun y => PFunctor.FreeM.bind (k y) g)).run O
      = _
    by_cases hlt : (p.1 : ℕ) < i
    · cases hT : T p with
      | some y =>
        simp only [multiKeyPlant, plantRun, hlt, ↓reduceIte, hT]
        exact run_multiKeyPlant_bind F i ks tape O g (k y) (n + 1) T
      | none =>
        by_cases hn : n < t
        · simp only [multiKeyPlant, plantRun, hlt, ↓reduceIte, hT, hn, ↓reduceDIte]
          exact run_multiKeyPlant_bind F i ks tape O g _ (n + 1) _
        · simp only [multiKeyPlant, plantRun, hlt, ↓reduceIte, hT, hn, ↓reduceDIte]
          rfl
    · by_cases heq : (p.1 : ℕ) = i
      · simp only [multiKeyPlant, plantRun, heq, lt_self_iff_false, ↓reduceIte]
        exact run_multiKeyPlant_bind F i ks tape O g (k (O p.2)) n T
      · simp only [multiKeyPlant, plantRun, hlt, heq, ↓reduceIte]
        exact run_multiKeyPlant_bind F i ks tape O g _ n T

-- A planted run answers as one oracle does: the simulated oracle with some function at the
-- positions below `i` that agrees with the table.
theorem plantRun_consistent [Nonempty Y] (F : K → X → Y) (i : ℕ) (ks : Fin Q → K) {t : ℕ}
    (tape : Fin t → Y) (O : X → Y) {α : Type*} :
    ∀ (c : OracleComp (Fin Q × X) Y α) (n : ℕ) (T : Table (Fin Q × X) Y) (a : α) (n' : ℕ)
      (T' : Table (Fin Q × X) Y),
      plantRun F i ks tape O n T c = some (a, n', T') →
      ∃ W : Fin Q × X → Y, Consistent T W ∧ c.run (multiKeyPlantOracle F i O ks W) = a
  | .pure a, n, T, a', n', T', h => by
    simp only [plantRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    classical
    exact ⟨fun p => (T p).getD (Classical.arbitrary _), fun x y hx => by simp [hx], rfl⟩
  | .liftBind p k, n, T, a, n', T', h => by
    by_cases hlt : (p.1 : ℕ) < i
    · cases hT : T p with
      | some y =>
        simp only [plantRun, hlt, ↓reduceIte, hT] at h
        obtain ⟨W, hW, hrun⟩ := plantRun_consistent F i ks tape O (k y) _ _ _ _ _ h
        refine ⟨W, hW, ?_⟩
        have hp : multiKeyPlantOracle F i O ks W p = y := by
          simp only [multiKeyPlantOracle, hlt, ↓reduceIte]
          exact hW p y hT
        change OracleComp.run (multiKeyPlantOracle F i O ks W)
          (k (multiKeyPlantOracle F i O ks W p)) = a
        rw [hp]
        exact hrun
      | none =>
        by_cases hn : n < t
        · simp only [plantRun, hlt, ↓reduceIte, hT, hn, ↓reduceDIte] at h
          obtain ⟨W, hW, hrun⟩ := plantRun_consistent F i ks tape O _ _ _ _ _ _ h
          refine ⟨W, fun x y hx => hW x y ?_, ?_⟩
          · rw [Function.update_of_ne]
            · exact hx
            · rintro rfl
              rw [hT] at hx
              cases hx
          · have hp : multiKeyPlantOracle F i O ks W p = tape ⟨n, hn⟩ := by
              simp only [multiKeyPlantOracle, hlt, ↓reduceIte]
              exact hW p _ (by simp)
            change OracleComp.run (multiKeyPlantOracle F i O ks W)
              (k (multiKeyPlantOracle F i O ks W p)) = a
            rw [hp]
            exact hrun
        · simp only [plantRun, hlt, ↓reduceIte, hT, hn, ↓reduceDIte, reduceCtorEq] at h
    · by_cases heq : (p.1 : ℕ) = i
      · simp only [plantRun, heq, lt_self_iff_false, ↓reduceIte] at h
        obtain ⟨W, hW, hrun⟩ := plantRun_consistent F i ks tape O _ _ _ _ _ _ h
        refine ⟨W, hW, ?_⟩
        have hp : multiKeyPlantOracle F i O ks W p = O p.2 := by
          simp only [multiKeyPlantOracle, heq, lt_self_iff_false, ↓reduceIte]
        change OracleComp.run (multiKeyPlantOracle F i O ks W)
          (k (multiKeyPlantOracle F i O ks W p)) = a
        rw [hp]
        exact hrun
      · simp only [plantRun, hlt, heq, ↓reduceIte] at h
        obtain ⟨W, hW, hrun⟩ := plantRun_consistent F i ks tape O _ _ _ _ _ _ h
        refine ⟨W, hW, ?_⟩
        have hp : multiKeyPlantOracle F i O ks W p = F (ks p.1) p.2 := by
          simp only [multiKeyPlantOracle, hlt, heq, ↓reduceIte]
        change OracleComp.run (multiKeyPlantOracle F i O ks W)
          (k (multiKeyPlantOracle F i O ks W p)) = a
        rw [hp]
        exact hrun

-- A planted run of a computation making at most `m` queries never exhausts a tape with at
-- least `m` entries left.
theorem plantRun_ne_none (F : K → X → Y) (i : ℕ) (ks : Fin Q → K) {t : ℕ}
    (tape : Fin t → Y) (O : X → Y) {α : Type*} :
    ∀ {m : ℕ} (c : OracleComp (Fin Q × X) Y α) (n : ℕ) (T : Table (Fin Q × X) Y),
      FreeM.IsQueryBounded m c → n + m ≤ t → plantRun F i ks tape O n T c ≠ none
  | _, .pure a, n, T, _, _ => by simp [plantRun]
  | 0, .liftBind _ _, _, _, hc, _ => hc.elim
  | m + 1, .liftBind p k, n, T, hc, hnt => by
    by_cases hlt : (p.1 : ℕ) < i
    · cases hT : T p with
      | some y =>
        simp only [plantRun, hlt, ↓reduceIte, hT]
        exact plantRun_ne_none F i ks tape O (k y) (n + 1) T (hc y) (by omega)
      | none =>
        have hn : n < t := by omega
        simp only [plantRun, hlt, ↓reduceIte, hT, hn, ↓reduceDIte]
        exact plantRun_ne_none F i ks tape O _ (n + 1) _ (hc _) (by omega)
    · by_cases heq : (p.1 : ℕ) = i
      · simp only [plantRun, heq, lt_self_iff_false, ↓reduceIte]
        exact plantRun_ne_none F i ks tape O _ n T (hc _) (by omega)
      · simp only [plantRun, hlt, heq, ↓reduceIte]
        exact plantRun_ne_none F i ks tape O _ n T (hc _) (by omega)

end Plant

/-! ### The reduction program -/

-- One more than the sum of the register names an instruction uses.
def regBoundOf : Instruction → ℕ
  | .halt => 0
  | .set d _ | .succ d | .pred d | .coin d => d + 1
  | .add d s | .copy d s | .read d s | .write d s | .readWord d s | .writeWord d s => d + s + 1
  | .less d l r => d + l + r + 1
  | .branch r _ _ => r + 1
  | .bank _ i => i + 1
  | .readBank d _ i a | .writeBank _ i a d | .readBankWord d _ i a | .writeBankWord _ i a d =>
      d + i + a + 1
  | .evaluate _ _ i ka ia oa => i + ka + ia + oa + 1
  | .query i ia oa => i + ia + oa + 1

-- One more than the region an instruction names, if any.
def regionBoundOf : Instruction → ℕ
  | .bank r _ | .readBank _ r _ _ | .writeBank r _ _ _ | .readBankWord _ r _ _
  | .writeBankWord r _ _ _ | .evaluate _ r _ _ _ _ => r + 1
  | _ => 0

-- The first register and the first bank region the adversary never names.
def regBase (A : Program) : ℕ := 4 + (A.map regBoundOf).sum

def regionBase (A : Program) : ℕ := 1 + (A.map regionBoundOf).sum

/- Registers of the reduction, from `ρ = regBase A`: `ρ` is always zero, `ρ + 1` scratch,
`ρ + 2` bank index, `ρ + 3` offset, `ρ + 4` query count, `ρ + 5` query budget, `ρ + 6` planted
position, `ρ + 7` input value, `ρ + 8` table entry, `ρ + 9` address, `ρ + 10` count of queries
below the planted position, `ρ + 11` answer index, `ρ + 12` input width, `ρ + 13` key width,
`ρ + 14` draw length. Regions, from `γ = regionBase A`: `γ` keys,
`γ + 1` presampled answers, `γ + 2` tables. -/

-- Read `k` coins into bank `(region, j)`.
def sampleBlock (ρ region j k : ℕ) : Program :=
  (List.range k).flatMap fun l =>
    [.coin (ρ + 1), .set (ρ + 2) j, .set (ρ + 3) l, .writeBank region (ρ + 2) (ρ + 3) (ρ + 1)]

def setupCode (ρ γ Q k q i : ℕ) : Program :=
  [.set 3 Q, .set (ρ + 5) q, .set (ρ + 6) i, .copy (ρ + 12) 1, .copy (ρ + 13) 2] ++
    ((List.range Q).flatMap fun j => sampleBlock ρ γ j k) ++
    ((List.range q).flatMap fun e => sampleBlock ρ (γ + 1) e k)

-- Accumulate the value of the `b` input bits in register `ρ + 7`.
def valueBlock (ρ ia p : ℕ) : Program :=
  [.set (ρ + 3) 0, .copy (ρ + 9) ia, .less (ρ + 1) (ρ + 3) (ρ + 12),
    .branch (ρ + 1) (p + 10) (p + 4), .read (ρ + 1) (ρ + 9), .add (ρ + 7) (ρ + 7),
    .add (ρ + 7) (ρ + 1), .succ (ρ + 3), .succ (ρ + 9), .branch ρ (p + 2) (p + 2)]

-- Copy one answer, with its length held in register `ρ + 13`.
def copyBlock (ρ γ oa p : ℕ) : Program :=
  [.set (ρ + 3) 0, .copy (ρ + 9) oa, .less (ρ + 1) (ρ + 3) (ρ + 13),
    .branch (ρ + 1) (p + 9) (p + 4), .readBank (ρ + 1) (γ + 1) (ρ + 11) (ρ + 3),
    .write (ρ + 9) (ρ + 1), .succ (ρ + 3), .succ (ρ + 9), .branch ρ (p + 2) (p + 2)]

def handlerLength : ℕ := 42

def overhead (b k T : ℕ) : ℕ := 32 + 8 * b + 7 * k + (1 + b + 2 * k) + T

-- The code answering the query `query idx inA outA`, placed at `h`, returning to `ret` and
-- halting at `hs` once the query budget is exceeded.
def handlerCode (ρ γ : ℕ) (evaluator : Program) (idx inA outA h ret hs : ℕ) : Program :=
  let m := h + 22
  [.succ (ρ + 4), .less (ρ + 1) (ρ + 5) (ρ + 4), .branch (ρ + 1) (h + 3) hs,
    .less (ρ + 1) idx (ρ + 6), .branch (ρ + 1) (h + 5) (h + 11),
    .less (ρ + 1) (ρ + 6) idx, .branch (ρ + 1) (h + 7) (h + 9),
    .query ρ inA outA, .branch ρ ret ret,
    .evaluate evaluator γ idx ρ inA outA, .branch ρ ret ret,
    .set (ρ + 7) 0] ++
  valueBlock ρ inA (h + 12) ++
  [.readBankWord (ρ + 8) (γ + 2) idx (ρ + 7), .branch (ρ + 8) (m + 2) (m + 7),
    .copy (ρ + 11) (ρ + 10), .copy (ρ + 8) (ρ + 10), .succ (ρ + 8),
    .writeBankWord (γ + 2) idx (ρ + 7) (ρ + 8), .branch ρ (m + 9) (m + 9),
    .copy (ρ + 11) (ρ + 8), .pred (ρ + 11)] ++
  copyBlock ρ γ outA (m + 9) ++
  [.succ (ρ + 10), .branch ρ ret ret]

def relocate (S L ρ : ℕ) (H : ℕ → ℕ) (p : ℕ) : Instruction → Instruction
  | .branch r z nz =>
      .branch r (if z < L then S + z else S + L) (if nz < L then S + nz else S + L)
  | .query _ _ _ => .branch ρ (H p) (H p)
  | ins => ins

def handlerAt (ρ γ : ℕ) (evaluator : Program) (S L : ℕ) (H : ℕ → ℕ) (p : ℕ) :
    Instruction → Program
  | .query idx inA outA => handlerCode ρ γ evaluator idx inA outA (H p) (S + p + 1) (S + L)
  | _ => List.replicate handlerLength .halt

def setupLength (Q k q : ℕ) : ℕ := 5 + 4 * Q * k + 4 * q * k

-- The reduction planting its oracle at position `i`: setup, relocated adversary, halt, and one
-- handler slot per adversary instruction.
def assemble (A evaluator start : Program) : Program :=
  start ++
    A.mapIdx (fun p ins => relocate start.length A.length (regBase A)
      (fun p => start.length + A.length + 1 + p * handlerLength) p ins) ++ [.halt] ++
    (List.range A.length).flatMap fun p =>
      handlerAt (regBase A) (regionBase A) evaluator start.length A.length
        (fun p => start.length + A.length + 1 + p * handlerLength) p (A.getD p .halt)

def plantProgram (A evaluator : Program) (Q k q i : ℕ) : Program :=
  assemble A evaluator (setupCode (regBase A) (regionBase A) Q k q i)

-- The coin tape of the reduction: keys, then presampled answers, then the adversary's coins.
def coinSplit (Q k q r : ℕ) :
    Bits (Q * k + q * k + r) ≃ (Fin Q → Bits k) × Bits r × (Fin q → Bits k) :=
  let split (m n : ℕ) : Bits (m + n) ≃ Bits m × Bits n :=
    (finSumFinEquiv.arrowCongr (Equiv.refl Bool)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let blocks (m : ℕ) : Bits (m * k) ≃ (Fin m → Bits k) :=
    (finProdFinEquiv.arrowCongr (Equiv.refl Bool)).symm.trans (Equiv.curry _ _ _)
  ((split _ _).trans
      (((split _ _).trans ((blocks Q).prodCongr (blocks q))).prodCongr (Equiv.refl _))).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)))

theorem length_flatMap_range {α : Type*} (g : ℕ → List α) (m : ℕ)
    (hg : ∀ j, (g j).length = m) : ∀ L, ((List.range L).flatMap g).length = L * m
  | 0 => by simp
  | L + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_range g m hg L]
    simp [hg, Nat.succ_mul]

theorem getElem?_flatMap_range {α : Type*} (g : ℕ → List α) (m : ℕ)
    (hg : ∀ j, (g j).length = m) :
    ∀ (L p o : ℕ), p < L → o < m → ((List.range L).flatMap g)[p * m + o]? = (g p)[o]?
  | 0, p, o, hp, _ => absurd hp (Nat.not_lt_zero _)
  | L + 1, p, o, hp, ho => by
    have hlen := length_flatMap_range g m hg L
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
    · rw [List.getElem?_append_left (by rw [hlen]; nlinarith)]
      exact getElem?_flatMap_range g m hg L p o hp ho
    · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      simp

theorem length_sampleBlock (ρ region j k : ℕ) : (sampleBlock ρ region j k).length = 4 * k := by
  rw [sampleBlock, length_flatMap_range _ 4 (fun _ => rfl)]
  ring

theorem length_setupCode (ρ γ Q k q i : ℕ) :
    (setupCode ρ γ Q k q i).length = setupLength Q k q := by
  simp only [setupCode, setupLength, List.length_append, List.length_cons, List.length_nil,
    length_flatMap_range _ (4 * k) (fun j => length_sampleBlock _ _ _ _)]
  ring

theorem length_handlerAt (ρ γ : ℕ) (evaluator : Program) (S L : ℕ) (H : ℕ → ℕ) (p : ℕ)
    (ins : Instruction) : (handlerAt ρ γ evaluator S L H p ins).length = handlerLength := by
  cases ins <;> simp only [handlerAt, List.length_replicate]
  rfl

section Fetch

variable {A ev start : Program} {Q k q i : ℕ}

theorem assembled_body {p : ℕ} (hp : p < A.length) :
    (assemble A ev start).getD (start.length + p) .halt =
      relocate start.length A.length (regBase A)
        (fun p => start.length + A.length + 1 + p * handlerLength) p A[p] := by
  rw [assemble, List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hp), List.getElem?_mapIdx,
    List.getElem?_eq_getElem hp]
  rfl

theorem assembled_halt : (assemble A ev start).getD (start.length + A.length) .halt = .halt := by
  rw [assemble, List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp)]
  simp

theorem assembled_handler {p o : ℕ} (hp : p < A.length) (ho : o < handlerLength) :
    (assemble A ev start).getD (start.length + A.length + 1 + p * handlerLength + o) .halt =
      (handlerAt (regBase A) (regionBase A) ev start.length A.length
        (fun p => start.length + A.length + 1 + p * handlerLength) p
          (A.getD p .halt)).getD o .halt := by
  rw [assemble, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_mapIdx, List.length_cons, List.length_nil]
  rw [show start.length + A.length + 1 + p * handlerLength + o -
      (start.length + A.length + (0 + 1)) = p * handlerLength + o by omega,
    getElem?_flatMap_range _ _ (fun j => length_handlerAt _ _ _ _ _ _ _ _) _ _ _ hp ho]

theorem plantProgram_getD_setup {j : ℕ} (hj : j < setupLength Q k q) :
    (plantProgram A ev Q k q i).getD j .halt =
      (setupCode (regBase A) (regionBase A) Q k q i).getD j .halt := by
  rw [plantProgram, assemble, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.append_assoc,
    List.append_assoc, List.getElem?_append_left (by rw [length_setupCode]; exact hj)]

end Fetch

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Query accounting -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework

def Mounted (P : Program) (pc : ℕ) (l : Program) : Prop :=
  ∀ j (hj : j < l.length), P.getD (pc + j) .halt = l[j]

namespace Mounted

variable {P l u : Program} {pc : ℕ} {ins : Instruction}

theorem head (h : Mounted P pc (ins :: l)) : P.getD pc .halt = ins := h 0 (by simp)

theorem tail (h : Mounted P pc (ins :: l)) : Mounted P (pc + 1) l := by
  intro j hj
  rw [show pc + 1 + j = pc + (j + 1) by omega, h _ (by simpa), List.getElem_cons_succ]

theorem left (h : Mounted P pc (l ++ u)) : Mounted P pc l := by
  intro j hj
  rw [h _ (by simp; omega), List.getElem_append_left hj]

theorem right (h : Mounted P pc (l ++ u)) : Mounted P (pc + l.length) u := by
  intro j hj
  rw [Nat.add_assoc, h _ (by simpa), List.getElem_append_right (by omega)]
  simp

end Mounted

theorem mounted_handler {A ev start : Program} {p idx ia oa : ℕ} (hp : p < A.length)
    (h : A.getD p .halt = .query idx ia oa) :
    Mounted (assemble A ev start) (start.length + A.length + 1 + p * handlerLength)
      (handlerCode (regBase A) (regionBase A) ev idx ia oa
        (start.length + A.length + 1 + p * handlerLength)
        (start.length + p + 1) (start.length + A.length)) := by
  intro j hj
  rw [assembled_handler hp (show j < handlerLength from hj), h, handlerAt,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

theorem mounted_setup {A ev : Program} {Q k q i : ℕ} :
    Mounted (plantProgram A ev Q k q i) 0 (setupCode (regBase A) (regionBase A) Q k q i) := by
  intro j hj
  rw [Nat.zero_add, plantProgram_getD_setup (by rwa [length_setupCode] at hj),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

theorem bounds_of_mem {ins : Instruction} {A : Program} (h : ins ∈ A) :
    regBoundOf ins ≤ regBase A ∧ regionBoundOf ins ≤ regionBase A := by
  have aux (f : Instruction → ℕ) : f ins ≤ (A.map f).sum := by
    induction A with
    | nil => simp at h
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hh
      · omega
      · exact (ih hh).trans (Nat.le_add_left _ _)
  exact ⟨(aux _).trans (Nat.le_add_left _ _), (aux _).trans (Nat.le_add_left _ _)⟩

-- Registers an instruction could alter, excluding changes internal to a subroutine.
def dest : Instruction → Option ℕ
  | .set d _ | .succ d | .pred d | .add d _ | .copy d _ | .less d _ _ | .read d _
  | .readWord d _ | .coin d | .readBank d _ _ _ | .readBankWord d _ _ _ => some d
  | _ => none

theorem keep_reg {ins : Instruction} {j : ℕ} (h : dest ins ≠ some j) (coins : List Bool)
    (c : Configuration) : (localStep ins coins c).registers j = c.registers j := by
  cases ins <;> simp only [dest, ne_eq, Option.some.injEq] at h
  all_goals first
    | rfl
    | (simp only [localStep, putBank]; split <;> rfl)
    | exact Function.update_of_ne (Ne.symm h) _ _

theorem keep_high {ins : Instruction} {j : ℕ} (h : regBoundOf ins ≤ j) : dest ins ≠ some j := by
  cases ins <;> simp [dest, regBoundOf] at * <;> omega

def Clear (ρ : ℕ) (ins : Instruction) : Prop :=
  Straight ins ∧ dest ins ≠ some (ρ + 4) ∧ dest ins ≠ some (ρ + 5)

structure Monitor where
  P : Program
  b : ℕ
  k : ℕ
  coins : List Bool
  ρ : ℕ
  q : ℕ

-- A handler prepays a query by advancing the counter. `credit` is one only between this
-- advance and the associated query (or return without a query).
def Safe (m : Monitor) (limit pc credit : ℕ) : Prop :=
  ∀ (f : ℕ), f < limit → ∀ c : Configuration, c.pc = pc → c.registers (m.ρ + 5) = m.q →
    FreeM.IsQueryBounded (m.q - c.registers (m.ρ + 4) + credit)
      (execute m.P 1 m.b m.k m.coins f c)

namespace Safe

variable {m : Monitor} {lim pc e : ℕ}

theorem extra (h : Safe m lim pc 0) : Safe m lim pc e := by
  intro f hf c hc hq
  exact (h f hf c hc hq).mono (by omega)

theorem halt (h : m.P.getD pc .halt = .halt) : Safe m lim pc e := by
  intro f hf c hc hq
  rw [execute]
  simp only [hc, h]
  exact FreeM.isQueryBounded_pure _ _

theorem empty (P : Program) (b k : ℕ) (coins : List Bool) (c : Configuration) (q : ℕ) :
    FreeM.IsQueryBounded q (execute P 1 b k coins 0 c) :=
  (isQueryBounded_execute _ _ _ _ _ _ _).mono (Nat.zero_le q)

theorem straight {ins : Instruction} (h : m.P.getD pc .halt = ins) (hs : Clear m.ρ ins)
    (next : Safe m lim (pc + 1) e) : Safe m (lim + 1) pc e := by
  rintro (_ | f) hf c hc hq
  · exact empty _ _ _ _ _ _
  rw [execute_local (hc ▸ h : m.P.getD c.pc .halt = ins) hs.1.isLocal,
    ← keep_reg hs.2.1 m.coins c]
  exact next f (by omega) _ (by rw [localStep_pc hs.1, hc]) (by rw [keep_reg hs.2.2, hq])

theorem lower (h : Safe m (lim + 1) pc e) : Safe m lim pc e :=
  fun f hf => h f (by omega)

theorem branch {r a b : ℕ} (h : m.P.getD pc .halt = .branch r a b)
    (z : Safe m lim a e) (nz : Safe m lim b e) : Safe m (lim + 1) pc e := by
  rintro (_ | f) hf c hc hq
  · exact empty _ _ _ _ _ _
  rw [execute_branch (hc ▸ h : m.P.getD c.pc .halt = .branch r a b)]
  split
  · exact z f (by omega) { c with pc := a, steps := c.steps + 1 } rfl hq
  · exact nz f (by omega) { c with pc := b, steps := c.steps + 1 } rfl hq

theorem jump {r a : ℕ} (h : m.P.getD pc .halt = .branch r a a)
    (z : Safe m lim a e) : Safe m lim pc e := (branch h z z).lower

theorem evaluate {ev : Program} {reg idx ka ia oa : ℕ}
    (h : m.P.getD pc .halt = .evaluate ev reg idx ka ia oa)
    (next : Safe m lim (pc + 1) e) : Safe m (lim + 1) pc e := by
  rintro (_ | f) hf c hc hq
  · exact empty _ _ _ _ _ _
  rw [execute]
  simp only [hc, h]
  split
  · split
    · exact FreeM.isQueryBounded_pure _ _
    · refine (next _ ?_ _ ?_ ?_).mono ?_ <;> first | rfl | exact hq | omega
  · exact FreeM.isQueryBounded_pure _ _

theorem query {idx ia oa : ℕ} (h : m.P.getD pc .halt = .query idx ia oa)
    (next : Safe m lim (pc + 1) 0) : Safe m lim pc 1 := by
  rintro (_ | f) hf c hc hq
  · exact empty _ _ _ _ _ _
  rw [execute]
  simp only [hc, h]
  split
  · apply FreeM.isQueryBounded_liftBind
    intro y
    refine (next _ ?_ _ ?_ ?_).mono ?_ <;> first | rfl | exact hq | omega
  · exact FreeM.isQueryBounded_pure _ _

theorem gate {stop : ℕ} (h0 : m.P.getD pc .halt = .succ (m.ρ + 4))
    (h1 : m.P.getD (pc + 1) .halt = .less (m.ρ + 1) (m.ρ + 5) (m.ρ + 4))
    (h2 : m.P.getD (pc + 2) .halt = .branch (m.ρ + 1) (pc + 3) stop)
    (hstop : m.P.getD stop .halt = .halt) (next : Safe m lim (pc + 3) 1) :
    Safe m lim pc 0 := by
  rintro (_ | _ | _ | f) hf c hc hq
  · exact empty _ _ _ _ _ _
  · rw [execute_local (hc ▸ h0 : m.P.getD c.pc .halt = .succ (m.ρ + 4)) trivial]
    exact empty _ _ _ _ _ _
  · rw [execute_local (hc ▸ h0 : m.P.getD c.pc .halt = .succ (m.ρ + 4)) trivial,
        execute_local (c := localStep _ _ c) (ins := .less (m.ρ + 1) (m.ρ + 5) (m.ρ + 4))
          (by simp only [localStep, hc, h1]) trivial]
    exact empty _ _ _ _ _ _
  rw [execute_local (hc ▸ h0 : m.P.getD c.pc .halt = .succ (m.ρ + 4)) trivial,
      execute_local (c := localStep _ _ c) (ins := .less (m.ρ + 1) (m.ρ + 5) (m.ρ + 4))
        (by simp only [localStep, hc, h1]) trivial,
      execute_branch (reg := m.ρ + 1) (z := pc + 3) (nz := stop)
        (by simp only [localStep, hc]; exact h2)]
  simp only [localStep, Function.update_self,
    Function.update_of_ne (show m.ρ + 5 ≠ m.ρ + 4 by omega), hq]
  by_cases hh : m.q < c.registers (m.ρ + 4) + 1
  · rw [execute]
    simp only [hh, ↓reduceIte, one_ne_zero, hstop]
    exact FreeM.isQueryBounded_pure _ _
  · simp only [hh, ↓reduceIte]
    refine (next f (by omega) _ rfl ?_).mono ?_
    · simp [Function.update_of_ne, hq]
    · simp [Function.update_of_ne]; omega

theorem step {ins : Instruction} (h : m.P.getD pc .halt = ins) (hs : Clear m.ρ ins)
    (next : Safe m lim (pc + 1) e) : Safe m lim pc e := (straight h hs next).lower

theorem fork {r a b : ℕ} (h : m.P.getD pc .halt = .branch r a b)
    (z : Safe m lim a e) (nz : Safe m lim b e) : Safe m lim pc e := (branch h z nz).lower

theorem valueLoop {ia : ℕ} (h : Mounted m.P pc (valueBlock m.ρ ia pc))
    (next : Safe m lim (pc + 10) e) : Safe m lim pc e := by
  apply step h.head (by simp [Clear, dest, Straight])
  apply step h.tail.head (by simp [Clear, dest, Straight])
  induction lim with
  | zero => exact fun _ hf => (Nat.not_lt_zero _ hf).elim
  | succ lim ih =>
    apply straight h.tail.tail.head (by simp [Clear, dest, Straight])
    apply fork h.tail.tail.tail.head next.lower
    apply step h.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
    apply step h.tail.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
    apply step h.tail.tail.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
    apply step h.tail.tail.tail.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
    apply step h.tail.tail.tail.tail.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
    exact jump h.tail.tail.tail.tail.tail.tail.tail.tail.tail.head (ih next.lower)

theorem copyLoop {γ oa : ℕ} (h : Mounted m.P pc (copyBlock m.ρ γ oa pc))
    (next : Safe m lim (pc + 9) e) : Safe m lim pc e := by
  apply step h.head (by simp [Clear, dest, Straight])
  apply step h.tail.head (by simp [Clear, dest, Straight])
  induction lim with
  | zero => exact fun _ hf => (Nat.not_lt_zero _ hf).elim
  | succ lim ih =>
    apply straight h.tail.tail.head (by simp [Clear, dest, Straight])
    apply fork h.tail.tail.tail.head next.lower
    apply step h.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
    apply step h.tail.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
    apply step h.tail.tail.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
    apply step h.tail.tail.tail.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
    exact jump h.tail.tail.tail.tail.tail.tail.tail.tail.head (ih next.lower)

theorem handler {γ idx ia oa ret stop : ℕ} {ev : Program}
    (h : Mounted m.P pc (handlerCode m.ρ γ ev idx ia oa pc ret stop))
    (hstop : m.P.getD stop .halt = .halt) (hr : Safe m lim ret 0) : Safe m lim pc 0 := by
  unfold handlerCode at h
  dsimp only at h
  have h₀ := h.left.left.left.left
  have h₁ := h.left.left.left.right
  have h₂ := h.left.left.right
  have h₃ := h.left.right
  have h₄ := h.right
  have post : Safe m lim (pc + 31) 0 := by
    apply copyLoop h₃
    apply step h₄.head (by simp [Clear, dest, Straight])
    exact jump h₄.tail.head hr
  have mid : Safe m lim (pc + 22) 0 := by
    apply step h₂.head (by simp [Clear, dest, Straight])
    apply fork h₂.tail.head
    · apply step h₂.tail.tail.head (by simp [Clear, dest, Straight])
      apply step h₂.tail.tail.tail.head (by simp [Clear, dest, Straight])
      apply step h₂.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
      apply step h₂.tail.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
      exact jump h₂.tail.tail.tail.tail.tail.tail.head post
    · apply step h₂.tail.tail.tail.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
      exact step h₂.tail.tail.tail.tail.tail.tail.tail.tail.head
        (by simp [Clear, dest, Straight]) post
  apply gate h₀.head h₀.tail.head h₀.tail.tail.head hstop
  apply step h₀.tail.tail.tail.head (by simp [Clear, dest, Straight])
  apply fork h₀.tail.tail.tail.tail.head
  · apply step h₀.tail.tail.tail.tail.tail.head (by simp [Clear, dest, Straight])
    apply fork h₀.tail.tail.tail.tail.tail.tail.head
    · apply query h₀.tail.tail.tail.tail.tail.tail.tail.head
      exact jump h₀.tail.tail.tail.tail.tail.tail.tail.tail.head hr
    · apply extra
      apply lower
      apply evaluate h₀.tail.tail.tail.tail.tail.tail.tail.tail.tail.head
      exact jump h₀.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head hr
  · apply extra
    apply step h₀.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head
      (by simp [Clear, dest, Straight])
    exact valueLoop h₁ mid

end Safe

def monitor (A ev : Program) (Q b k q i : ℕ) (coins : List Bool) : Monitor :=
  ⟨plantProgram A ev Q k q i, b, k, coins, regBase A, q⟩

theorem body_safe {A ev : Program} {Q b k q i : ℕ} {coins : List Bool} (lim : ℕ) :
    ∀ p, p ≤ A.length → Safe (monitor A ev Q b k q i coins) lim (setupLength Q k q + p) 0 := by
  let m := monitor A ev Q b k q i coins
  let start := setupCode (regBase A) (regionBase A) Q k q i
  rw [← length_setupCode (regBase A) (regionBase A) Q k q i]
  induction lim with
  | zero => exact fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ lim ih =>
    intro p hp
    rcases hp.eq_or_lt with rfl | hp
    · exact Safe.halt assembled_halt
    have fetch := assembled_body (ev := ev) (start := start) hp
    have hb := (bounds_of_mem (List.getElem_mem hp)).1
    have hn := ih (p + 1) hp
    cases h : A[p] with
    | halt => simp only [h, relocate] at fetch; exact Safe.halt fetch
    | branch reg z nz =>
      simp only [h, relocate] at fetch
      apply Safe.branch fetch <;> split <;> apply ih <;> omega
    | query idx ia oa =>
      simp only [h, relocate] at fetch
      have hd : A.getD p .halt = .query idx ia oa := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, h]
      have hand : Safe m lim (start.length + A.length + 1 + p * handlerLength) 0 :=
        Safe.handler (mounted_handler (start := start) hp hd) assembled_halt hn
      exact Safe.branch fetch hand hand
    | evaluate => simp only [h, relocate] at fetch; exact Safe.evaluate fetch hn
    | _ =>
      simp only [h, relocate] at fetch
      rw [h] at hb
      apply Safe.straight fetch _ hn
      exact ⟨trivial, keep_high (hb.trans (Nat.le_add_right _ 4)),
        keep_high (hb.trans (Nat.le_add_right _ 5))⟩

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Initialisation and the concrete budget -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework

structure Frame (ρ : ℕ) (c d : Configuration) (l : ℕ) : Prop where
  pc : d.pc = c.pc + 4 * l
  pos : d.coinPosition = c.coinPosition + l
  active : d.bank = c.bank
  data : d.toMemoryBank = c.toMemoryBank
  param : d.parameter = c.parameter
  reg : ∀ u, u ≤ ρ ∨ ρ + 4 ≤ u → d.registers u = c.registers u

theorem Frame.refl (ρ : ℕ) (c : Configuration) : Frame ρ c c 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Frame.trans {ρ l m : ℕ} {c d e : Configuration} (h : Frame ρ c d l)
    (g : Frame ρ d e m) : Frame ρ c e (l + m) :=
  ⟨by rw [g.pc, h.pc, Nat.mul_add, Nat.add_assoc], by rw [g.pos, h.pos, Nat.add_assoc],
    g.active.trans h.active, g.data.trans h.data, g.param.trans h.param,
    fun u hu => (g.reg u hu).trans (h.reg u hu)⟩

structure Sample (ρ γ j k : ℕ) (coins : List Bool) (c d : Configuration) : Prop
    extends Frame ρ c d k where
  other : ∀ z, z ≠ (γ, j) → d.banks z = c.banks z
  bits : ∀ l < k, (d.banks (γ, j)).memory l = coins.getD (c.coinPosition + l) false

theorem sample_one (ρ γ j l : ℕ) (coins : List Bool) (c : Configuration) (ha : c.bank.1 < γ) :
    let d := runLocal coins [.coin (ρ + 1), .set (ρ + 2) j, .set (ρ + 3) l,
      .writeBank γ (ρ + 2) (ρ + 3) (ρ + 1)] c
    Frame ρ c d 1 ∧ (∀ z, z ≠ (γ, j) → d.banks z = c.banks z) ∧
      (d.banks (γ, j)).memory = Function.update (c.banks (γ, j)).memory l
        (coins.getD c.coinPosition false) := by
  have hne : (γ, j) ≠ c.bank := by intro h; rw [← h] at ha; exact lt_irrefl _ ha
  simp only [runLocal, localStep, putBank, List.getD_eq_getElem?_getD, ne_eq,
      Nat.add_left_cancel_iff, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne,
      Function.update_self, hne, ↓reduceIte, getBank, OfNat.one_ne_ofNat, Prod.forall,
      Prod.mk.injEq, not_and]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_⟩, ?_, ?_⟩
  · intro u hu
    simp [Function.update_of_ne (show u ≠ ρ + 1 by omega),
      Function.update_of_ne (show u ≠ ρ + 2 by omega),
      Function.update_of_ne (show u ≠ ρ + 3 by omega)]
  · intro a b hab
    apply Function.update_of_ne
    simpa using hab
  · cases coins[c.coinPosition]? with
    | none => rfl
    | some x => cases x <;> rfl

theorem sample_spec (ρ γ j k : ℕ) (coins : List Bool) (c : Configuration) (ha : c.bank.1 < γ) :
    Sample ρ γ j k coins c (runLocal coins (sampleBlock ρ γ j k) c) := by
  induction k with
  | zero => exact ⟨Frame.refl _ _, fun _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    rw [sampleBlock, List.range_succ, List.flatMap_append, runLocal_append,
      List.flatMap_singleton]
    let d := runLocal coins (sampleBlock ρ γ j k) c
    obtain ⟨g, ho, hm⟩ := sample_one ρ γ j k coins d (by unfold d; rw [ih.active]; exact ha)
    refine ⟨ih.toFrame.trans g, fun z hz => (ho z hz).trans (ih.other z hz), ?_⟩
    intro l hl
    erw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · exact (Function.update_of_ne hl.ne _ _).trans (ih.bits l hl)
    · rw [Function.update_self, show d.coinPosition = _ from ih.pos]

def samples (ρ γ count k : ℕ) : Program :=
  (List.range count).flatMap fun j => sampleBlock ρ γ j k

structure Sampled (ρ γ count k : ℕ) (coins : List Bool) (c d : Configuration) : Prop
    extends Frame ρ c d (count * k) where
  other : ∀ z, z.1 ≠ γ ∨ count ≤ z.2 → d.banks z = c.banks z
  bits : ∀ j < count, ∀ l < k, (d.banks (γ, j)).memory l =
    coins.getD (c.coinPosition + j * k + l) false

theorem samples_spec (ρ γ count k : ℕ) (coins : List Bool) (c : Configuration)
    (ha : c.bank.1 < γ) : Sampled ρ γ count k coins c (runLocal coins (samples ρ γ count k) c) := by
  induction count with
  | zero =>
    rw [samples, List.range_zero, List.flatMap_nil, runLocal]
    exact ⟨by simpa using Frame.refl ρ c, fun _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    rw [samples, List.range_succ, List.flatMap_append, runLocal_append, List.flatMap_singleton]
    let d := runLocal coins (samples ρ γ m k) c
    have g := sample_spec ρ γ m k coins d (by unfold d; rw [ih.active]; exact ha)
    refine ⟨by rw [Nat.succ_mul]; exact ih.toFrame.trans g.toFrame, ?_, ?_⟩
    · intro z hz
      have hz' : z ≠ (γ, m) := by rintro rfl; simp at hz
      exact (g.other z hz').trans (ih.other z (by omega))
    · intro j hj l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · erw [g.other (γ, j) (by simp [hj.ne])]
        exact ih.bits j hj l hl
      · erw [g.bits _ hl, show d.coinPosition = _ from ih.pos]

theorem straight_samples (ρ γ count k : ℕ) : ∀ ins ∈ samples ρ γ count k, Straight ins := by
  intro ins h
  simp only [samples, sampleBlock, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨_, _, _, _, hh⟩ := h
  rcases hh with rfl | rfl | rfl | rfl <;> trivial

theorem straight_setup (ρ γ Q k q i : ℕ) : ∀ ins ∈ setupCode ρ γ Q k q i, Straight ins := by
  intro ins h
  simp only [setupCode, List.mem_append] at h
  rcases h with (h | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> trivial
  · exact straight_samples ρ γ Q k ins h
  · exact straight_samples ρ (γ + 1) q k ins h

theorem cost_bound {Q k q b T : ℕ} (hk : 0 < k) (hQ : 0 < Q) :
    setupLength Q k q + q * overhead b k T ≤
      64 * simulationCost Q b k q T := by
  have hlog : 1 ≤ Nat.clog 2 (max 2 q) := by
    by_contra! h
    have := Nat.le_pow_clog (by decide : 1 < 2) (max 2 q)
    rw [show Nat.clog 2 (max 2 q) = 0 by omega, pow_zero] at this
    omega
  have hs := Nat.mul_le_mul_left (q * (k + b)) hlog
  have hp := Nat.mul_pos hQ hk
  have hq := Nat.mul_le_mul_left q hk
  simp only [simulationCost, setupLength, overhead]
  nlinarith [Nat.zero_le (q * T), Nat.zero_le (q * b)]

def prepared (n Q b k q i ρ γ : ℕ) (coins : List Bool) : Configuration :=
  runLocal coins (setupCode ρ γ Q k q i) (initial n 1 b k)

structure Ready (n Q b k q i ρ γ : ℕ) (coins : List Bool) (d : Configuration) : Prop where
  pc : d.pc = setupLength Q k q
  pos : d.coinPosition = Q * k + q * k
  active : d.bank = (0, 0)
  data : d.toMemoryBank = (initial n Q b k).toMemoryBank
  param : d.parameter = n
  reg : ∀ u < ρ, d.registers u = (initial n Q b k).registers u
  zero : d.registers ρ = 0
  count : d.registers (ρ + 4) = 0
  budget : d.registers (ρ + 5) = q
  index : d.registers (ρ + 6) = i
  lazyCount : d.registers (ρ + 10) = 0
  width : d.registers (ρ + 12) = b
  height : d.registers (ρ + 13) = k
  empty : ∀ z, z.1 ≠ γ → z.1 ≠ γ + 1 → d.banks z = {}
  keys : ∀ j < Q, ∀ l < k, (d.banks (γ, j)).memory l = coins.getD (j * k + l) false
  answers : ∀ j < q, ∀ l < k, (d.banks (γ + 1, j)).memory l =
    coins.getD (Q * k + j * k + l) false

theorem initial_high {u : ℕ} (hu : 4 ≤ u) (n Q b k : ℕ) : (initial n Q b k).registers u = 0 := by
  simp [initial, List.getElem?_eq_none (show [n, b, k, Q].length ≤ u from hu)]

theorem ready (n Q b k q i ρ γ : ℕ) (coins : List Bool) (hρ : 4 ≤ ρ) (hγ : 0 < γ) :
    Ready n Q b k q i ρ γ coins (prepared n Q b k q i ρ γ coins) := by
  let c := runLocal coins [.set 3 Q, .set (ρ + 5) q, .set (ρ + 6) i,
    .copy (ρ + 12) 1, .copy (ρ + 13) 2] (initial n 1 b k)
  let d := runLocal coins (samples ρ γ Q k) c
  let f := runLocal coins (samples ρ (γ + 1) q k) d
  have hd : Sampled ρ γ Q k coins c d := samples_spec _ _ _ _ _ _ hγ
  have hf : Sampled ρ (γ + 1) q k coins d f :=
    samples_spec _ _ _ _ _ _ (by rw [hd.active]; exact hγ.trans (Nat.lt_succ_self _))
  have h := hd.toFrame.trans hf.toFrame
  unfold prepared setupCode
  rw [runLocal_append, runLocal_append]
  change Ready _ _ _ _ _ _ _ _ _ f
  have hc : c.pc = 5 := rfl
  have hp : c.coinPosition = 0 := rfl
  refine ⟨by rw [h.pc, hc, setupLength]; ring, by rw [h.pos, hp, Nat.zero_add], h.active,
    h.data, h.param, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [h.reg u (by omega)]
    simp only [c, runLocal, localStep, Function.update_of_ne (by omega : u ≠ ρ + 12),
      Function.update_of_ne (by omega : u ≠ ρ + 13)]
    change Function.update (Function.update (Function.update (initial n 1 b k).registers
      3 Q) (ρ + 5) q) (ρ + 6) i u = _
    rw [Function.update_of_ne (by omega : u ≠ ρ + 6), Function.update_of_ne (by omega : u ≠ ρ + 5)]
    by_cases h4 : 4 ≤ u
    · rw [Function.update_of_ne (by omega : u ≠ 3), initial_high h4, initial_high h4]
    · interval_cases u <;> rfl
  · rw [h.reg _ (by omega)]
    simp [c, runLocal, localStep, Function.update_of_ne (show ρ ≠ 3 by omega), initial_high hρ]
  · rw [h.reg _ (by omega)]
    simp [c, runLocal, localStep, Function.update_of_ne, initial_high]
  · rw [h.reg _ (by omega)]
    simp [c, runLocal, localStep, Function.update_of_ne]
  · rw [h.reg _ (by omega)]
    simp [c, runLocal, localStep]
  · rw [h.reg _ (by omega)]
    simp [c, runLocal, localStep, Function.update_of_ne, initial_high]
  · rw [h.reg _ (by omega)]
    simp [c, runLocal, localStep, Function.update_of_ne, initial]
  · rw [h.reg _ (by omega)]
    simp [c, runLocal, localStep, Function.update_of_ne, initial]
  · intro z h₁ h₂
    rw [hf.other _ (.inl h₂), hd.other _ (.inl h₁)]
    rfl
  · intro j hj l hl
    rw [hf.other _ (.inl (Nat.ne_of_lt (Nat.lt_succ_self _))), hd.bits _ hj _ hl, hp, Nat.zero_add]
  · intro j hj l hl
    rw [hf.bits _ hj _ hl, hd.pos, hp, Nat.zero_add]

theorem prepared_execute {A ev : Program} {n Q b k q i : ℕ} {coins : List Bool} {t : ℕ}
    (ht : setupLength Q k q ≤ t) :
    execute (plantProgram A ev Q k q i) 1 b k coins t (initial n 1 b k) =
      execute (plantProgram A ev Q k q i) 1 b k coins (t - setupLength Q k q)
        (prepared n Q b k q i (regBase A) (regionBase A) coins) := by
  have h := execute_block (Q := 1) (b := b) (k := k) (coins := coins)
    (setupCode (regBase A) (regionBase A) Q k q i) (t - setupLength Q k q) (initial n 1 b k)
    (mounted_setup (ev := ev)) (straight_setup _ _ _ _ _ _)
  rwa [length_setupCode, Nat.sub_add_cancel ht] at h

theorem queryBounded_plant {A ev : Program} {n Q b k q r i t : ℕ} (ht : setupLength Q k q ≤ t) :
    QueryBounded (plantProgram A ev Q k q i) n 1 b k r t q := by
  intro tape
  let coins := List.ofFn tape
  have hs := ready n Q b k q i (regBase A) (regionBase A) coins (Nat.le_add_right _ _)
    (Nat.le_add_right _ _)
  have h := body_safe (A := A) (ev := ev) (Q := Q) (b := b) (k := k) (q := q) (i := i)
    (coins := coins) (t + 1) 0 (Nat.zero_le _) (t - setupLength Q k q) (by omega) _ hs.pc hs.budget
  simp only [monitor, hs.count, Nat.sub_zero, Nat.add_zero] at h
  unfold denote
  rw [prepared_execute ht]
  exact FreeM.isQueryBounded_bind (FreeM.IsQueryBoundedWith.mono (fun _ _ _ => trivial) h)

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Binary addresses -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework LazySampling

-- The value of a block read in increasing address order, most significant bit first.
def digits (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | l + 1 => digits s l + digits s l + if s l then 1 else 0

theorem digits_congr {s t : ℕ → Bool} {b : ℕ} (h : ∀ j < b, s j = t j) :
    digits s b = digits t b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [digits, digits, ih (fun j hj => h j (by omega)), h b (by omega)]

theorem digits_inj {s t : ℕ → Bool} {b : ℕ} (h : digits s b = digits t b) :
    ∀ j < b, s j = t j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [digits, digits] at h
    have h' : digits s b = digits t b ∧ s b = t b := by
      cases hs : s b <;> cases ht : t b <;> simp [hs, ht] at h ⊢ <;> omega
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h'.1 j hj
    · exact h'.2

def address {b : ℕ} (x : Bits b) : ℕ := digits (fun j => if h : j < b then x ⟨j, h⟩ else false) b

theorem address_injective {b : ℕ} : Function.Injective (@address b) := by
  intro x y h
  unfold address at h
  funext j
  simpa [j.isLt] using digits_inj h j.val j.isLt

theorem address_read (mem : ℕ → Bool) (a b : ℕ) :
    address (readBlock mem a b) = digits (fun j => mem (a + j)) b := by
  apply digits_congr
  intro j hj
  simp [readBlock, hj]

-- A value or copy block may change its temporary registers only.
structure Scratch (ρ : ℕ) (c d : Configuration) : Prop where
  registers : ∀ u, u ≠ ρ + 1 → u ≠ ρ + 3 → u ≠ ρ + 7 → u ≠ ρ + 9 →
    d.registers u = c.registers u
  bank : d.bank = c.bank
  banks : d.banks = c.banks
  words : d.words = c.words
  pos : d.coinPosition = c.coinPosition
  param : d.parameter = c.parameter

theorem Scratch.refl (ρ : ℕ) (c : Configuration) : Scratch ρ c c :=
  ⟨fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Scratch.low {ρ u : ℕ} {c d : Configuration} (h : Scratch ρ c d) (hu : u < ρ) :
    d.registers u = c.registers u := h.registers u (by omega) (by omega) (by omega) (by omega)

theorem extend_write (mem src : ℕ → Bool) (a k : ℕ) :
    Function.update (writeBlock mem a (readBlock src 0 k)) (a + k) (src k) =
      writeBlock mem a (readBlock src 0 (k + 1)) := by
  funext j
  by_cases hj : j = a + k
  · subst j
    simp [writeBlock, readBlock]
  · rw [Function.update_of_ne hj]
    simp only [writeBlock, readBlock, Nat.zero_add]
    split <;> split <;> first | rfl | omega

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Simulation invariants -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework LazySampling

structure MatchLow (ρ γ : ℕ) (c d : Configuration) : Prop where
  reg : ∀ j < ρ, d.registers j = c.registers j
  data : d.toMemoryBank = c.toMemoryBank
  bank : d.bank = c.bank
  active : c.bank.1 < γ
  banks : ∀ z, z.1 < γ → d.banks z = c.banks z
  param : d.parameter = c.parameter

namespace MatchLow

variable {ρ γ : ℕ} {c d : Configuration}

theorem mem (h : MatchLow ρ γ c d) : d.memory = c.memory := congrArg MemoryBank.memory h.data

theorem words (h : MatchLow ρ γ c d) : d.words = c.words := congrArg MemoryBank.words h.data

theorem get (h : MatchLow ρ γ c d) (z : ℕ × ℕ) (hz : z.1 < γ) : getBank d z = getBank c z := by
  simp only [getBank, h.bank, h.data, h.banks _ hz]

theorem put (h : MatchLow ρ γ c d) (z : ℕ × ℕ) (v : MemoryBank) :
    MatchLow ρ γ (putBank c z v) (putBank d z v) := by
  simp only [putBank, h.bank]
  split
  · exact ⟨h.reg, rfl, rfl, h.active, h.banks, h.param⟩
  · refine ⟨h.reg, h.data, rfl, h.active, ?_, h.param⟩
    intro y hy
    by_cases he : y = z
    · simp [he]
    · simp [Function.update_of_ne he, h.banks _ hy]

theorem changeBank (h : MatchLow ρ γ c d) (z : ℕ × ℕ) (hz : z.1 < γ) :
    MatchLow ρ γ
      { c with
        bank := z, toMemoryBank := c.banks z,
        banks := Function.update c.banks c.bank c.toMemoryBank }
      { d with
        bank := z, toMemoryBank := d.banks z,
        banks := Function.update d.banks d.bank d.toMemoryBank } := by
  refine ⟨h.reg, h.banks _ hz, rfl, hz, ?_, h.param⟩
  intro y hy
  by_cases he : y = c.bank
  · simp [he, h.bank, h.data]
  · simp [h.bank, Function.update_of_ne he, h.banks _ hy]

theorem next (h : MatchLow ρ γ c d) : MatchLow ρ γ
    { c with pc := c.pc + 1, steps := c.steps + 1 }
    { d with pc := d.pc + 1, steps := d.steps + 1 } :=
  ⟨h.reg, h.data, h.bank, h.active, h.banks, h.param⟩

theorem update_reg (h : MatchLow ρ γ c d) (j v : ℕ) : ∀ u < ρ,
    Function.update d.registers j v u = Function.update c.registers j v u := by
  intro u hu
  by_cases hh : u = j
  · simp [hh]
  · simp [Function.update_of_ne hh, h.reg _ hu]

theorem step (h : MatchLow ρ γ c d) (ins : Instruction) (pre coins : List Bool)
    (hp : d.coinPosition = pre.length + c.coinPosition)
    (hr : regBoundOf ins ≤ ρ) (hg : regionBoundOf ins ≤ γ) :
    MatchLow ρ γ (localStep ins coins c) (localStep ins (pre ++ coins) d) := by
  have hcoin : (pre ++ coins).getD d.coinPosition false = coins.getD c.coinPosition false := by
    rw [hp, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  cases ins <;> simp only [regBoundOf, regionBoundOf] at hr hg
  all_goals simp only [localStep, hcoin]
  all_goals try simp (disch := (try dsimp only); omega) only [h.reg, h.mem, h.words, h.get]
  all_goals try first
    | exact h
    | exact ⟨h.reg, h.data, h.bank, h.active, h.banks, h.param⟩
    | exact ⟨h.update_reg _ _, h.data, h.bank, h.active, h.banks, h.param⟩
    | exact ⟨h.reg, rfl, h.bank, h.active, h.banks, h.param⟩
    | exact h.next.put _ _
  rename_i r j
  have he := h.next.changeBank (r, c.registers j) (by dsimp; omega)
  simp only [h.bank] at he ⊢
  split
  · exact ⟨h.reg, h.data, rfl, h.active, h.banks, h.param⟩
  · exact he

end MatchLow

theorem high_banks {ins : Instruction} {γ : ℕ} (coins : List Bool) (d : Configuration)
    (ha : d.bank.1 < γ) (hg : regionBoundOf ins ≤ γ) (z : ℕ × ℕ) (hz : γ ≤ z.1) :
    (localStep ins coins d).banks z = d.banks z := by
  cases ins with
  | bank r i =>
    simp only [localStep]
    split
    · rfl
    · exact Function.update_of_ne (by intro hh; rw [hh] at hz; omega : z ≠ d.bank) _ _
  | writeBank r i a s | writeBankWord r i a s =>
    simp only [regionBoundOf] at hg
    simp only [localStep, putBank]
    split
    · rfl
    · apply Function.update_of_ne
      intro hh
      rw [hh] at hz
      dsimp only at hz
      omega
  | _ => rfl

def lookup {b : ℕ} (γ k : ℕ) (banks : ℕ × ℕ → MemoryBank) (j : ℕ) (x : Bits b) :
    Option (Bits k) :=
  let e := (banks (γ + 2, j)).words (address x)
  if e = 0 then none else some (readBlock (banks (γ + 1, e - 1)).memory 0 k)

structure Store {Q b k q : ℕ} (ρ γ i : ℕ) (ks : Fin Q → Bits k) (tape : Fin q → Bits k)
    (a l : ℕ) (tab : Table (Fin Q × Bits b) (Bits k)) (d : Configuration) : Prop where
  zero : d.registers ρ = 0
  count : d.registers (ρ + 4) = a
  budget : d.registers (ρ + 5) = q
  index : d.registers (ρ + 6) = i
  lazyCount : d.registers (ρ + 10) = l
  width : d.registers (ρ + 12) = b
  height : d.registers (ρ + 13) = k
  keys : ∀ j : Fin Q, readBlock (d.banks (γ, j.val)).memory 0 k = ks j
  answers : ∀ j : Fin q, readBlock (d.banks (γ + 1, j.val)).memory 0 k = tape j
  table : ∀ p : Fin Q × Bits b, lookup γ k d.banks p.1.val p.2 = tab p

namespace Store

variable {Q b k q ρ γ i a l : ℕ} {ks : Fin Q → Bits k} {tape : Fin q → Bits k}
  {tab : Table (Fin Q × Bits b) (Bits k)} {c d : Configuration}

theorem keep (h : Store ρ γ i ks tape a l tab c)
    (hr : ∀ u, ρ ≤ u → d.registers u = c.registers u)
    (hb : ∀ z, γ ≤ z.1 → d.banks z = c.banks z) : Store ρ γ i ks tape a l tab d := by
  refine ⟨(hr _ le_rfl).trans h.zero, (hr _ (by omega)).trans h.count,
    (hr _ (by omega)).trans h.budget, (hr _ (by omega)).trans h.index,
    (hr _ (by omega)).trans h.lazyCount, (hr _ (by omega)).trans h.width,
    (hr _ (by omega)).trans h.height, ?_, ?_, ?_⟩
  · intro j; rw [hb _ le_rfl, h.keys]
  · intro j; rw [hb _ (by dsimp; omega), h.answers]
  · intro p
    rw [← h.table p]
    simp (disch := dsimp; omega) only [lookup, hb]

theorem step (h : Store ρ γ i ks tape a l tab d) {ins : Instruction}
    (hr : regBoundOf ins ≤ ρ) (hg : regionBoundOf ins ≤ γ) (ha : d.bank.1 < γ)
    (coins : List Bool) : Store ρ γ i ks tape a l tab (localStep ins coins d) :=
  h.keep (fun _ hj => keep_reg (keep_high (hr.trans hj)) _ _) (high_banks _ _ ha hg)

end Store

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Execution fragments -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework LazySampling

-- Supply any amount of fuel for the continuation after this fragment.
def Goes {b k : ℕ} (P : Program) (coins : List Bool) (O : Bits b → Bits k)
    (c d : Configuration) (n : ℕ) : Prop :=
  ∀ f, (execute P 1 b k coins (f + n) c).run (fun p => O p.2) =
    (execute P 1 b k coins f d).run (fun p => O p.2)

namespace Goes

variable {P : Program} {coins : List Bool} {b k : ℕ} {O : Bits b → Bits k}
  {c d e : Configuration} {m n pc : ℕ}

theorem trans (a : Goes P coins O c d m) (b' : Goes P coins O d e n) :
    Goes P coins O c e (m + n) := by
  intro f
  rw [show f + (m + n) = f + n + m by omega, a, b']

theorem one {ins : Instruction} (h : P.getD pc .halt = ins) (hl : IsLocal ins)
    (hp : c.pc = pc) : Goes P coins O c (localStep ins coins c) 1 := by
  intro f
  rw [execute_local (hp ▸ h : P.getD c.pc .halt = ins) hl]

theorem jump {reg z nz dest : ℕ} (h : P.getD pc .halt = .branch reg z nz) (hp : c.pc = pc)
    (ht : (if c.registers reg = 0 then z else nz) = dest) :
    Goes P coins O c { c with pc := dest, steps := c.steps + 1 } 1 := by
  intro f
  rw [execute_branch (hp ▸ h : P.getD c.pc .halt = .branch reg z nz), ht]

theorem goto {reg target : ℕ} (h : P.getD pc .halt = .branch reg target target)
    (hp : c.pc = pc) : Goes P coins O c { c with pc := target, steps := c.steps + 1 } 1 :=
  jump h hp (by simp)

theorem block {l : Program} (h : Mounted P pc l) (hs : ∀ ins ∈ l, Straight ins) (hp : c.pc = pc) :
    Goes P coins O c (runLocal coins l c) l.length := by
  intro f
  subst pc
  rw [execute_block l _ _ h hs]

theorem query {idx ia oa : ℕ} (h : P.getD pc .halt = .query idx ia oa) (hp : c.pc = pc)
    (hz : c.registers idx = 0) :
    Goes P coins O c { c with
      pc := pc + 1, steps := c.steps + 1
      memory := writeBlock c.memory (c.registers oa)
        (O (readBlock c.memory (c.registers ia) b)) } 1 := by
  intro f
  rw [execute]
  simp only [hp, h, hz, Nat.zero_lt_one, ↓reduceDIte, OracleComp.run]

theorem evaluate {ev : Program} {reg idx ka ia oa : ℕ} (evc : Configuration)
    (h : P.getD pc .halt = .evaluate ev reg idx ka ia oa) (hp : c.pc = pc)
    (he : (execute ev 0 b k coins evc.steps
      { initial c.parameter 0 b k (writeBlock (writeBlock (fun _ => false) 0
        (readBlock (getBank c (reg, c.registers idx)).memory (c.registers ka) k)) k
        (readBlock c.memory (c.registers ia) b)) with coinPosition := c.coinPosition }).run
        (fun query => Fin.elim0 query.1) = some evc) :
    Goes P coins O c { c with
      pc := pc + 1, steps := c.steps + (1 + b + 2 * k) + evc.steps
      coinPosition := evc.coinPosition
      memory := writeBlock c.memory (c.registers oa) (readBlock evc.memory 0 k) }
      (1 + b + 2 * k + evc.steps) := by
  intro f
  obtain ⟨g, hg⟩ : ∃ g, f + (1 + b + 2 * k + evc.steps) = g + 1 :=
    ⟨f + b + 2 * k + evc.steps, by omega⟩
  rw [hg, execute]
  simp only [hp, h]
  rw [ite_eq_left (by omega), (run_execute_steps _ _ _ _ _ _ _ he).2.2 _
    (by simp only [initial]; omega)]
  dsimp only
  rw [show g + 1 - (1 + b + 2 * k) - evc.steps = f by omega]

end Goes

def written {k : ℕ} (c : Configuration) (oa : ℕ) (y : Bits k) : Configuration :=
  { c with pc := c.pc + 1, steps := c.steps + 1, memory := writeBlock c.memory (c.registers oa) y }

-- State at an internal point of the handler (no requirement on the program counter).
structure Inside {Q b k q : ℕ} (ρ γ i : ℕ) (ks : Fin Q → Bits k) (tape : Fin q → Bits k)
    (a l : ℕ) (tab : Table (Fin Q × Bits b) (Bits k)) (c d : Configuration) : Prop
    extends MatchLow ρ γ c d, Store ρ γ i ks tape a l tab d

namespace Inside

variable {Q b k q ρ γ i a l : ℕ} {ks : Fin Q → Bits k} {tape : Fin q → Bits k}
  {tab : Table (Fin Q × Bits b) (Bits k)} {c d e : Configuration}

theorem high (h : Inside ρ γ i ks tape a l tab c d) : d.bank.1 < γ := h.bank.symm ▸ h.active

theorem eqRegs (h : Inside ρ γ i ks tape a l tab c d) (hd : e.toMemoryBank = d.toMemoryBank)
    (ha : e.bank = d.bank) (hb : e.banks = d.banks) (hp : e.parameter = d.parameter)
    (hr : ∀ u < ρ, e.registers u = d.registers u) {a' l' : ℕ}
    (h0 : e.registers ρ = 0) (h4 : e.registers (ρ + 4) = a')
    (h5 : e.registers (ρ + 5) = q) (h6 : e.registers (ρ + 6) = i)
    (h10 : e.registers (ρ + 10) = l') (h12 : e.registers (ρ + 12) = b)
    (h13 : e.registers (ρ + 13) = k) : Inside ρ γ i ks tape a' l' tab c e := by
  refine ⟨⟨fun j hj => (hr j hj).trans (h.reg _ hj), hd.trans h.data, ha.trans h.bank,
    h.active, ?_, hp.trans h.param⟩, ⟨h0, h4, h5, h6, h10, h12, h13, ?_, ?_, ?_⟩⟩
  · intro z hz; rw [hb, h.banks _ hz]
  · rw [hb]; exact h.keys
  · rw [hb]; exact h.answers
  · rw [hb]; exact h.table

theorem scratch (h : Inside ρ γ i ks tape a l tab c d) (hs : Scratch ρ d e)
    (hm : e.memory = d.memory) : Inside ρ γ i ks tape a l tab c e := by
  apply h.eqRegs (congrArg₂ MemoryBank.mk hm hs.words) hs.bank hs.banks hs.param (fun _ => hs.low)
  all_goals rw [hs.registers _ (by omega) (by omega) (by omega) (by omega)]
  all_goals first
    | exact h.zero | exact h.count | exact h.budget | exact h.index | exact h.lazyCount
    | exact h.width | exact h.height

theorem output (h : Inside ρ γ i ks tape a l tab c d) {oa : ℕ} (ho : oa < ρ) (y : Bits k)
    (hs : Scratch ρ d e) (hm : e.memory = writeBlock d.memory (d.registers oa) y) :
    Inside ρ γ i ks tape a l tab (written c oa y) e := by
  have h' : Inside ρ γ i ks tape a l tab (written c oa y) (written d oa y) := by
    refine ⟨⟨h.reg, ?_, h.bank, h.active, h.banks, h.param⟩,
      h.toStore.keep (fun _ _ => rfl) (fun _ _ => rfl)⟩
    simp only [written, h.toMatchLow.mem, h.toMatchLow.words, h.reg _ ho]
  exact h'.scratch ⟨hs.registers, hs.bank, hs.banks, hs.words, hs.pos, hs.param⟩ hm

end Inside

end Cslib.Crypto.SeveralIndependentKeys

/-! ## The lazy table -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework LazySampling

variable {Q b k q ρ γ i a l : ℕ} {ks : Fin Q → Bits k} {tape : Fin q → Bits k}
  {tab : Table (Fin Q × Bits b) (Bits k)} {c d e : Configuration}
  {P : Program} {coins : List Bool} {O : Bits b → Bits k}

def newBanks (B : ℕ × ℕ → MemoryBank) (γ j v l : ℕ) : ℕ × ℕ → MemoryBank :=
  Function.update B (γ + 2, j) { B (γ + 2, j) with
    words := Function.update (B (γ + 2, j)).words v (l + 1) }

theorem Inside.insert (h : Inside ρ γ i ks tape a l tab c d) (j : Fin Q) (x : Bits b)
    (hl : l < q) : Inside ρ γ i ks tape a l (Function.update tab (j, x) (some (tape ⟨l, hl⟩))) c
      { d with banks := newBanks d.banks γ j.val (address x) l } := by
  refine ⟨⟨h.reg, h.data, h.bank, h.active, ?_, h.param⟩,
    ⟨h.zero, h.count, h.budget, h.index, h.lazyCount, h.width, h.height, ?_, ?_, ?_⟩⟩
  · intro z hz
    have hn : z ≠ (γ + 2, j.val) := by intro hh; rw [hh] at hz; simp at hz
    simp [newBanks, Function.update_of_ne hn, h.banks _ hz]
  · intro u; simp [newBanks, Function.update_of_ne, h.keys]
  · intro u; simp [newBanks, Function.update_of_ne, h.answers]
  · rintro ⟨u, y⟩
    by_cases hj : u = j
    · subst u
      by_cases hy : y = x
      · subst y
        simp only [lookup, newBanks, Function.update_self, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, add_tsub_cancel_right, ne_eq, Prod.mk.injEq,
            Nat.add_left_cancel_iff, OfNat.one_ne_ofNat, false_and, not_false_eq_true,
            Function.update_of_ne, Option.some.injEq]
        exact h.answers ⟨l, hl⟩
      · have hn : address y ≠ address x := fun hh => hy (address_injective hh)
        rw [Function.update_of_ne (by simp [hy] : (j, y) ≠ (j, x)), ← h.table]
        simp [lookup, newBanks, Function.update_of_ne, hn]
    · have hn : u.val ≠ j.val := fun hh => hj (Fin.ext hh)
      rw [Function.update_of_ne (by simp [hj] : (u, y) ≠ (j, x)), ← h.table]
      simp [lookup, newBanks, Function.update_of_ne, hn]

theorem Inside.touch (h : Inside ρ γ i ks tape a l tab c d)
    (hd : e.toMemoryBank = d.toMemoryBank) (ha : e.bank = d.bank) (hb : e.banks = d.banks)
    (hp : e.parameter = d.parameter)
    (hr : ∀ u, u ≤ ρ ∨ u = ρ + 4 ∨ u = ρ + 5 ∨ u = ρ + 6 ∨ u = ρ + 10 ∨
      u = ρ + 12 ∨ u = ρ + 13 →
      e.registers u = d.registers u) : Inside ρ γ i ks tape a l tab c e := by
  apply h.eqRegs hd ha hb hp (fun u hu => hr u (by omega))
  all_goals rw [hr _ (by omega)]
  all_goals first
    | exact h.zero | exact h.count | exact h.budget | exact h.index | exact h.lazyCount
    | exact h.width | exact h.height

def midCode (ρ γ idx m : ℕ) : Program :=
  [.readBankWord (ρ + 8) (γ + 2) idx (ρ + 7), .branch (ρ + 8) (m + 2) (m + 7),
    .copy (ρ + 11) (ρ + 10), .copy (ρ + 8) (ρ + 10), .succ (ρ + 8),
    .writeBankWord (γ + 2) idx (ρ + 7) (ρ + 8), .branch ρ (m + 9) (m + 9),
    .copy (ρ + 11) (ρ + 8), .pred (ρ + 11)]

theorem table_access {idx m : ℕ} {j : Fin Q} {x : Bits b}
    (code : Mounted P m (midCode ρ γ idx m)) (hp : d.pc = m)
    (h : Inside ρ γ i ks tape a l tab c d) (hi : idx < ρ) (hj : c.registers idx = j.val)
    (hx : d.registers (ρ + 7) = address x) (hl : l < q) (O : Bits b → Bits k) (coins : List Bool) :
    let y := (tab (j, x)).getD (tape ⟨l, hl⟩)
    let tab' := if (tab (j, x)).isSome then tab else Function.update tab (j, x) (some y)
    ∃ e u, Goes P coins O d e u ∧ u ≤ 7 ∧ e.pc = m + 9 ∧ e.coinPosition = d.coinPosition ∧
      Inside ρ γ i ks tape a l tab' c e ∧
      readBlock (e.banks (γ + 1, e.registers (ρ + 11))).memory 0 k = y := by
  let word := (d.banks (γ + 2, j.val)).words (address x)
  have he : d.registers idx = j.val := (h.reg idx hi).trans hj
  have hn : (γ + 2, j.val) ≠ d.bank := by
    have := h.high
    intro hh; rw [← hh] at this; simp at this
  have ht := (h.table (j, x)).symm
  change tab (j, x) = if word = 0 then none else
    some (readBlock (d.banks (γ + 1, word - 1)).memory 0 k) at ht
  have g := Goes.one (coins := coins) (O := O) code.head trivial hp
  have hw : (localStep (.readBankWord (ρ + 8) (γ + 2) idx (ρ + 7)) coins d).registers (ρ + 8)
      = word := by simp [localStep, getBank, he, hx, hn, word]
  by_cases hz : word = 0
  · simp only [hz, ↓reduceIte] at ht
    simp only [ht, Option.getD_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have g' := g.trans (Goes.jump (dest := m + 2) code.tail.head (by exact congrArg Nat.succ hp)
      (by rw [hw, hz]; rfl))
    have g₁ := g'.trans (Goes.one code.tail.tail.head trivial rfl)
    have g₂ := g₁.trans (Goes.one code.tail.tail.tail.head trivial rfl)
    have g₃ := g₂.trans (Goes.one code.tail.tail.tail.tail.head trivial rfl)
    have g₄ := g₃.trans (Goes.one code.tail.tail.tail.tail.tail.head trivial rfl)
    have g₅ := g₄.trans (Goes.goto code.tail.tail.tail.tail.tail.tail.head (by
      simp [localStep, putBank, Function.update_of_ne (show idx ≠ ρ + 8 by omega),
        Function.update_of_ne (show idx ≠ ρ + 11 by omega), he, hn]))
    refine ⟨_, _, g₅, by decide, rfl, ?_, ?_, ?_⟩
    all_goals simp only [localStep, putBank, getBank, Function.update_self,
      Function.update_of_ne (show idx ≠ ρ + 8 by omega),
      Function.update_of_ne (show idx ≠ ρ + 11 by omega), he, hn, ↓reduceIte]
    · apply (h.insert j x hl).touch <;> try rfl
      · simp [newBanks, Function.update_of_ne, hx, h.lazyCount]
      · intro u hu
        simp [Function.update_of_ne (show u ≠ ρ + 8 by omega),
          Function.update_of_ne (show u ≠ ρ + 11 by omega)]
    · simp only [ne_eq, Nat.add_left_cancel_iff, Nat.reduceEqDiff, not_false_eq_true,
        Function.update_of_ne, h.lazyCount, Function.update_self, Prod.mk.injEq,
        OfNat.one_ne_ofNat, false_and]
      exact h.answers ⟨l, hl⟩
  · simp only [hz, ↓reduceIte] at ht
    simp only [ht, Option.getD_some, Option.isSome_some, ↓reduceIte]
    have g' := g.trans (Goes.jump (dest := m + 7) code.tail.head (by exact congrArg Nat.succ hp)
      (by rw [hw, ite_eq_right hz]))
    have g₁ := g'.trans (Goes.one code.tail.tail.tail.tail.tail.tail.tail.head trivial rfl)
    have g₂ := g₁.trans (Goes.one code.tail.tail.tail.tail.tail.tail.tail.tail.head trivial rfl)
    refine ⟨_, _, g₂, by decide, rfl, rfl, ?_, ?_⟩
    · apply h.touch <;> try rfl
      intro u hu
      simp [localStep, Function.update_of_ne (show u ≠ ρ + 8 by omega),
        Function.update_of_ne (show u ≠ ρ + 11 by omega)]
    · simp [localStep, he, hx, getBank, hn, word]

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Input and output loops -/

namespace Cslib.Crypto.SeveralIndependentKeys

variable {ρ γ b k p ia oa : ℕ} {P : Program} {c d : Configuration}

theorem Scratch.chain (h : Scratch ρ c d) {e : Configuration} (g : Scratch ρ d e) :
    Scratch ρ c e := by
  refine ⟨?_, g.bank.trans h.bank, g.banks.trans h.banks, g.words.trans h.words,
    g.pos.trans h.pos, g.param.trans h.param⟩
  intro u h1 h3 h7 h9
  rw [g.registers u h1 h3 h7 h9, h.registers u h1 h3 h7 h9]

theorem Scratch.read {u : ℕ} (h : Scratch ρ c d) (hu : ρ + 10 ≤ u) :
    d.registers u = c.registers u := h.registers _ (by omega) (by omega) (by omega) (by omega)

theorem value_prefix (code : Mounted P p (valueBlock ρ ia p)) (hp : c.pc = p)
    (hi : ia < ρ) (hz : c.registers (ρ + 7) = 0) (hb : c.registers (ρ + 12) = b)
    (coins : List Bool) (O : Bits b → Bits k) (j : ℕ) (hj : j ≤ b) :
    ∃ d, Goes P coins O c d (2 + j * 8) ∧ d.pc = p + 2 ∧ Scratch ρ c d ∧ d.memory = c.memory ∧
      d.registers (ρ + 3) = j ∧ d.registers (ρ + 9) = c.registers ia + j ∧
      d.registers (ρ + 7) = digits (fun r => c.memory (c.registers ia + r)) j := by
  induction j with
  | zero =>
    have g := Goes.one (coins := coins) (O := O) code.head trivial hp
    have g' := g.trans (Goes.one code.tail.head trivial (congrArg Nat.succ hp))
    refine ⟨_, g', congrArg (· + 2) hp, ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro u _ h3 _ h9
      simp [localStep, Function.update_of_ne h3, Function.update_of_ne h9]
    all_goals simp [localStep, digits, Function.update_of_ne (show ia ≠ ρ + 3 by omega),
      Function.update_of_ne, hz]
  | succ j ih =>
    obtain ⟨d, g, hd, hs, hm, h3, h9, h7⟩ := ih (by omega)
    have hw := (hs.read (by omega : ρ + 10 ≤ ρ + 12)).trans hb
    have g₀ := g.trans (Goes.one code.tail.tail.head trivial hd)
    have g₁ := g₀.trans (Goes.jump (dest := p + 4) code.tail.tail.tail.head (congrArg Nat.succ hd)
      (by simp [localStep, h3, hw, show j < b from hj]))
    have g₂ := g₁.trans (Goes.one code.tail.tail.tail.tail.head trivial rfl)
    have g₃ := g₂.trans (Goes.one code.tail.tail.tail.tail.tail.head trivial rfl)
    have g₄ := g₃.trans (Goes.one code.tail.tail.tail.tail.tail.tail.head trivial rfl)
    have g₅ := g₄.trans (Goes.one code.tail.tail.tail.tail.tail.tail.tail.head trivial rfl)
    have g₆ := g₅.trans (Goes.one code.tail.tail.tail.tail.tail.tail.tail.tail.head trivial rfl)
    have g₇ := g₆.trans (Goes.goto code.tail.tail.tail.tail.tail.tail.tail.tail.tail.head rfl)
    rw [show 2 + (j + 1) * 8 = 2 + j * 8 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    refine ⟨_, g₇, rfl, hs.chain ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, hm, ?_, ?_, ?_⟩
    · intro u hu1 hu3 hu7 hu9
      simp [localStep, Function.update_of_ne hu1, Function.update_of_ne hu3,
        Function.update_of_ne hu7, Function.update_of_ne hu9]
    all_goals simp [localStep, Function.update_of_ne, h3, h9, h7, hm, digits, Nat.add_assoc]

theorem value_run (code : Mounted P p (valueBlock ρ ia p)) (hp : c.pc = p)
    (hi : ia < ρ) (hz : c.registers (ρ + 7) = 0) (hb : c.registers (ρ + 12) = b)
    (coins : List Bool) (O : Bits b → Bits k) :
    ∃ d, Goes P coins O c d (2 + b * 8 + 1 + 1) ∧ d.pc = p + 10 ∧ Scratch ρ c d ∧
      d.memory = c.memory ∧
      d.registers (ρ + 7) = address (readBlock c.memory (c.registers ia) b) := by
  obtain ⟨d, g, hd, hs, hm, h3, -, h7⟩ := value_prefix code hp hi hz hb coins O b le_rfl
  have hw := (hs.read (by omega : ρ + 10 ≤ ρ + 12)).trans hb
  have g₀ := g.trans (Goes.one code.tail.tail.head trivial hd)
  have g₁ := g₀.trans (Goes.jump (dest := p + 10) code.tail.tail.tail.head (congrArg Nat.succ hd)
    (by simp [localStep, h3, hw]))
  refine ⟨_, g₁, rfl, hs.chain ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, hm, ?_⟩
  · intro u hu _ _ _; exact Function.update_of_ne hu _ _
  · simp [localStep, Function.update_of_ne, address_read, h7]

theorem copy_prefix (code : Mounted P p (copyBlock ρ γ oa p)) (hp : c.pc = p)
    (ho : oa < ρ) (ha : c.bank.1 < γ) (hk : c.registers (ρ + 13) = k)
    (coins : List Bool) (O : Bits b → Bits k) (j : ℕ) (hj : j ≤ k) :
    ∃ d, Goes P coins O c d (2 + j * 7) ∧ d.pc = p + 2 ∧ Scratch ρ c d ∧
      d.registers (ρ + 3) = j ∧ d.registers (ρ + 9) = c.registers oa + j ∧
      d.memory = writeBlock c.memory (c.registers oa)
        (readBlock (c.banks (γ + 1, c.registers (ρ + 11))).memory 0 j) := by
  induction j with
  | zero =>
    have g := Goes.one (coins := coins) (O := O) code.head trivial hp
    have g' := g.trans (Goes.one code.tail.head trivial (congrArg Nat.succ hp))
    refine ⟨_, g', congrArg (· + 2) hp, ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    · intro u _ h3 _ h9
      simp [localStep, Function.update_of_ne h3, Function.update_of_ne h9]
    · simp [localStep, Function.update_of_ne]
    · simp [localStep, Function.update_of_ne (show oa ≠ ρ + 3 by omega)]
    · funext j; simp [localStep, writeBlock]
  | succ j ih =>
    obtain ⟨d, g, hd, hs, h3, h9, hm⟩ := ih (by omega)
    have hw := (hs.read (by omega : ρ + 10 ≤ ρ + 13)).trans hk
    have g₀ := g.trans (Goes.one code.tail.tail.head trivial hd)
    have g₁ := g₀.trans (Goes.jump (dest := p + 4) code.tail.tail.tail.head (congrArg Nat.succ hd)
      (by simp [localStep, h3, hw, show j < k from hj]))
    have g₂ := g₁.trans (Goes.one code.tail.tail.tail.tail.head trivial rfl)
    have g₃ := g₂.trans (Goes.one code.tail.tail.tail.tail.tail.head trivial rfl)
    have g₄ := g₃.trans (Goes.one code.tail.tail.tail.tail.tail.tail.head trivial rfl)
    have g₅ := g₄.trans (Goes.one code.tail.tail.tail.tail.tail.tail.tail.head trivial rfl)
    have g₆ := g₅.trans (Goes.goto code.tail.tail.tail.tail.tail.tail.tail.tail.head rfl)
    rw [show 2 + (j + 1) * 7 = 2 + j * 7 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    refine ⟨_, g₆, rfl, hs.chain ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    · intro u hu1 hu3 hu7 hu9
      simp [localStep, Function.update_of_ne hu1, Function.update_of_ne hu3,
        Function.update_of_ne hu9]
    · simp [localStep, Function.update_of_ne, h3]
    · simp [localStep, Function.update_of_ne, h9, Nat.add_assoc]
    · have hn : (γ + 1, c.registers (ρ + 11)) ≠ c.bank := by
        intro he; rw [← he] at ha; simp at ha
      have boolVal (x : Bool) : ((if x then 1 else 0 : ℕ) != 0) = x := by cases x <;> rfl
      rw [← extend_write]
      simp [localStep, Function.update_of_ne, getBank, hs.read (by omega : ρ + 10 ≤ ρ + 11),
        hs.bank, hs.banks, hn, h3, h9, hm, boolVal]

theorem copy_run (code : Mounted P p (copyBlock ρ γ oa p)) (hp : c.pc = p)
    (ho : oa < ρ) (ha : c.bank.1 < γ) (hk : c.registers (ρ + 13) = k)
    (coins : List Bool) (O : Bits b → Bits k) :
    ∃ d, Goes P coins O c d (2 + k * 7 + 1 + 1) ∧ d.pc = p + 9 ∧ Scratch ρ c d ∧
      d.memory = writeBlock c.memory (c.registers oa)
        (readBlock (c.banks (γ + 1, c.registers (ρ + 11))).memory 0 k) := by
  obtain ⟨d, g, hd, hs, h3, -, hm⟩ := copy_prefix code hp ho ha hk coins O k le_rfl
  have hw := (hs.read (by omega : ρ + 10 ≤ ρ + 13)).trans hk
  have g₀ := g.trans (Goes.one code.tail.tail.head trivial hd)
  have g₁ := g₀.trans (Goes.jump (dest := p + 9) code.tail.tail.tail.head (congrArg Nat.succ hd)
    (by simp [localStep, h3, hw]))
  refine ⟨_, g₁, rfl, hs.chain ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, hm⟩
  intro u hu _ _ _; exact Function.update_of_ne hu _ _

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Handler entry and lazy queries -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework LazySampling

variable {Q b k q ρ γ i a l : ℕ} {ks : Fin Q → Bits k} {tape : Fin q → Bits k}
  {tab : Table (Fin Q × Bits b) (Bits k)} {c d e : Configuration}
  {P ev : Program} {coins : List Bool} {O : Bits b → Bits k}
  {idx ia oa pc ret stop : ℕ} {j : Fin Q} {x : Bits b}

theorem enter_handler (code : Mounted P pc (handlerCode ρ γ ev idx ia oa pc ret stop))
    (hp : d.pc = pc) (h : Inside ρ γ i ks tape a l tab c d) (ha : a < q)
    (hi : idx < ρ) (hj : c.registers idx = j.val) (O : Bits b → Bits k) (coins : List Bool) :
    ∃ e u, Goes P coins O d e u ∧ u ≤ 7 ∧
      e.pc = (if j.val < i then pc + 11 else if j.val = i then pc + 7 else pc + 9) ∧
      e.coinPosition = d.coinPosition ∧ Inside ρ γ i ks tape (a + 1) l tab c e := by
  unfold handlerCode at code
  have start := code.left.left.left.left
  have h0 := Goes.one (coins := coins) (O := O) start.head trivial hp
  have h1 := h0.trans (Goes.one start.tail.head trivial (by simp [localStep, hp]))
  have h2 := h1.trans (Goes.jump (dest := pc + 3) start.tail.tail.head (by simp [localStep, hp])
    (by simp [localStep, Function.update_of_ne, h.budget, h.count, ha]))
  have h3 := h2.trans (Goes.one start.tail.tail.tail.head trivial rfl)
  have he := (h.reg _ hi).trans hj
  have h4 := h3.trans (Goes.jump (dest := if j.val < i then pc + 11 else pc + 5)
    start.tail.tail.tail.tail.head rfl (by
      simp [localStep, Function.update_of_ne (show idx ≠ ρ + 1 by omega),
        Function.update_of_ne (show idx ≠ ρ + 4 by omega), Function.update_of_ne, h.index, he]
      by_cases hlt : j.val < i <;> simp [hlt]))
  by_cases hlt : j.val < i
  · rw [ite_eq_left hlt] at h4 ⊢
    refine ⟨_, _, h4, by decide, rfl, rfl, ?_⟩
    apply h.eqRegs <;> try rfl
    · intro u hu
      simp [localStep, Function.update_of_ne (show u ≠ ρ + 1 by omega),
        Function.update_of_ne (show u ≠ ρ + 4 by omega)]
    all_goals simp [localStep, Function.update_of_ne, h.zero, h.count, h.budget,
      h.index, h.lazyCount,
      h.width, h.height]
  · rw [ite_eq_right hlt] at h4 ⊢
    have h5 := h4.trans (Goes.one start.tail.tail.tail.tail.tail.head trivial rfl)
    have h6 := h5.trans (Goes.jump (dest := if j.val = i then pc + 7 else pc + 9)
      start.tail.tail.tail.tail.tail.tail.head rfl (by
        by_cases heq : j.val = i
        · simp [localStep, Function.update_of_ne (show idx ≠ ρ + 1 by omega),
            Function.update_of_ne (show idx ≠ ρ + 4 by omega),
              Function.update_of_ne, h.index, he, heq]
        · have hgt : i < j.val := by omega
          simp [localStep, Function.update_of_ne (show idx ≠ ρ + 1 by omega),
            Function.update_of_ne (show idx ≠ ρ + 4 by omega),
              Function.update_of_ne, h.index, he, heq, hgt]))
    refine ⟨_, _, h6, by decide, rfl, rfl, ?_⟩
    apply h.eqRegs <;> try rfl
    · intro u hu
      simp [localStep, Function.update_of_ne (show u ≠ ρ + 1 by omega),
        Function.update_of_ne (show u ≠ ρ + 4 by omega)]
    all_goals simp [localStep, Function.update_of_ne, h.zero, h.count, h.budget,
      h.index, h.lazyCount,
      h.width, h.height]

theorem lazy_handler (code : Mounted P pc (handlerCode ρ γ ev idx ia oa pc ret stop))
    (hp : d.pc = pc + 11) (h : Inside ρ γ i ks tape a l tab c d) (hl : l < q)
    (hi : idx < ρ) (hin : ia < ρ) (ho : oa < ρ) (hj : c.registers idx = j.val)
    (hx : readBlock c.memory (c.registers ia) b = x) (O : Bits b → Bits k) (coins : List Bool) :
    let y := (tab (j, x)).getD (tape ⟨l, hl⟩)
    let tab' := if (tab (j, x)).isSome then tab else Function.update tab (j, x) (some y)
    ∃ e u, Goes P coins O d e u ∧ u ≤ 18 + 8 * b + 7 * k ∧ e.pc = ret ∧
      e.coinPosition = d.coinPosition ∧ Inside ρ γ i ks tape a (l + 1) tab' (written c oa y) e := by
  unfold handlerCode at code
  dsimp only at code
  have h₀ := code.left.left.left.left
  have h₁ := code.left.left.left.right
  have h₂ := code.left.left.right
  have h₃ := code.left.right
  have h₄ := code.right
  let d₀ := localStep (.set (ρ + 7) 0) coins d
  have hi₀ : Inside ρ γ i ks tape a l tab c d₀ := by
    apply h.touch <;> try rfl
    intro u hu
    exact Function.update_of_ne (by omega : u ≠ ρ + 7) _ _
  have p₀ : d₀.pc = pc + 12 := congrArg Nat.succ hp
  have g₀ : Goes P coins O d d₀ 1 :=
    Goes.one h₀.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head trivial hp
  obtain ⟨d₁, gv, hp₁, hs, hm, hv⟩ :=
    value_run h₁ p₀ hin (by simp [d₀, localStep]) hi₀.width coins O
  have g₁ := g₀.trans gv
  rw [hi₀.toMatchLow.mem, hi₀.reg _ hin, hx] at hv
  obtain ⟨d₂, u, g₂, hu, hp₂, hpos, hi₂, hy⟩ :=
    table_access h₂ hp₁ (hi₀.scratch hs hm) hi hj hv hl O coins
  obtain ⟨d₃, gc, hp₃, hs₃, hm₃⟩ := copy_run h₃ hp₂ ho hi₂.high hi₂.height coins O
  have g₃ := (g₁.trans g₂).trans gc
  rw [hy] at hm₃
  have hi₃ := hi₂.output ho _ hs₃ hm₃
  have g₄ := g₃.trans (Goes.one h₄.head trivial hp₃)
  have g₅ := g₄.trans (Goes.goto h₄.tail.head (congrArg Nat.succ hp₃))
  refine ⟨_, _, g₅, ?_, rfl, hs₃.pos.trans (hpos.trans hs.pos), ?_⟩
  · omega
  · apply hi₃.eqRegs <;> try rfl
    · intro u hu
      exact Function.update_of_ne (by omega : u ≠ ρ + 10) _ _
    all_goals simp [localStep, Function.update_of_ne, hi₃.zero, hi₃.count, hi₃.budget,
      hi₃.index, hi₃.lazyCount, hi₃.width, hi₃.height]

end Cslib.Crypto.SeveralIndependentKeys

/-! ## All three kinds of query -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework LazySampling

variable {Q b k q ρ γ i a l : ℕ} {ks : Fin Q → Bits k} {tape : Fin q → Bits k}
  {tab : Table (Fin Q × Bits b) (Bits k)} {c d e : Configuration}
  {P ev : Program} {coins : List Bool} {O : Bits b → Bits k}
  {idx ia oa pc ret stop : ℕ} {j : Fin Q} {x : Bits b}
  {n T : ℕ} {F : Bits k → Bits b → Bits k}

theorem direct_handler (code : Mounted P pc (handlerCode ρ γ ev idx ia oa pc ret stop))
    (hp : d.pc = pc + 7) (h : Inside ρ γ i ks tape a l tab c d)
    (hin : ia < ρ) (ho : oa < ρ) (hx : readBlock c.memory (c.registers ia) b = x)
    (O : Bits b → Bits k) (coins : List Bool) :
    ∃ e, Goes P coins O d e 2 ∧ e.pc = ret ∧ e.coinPosition = d.coinPosition ∧
      Inside ρ γ i ks tape a l tab (written c oa (O x)) e := by
  unfold handlerCode at code
  have start := code.left.left.left.left.tail.tail.tail.tail.tail.tail.tail
  have g := Goes.query (coins := coins) (O := O) start.head hp h.zero
  refine ⟨_, g.trans (Goes.goto start.tail.head rfl), rfl, rfl, ?_⟩
  apply h.output ho _
  · exact ⟨fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [h.toMatchLow.mem, h.reg _ hin, hx]

theorem eval_handler (code : Mounted P pc (handlerCode ρ γ ev idx ia oa pc ret stop))
    (hp : d.pc = pc + 9) (h : Inside ρ γ i ks tape a l tab c d)
    (hi : idx < ρ) (hin : ia < ρ) (ho : oa < ρ) (hj : c.registers idx = j.val)
    (hx : readBlock c.memory (c.registers ia) b = x) (O : Bits b → Bits k) (coins : List Bool)
    (hn : c.parameter = n) (hev : EvaluatesWithin ev n b k T F) :
    ∃ e u, Goes P coins O d e u ∧ u ≤ 2 + b + 2 * k + T ∧ e.pc = ret ∧
      e.coinPosition = d.coinPosition ∧
        Inside ρ γ i ks tape a l tab (written c oa (F (ks j) x)) e := by
  unfold handlerCode at code
  have start := code.left.left.left.left.tail.tail.tail.tail.tail.tail.tail.tail.tail
  obtain ⟨evc, ht, hval, hrun⟩ := evaluatesWithin_run hev (ks j) x
  have hg := Goes.evaluate (O := O) (coins := coins) { evc with coinPosition := d.coinPosition }
    start.head hp (by
      have hne : (γ, j.val) ≠ d.bank := by
        have := h.high
        intro he; rw [← he] at this; exact lt_irrefl _ this
      simp only [h.param, hn, h.reg _ hi, hj, getBank, hne, ↓reduceIte, h.zero,
        h.keys, h.toMatchLow.mem, h.reg _ hin, hx]
      exact hrun coins d.coinPosition evc.steps le_rfl)
  refine ⟨_, _, hg.trans (Goes.goto start.tail.head rfl), by dsimp only; omega, rfl, rfl, ?_⟩
  apply h.output ho _
  · exact ⟨fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [hval]

theorem handle (code : Mounted P pc (handlerCode ρ γ ev idx ia oa pc ret stop))
    (hp : d.pc = pc) (h : Inside ρ γ i ks tape a l tab c d) (ha : a < q) (hl : l ≤ a)
    (hi : idx < ρ) (hin : ia < ρ) (ho : oa < ρ) (hj : c.registers idx = j.val)
    (hx : readBlock c.memory (c.registers ia) b = x) (O : Bits b → Bits k) (coins : List Bool)
    (hn : c.parameter = n) (hev : EvaluatesWithin ev n b k T F) :
    ∃ e u l' tab' y, Goes P coins O d e u ∧ u ≤ overhead b k T ∧ e.pc = ret ∧
      e.coinPosition = d.coinPosition ∧ Inside ρ γ i ks tape (a + 1) l' tab' (written c oa y) e ∧
      l' ≤ a + 1 ∧ ∀ g : Bits k → OracleComp (Fin Q × Bits b) (Bits k) (Option Configuration),
      plantRun F i ks tape O l tab (.liftBind (j, x) g) = plantRun F i ks tape O l' tab' (g y) := by
  obtain ⟨d₁, v, g, hv, hp₁, hpos, h₁⟩ := enter_handler code hp h ha hi hj O coins
  by_cases hlt : j.val < i
  · rw [ite_eq_left hlt] at hp₁
    have hq : l < q := by omega
    obtain ⟨e, u, ge, hu, hpe, hpos', h₂⟩ := lazy_handler code hp₁ h₁ hq hi hin ho hj hx O coins
    refine ⟨e, _, _, _, _, g.trans ge, by unfold overhead; omega,
      hpe, hpos'.trans hpos, h₂, by omega, ?_⟩
    intro cont
    cases hh : tab (j, x) <;> rw [plantRun] <;> simp [hlt, hh, hq]
  · rw [ite_eq_right hlt] at hp₁
    by_cases heq : j.val = i
    · rw [ite_eq_left heq] at hp₁
      obtain ⟨e, ge, hpe, hpos', h₂⟩ := direct_handler code hp₁ h₁ hin ho hx O coins
      refine ⟨e, _, _, _, _, g.trans ge, by unfold overhead; omega,
        hpe, hpos'.trans hpos, h₂, by omega, ?_⟩
      intro cont
      rw [plantRun]; simp [heq]
    · rw [ite_eq_right heq] at hp₁
      obtain ⟨e, u, ge, hu, hpe, hpos', h₂⟩ :=
        eval_handler code hp₁ h₁ hi hin ho hj hx O coins hn hev
      refine ⟨e, _, _, _, _, g.trans ge, by unfold overhead; omega,
        hpe, hpos'.trans hpos, h₂, by omega, ?_⟩
      intro cont
      rw [plantRun]; simp [hlt, heq]

end Cslib.Crypto.SeveralIndependentKeys

/-! ## One relocated instruction -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework LazySampling

structure Sync {Q b k q : ℕ} (A : Program) (S n i : ℕ) (pre : List Bool)
    (ks : Fin Q → Bits k) (tape : Fin q → Bits k) (a l : ℕ)
    (tab : Table (Fin Q × Bits b) (Bits k)) (c d : Configuration) : Prop
    extends Inside (regBase A) (regionBase A) i ks tape a l tab c d where
  pc : d.pc = S + min c.pc A.length
  pos : d.coinPosition = pre.length + c.coinPosition
  parameter : c.parameter = n

variable {Q b k q i a l n S : ℕ} {ks : Fin Q → Bits k} {tape : Fin q → Bits k}
  {tab : Table (Fin Q × Bits b) (Bits k)} {c d e : Configuration}
  {A P ev : Program} {pre coins : List Bool} {O : Bits b → Bits k}
  {idx ia oa reg ka : ℕ} {H : ℕ → ℕ} {ins : Instruction}

theorem Sync.here (h : Sync A S n i pre ks tape a l tab c d) (hp : c.pc < A.length) :
    d.pc = S + c.pc := by rw [h.pc, min_eq_left hp.le]

theorem localStep_param (ins : Instruction) (coins : List Bool) (c : Configuration) :
    (localStep ins coins c).parameter = c.parameter := by
  cases ins <;> simp only [localStep, putBank] <;> split <;> rfl

theorem relocated_local (hl : IsLocal ins) :
    IsLocal (relocate S A.length (regBase A) H c.pc ins) := by
  cases ins <;> trivial

theorem Sync.local_step (h : Sync A S n i pre ks tape a l tab c d) (hp : c.pc < A.length)
    (hi : ins ∈ A) (hl : IsLocal ins) (H : ℕ → ℕ) (coins : List Bool) :
    Sync A S n i pre ks tape a l tab (localStep ins coins c)
      (localStep (relocate S A.length (regBase A) H c.pc ins) (pre ++ coins) d) := by
  obtain ⟨hr, hg⟩ := bounds_of_mem hi
  by_cases hs : Straight ins
  · have he : relocate S A.length (regBase A) H c.pc ins = ins := by
      cases ins <;> first | rfl | exact hs.elim
    rw [he]
    refine ⟨⟨h.toMatchLow.step ins pre coins h.pos hr hg,
      h.toStore.step hr hg h.toInside.high _⟩, ?_, ?_, ?_⟩
    · rw [localStep_pc hs, localStep_pc hs, h.here hp,
        min_eq_left (show c.pc + 1 ≤ A.length from hp), Nat.add_assoc]
    · rw [localStep_coinPosition, localStep_coinPosition, h.pos, Nat.add_assoc]
    · rw [localStep_param, h.parameter]
  · obtain ⟨r, z, nz, rfl⟩ : ∃ r z nz, ins = .branch r z nz := by
      cases ins <;> first | exact hl.elim | exact (hs trivial).elim | exact ⟨_, _, _, rfl⟩
    have hu : r < regBase A := hr
    refine ⟨⟨⟨h.reg, h.data, h.bank, h.active, h.banks, h.param⟩,
      h.toStore.keep (fun _ _ => rfl) (fun _ _ => rfl)⟩, ?_, h.pos, h.parameter⟩
    simp only [relocate, localStep, h.reg _ hu]
    split <;> split <;> omega

def returned (c evc : Configuration) (b k oa : ℕ) : Configuration :=
  { c with
    pc := c.pc + 1
    steps := c.steps + (1 + b + 2 * k) + evc.steps
    coinPosition := evc.coinPosition
    memory := writeBlock c.memory (c.registers oa) (readBlock evc.memory 0 k) }

theorem Sync.call (h : Sync A S n i pre ks tape a l tab c d) (hp : c.pc < A.length)
    (hi : Instruction.evaluate ev reg idx ka ia oa ∈ A)
    (fetch : P.getD (S + c.pc) .halt = .evaluate ev reg idx ka ia oa)
    {fuel : ℕ} (he : (execute ev 0 b k coins fuel
      { initial c.parameter 0 b k (writeBlock (writeBlock (fun _ => false) 0
        (readBlock (getBank c (reg, c.registers idx)).memory (c.registers ka) k)) k
        (readBlock c.memory (c.registers ia) b)) with coinPosition := c.coinPosition }).run
        (fun query => Fin.elim0 query.1) = some e) (O : Bits b → Bits k) :
    ∃ d', Goes P (pre ++ coins) O d d' (1 + b + 2 * k + e.steps) ∧
      Sync A S n i pre ks tape a l tab (returned c e b k oa) d' := by
  obtain ⟨hr, hg⟩ := bounds_of_mem hi
  simp only [regBoundOf, regionBoundOf] at hr hg
  have he' := run_execute_offset pre _ _ _ _ _ _ _ he
  have he'' := (run_execute_steps _ _ _ _ _ _ _ he').2.2 e.steps (by simp [initial])
  have go := Goes.evaluate (coins := pre ++ coins) (O := O)
    { e with coinPosition := pre.length + e.coinPosition } fetch (h.here hp) (by
      simp only [h.reg _ (by omega : idx < regBase A), h.reg _ (by omega : ka < regBase A),
        h.reg _ (by omega : ia < regBase A), h.param, h.toMatchLow.mem,
        h.toMatchLow.get (reg, c.registers idx) hg, h.pos]
      exact he'')
  refine ⟨_, go, ⟨⟨⟨h.reg, ?_, h.bank, h.active, h.banks, h.param⟩,
    h.toStore.keep (fun _ _ => rfl) (fun _ _ => rfl)⟩, ?_, rfl, h.parameter⟩⟩
  · simp only [returned, h.toMatchLow.mem, h.toMatchLow.words, h.reg oa (by omega)]
  · simp only [returned, min_eq_left (show c.pc + 1 ≤ A.length from hp), Nat.add_assoc]

variable {start : Program}

theorem body_fetch (hp : c.pc < A.length) (hi : A.getD c.pc .halt = ins) :
    (assemble A ev start).getD (start.length + c.pc) .halt =
      relocate start.length A.length (regBase A)
        (fun p => start.length + A.length + 1 + p * handlerLength) c.pc ins := by
  rw [assembled_body hp]
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] using
    congrArg (relocate start.length A.length (regBase A)
      (fun p => start.length + A.length + 1 + p * handlerLength) c.pc) hi

theorem Sync.ask {T : ℕ} {F : Bits k → Bits b → Bits k}
    (h : Sync A start.length n i pre ks tape a l tab c d) (hp : c.pc < A.length)
    (hi : A.getD c.pc .halt = .query idx ia oa) (hj : c.registers idx < Q)
    (hl : l ≤ a) (ha : a < q) (hev : EvaluatesWithin ev n b k T F)
    (O : Bits b → Bits k) (coins : List Bool) :
    ∃ e u l' tab' y, Goes (assemble A ev start) (pre ++ coins) O d e u ∧
      u ≤ 1 + overhead b k T ∧
      Sync A start.length n i pre ks tape (a + 1) l' tab' (written c oa y) e ∧
      l' ≤ a + 1 ∧ ∀ g : Bits k → OracleComp (Fin Q × Bits b) (Bits k) (Option Configuration),
      plantRun F i ks tape O l tab
        (.liftBind (⟨c.registers idx, hj⟩, readBlock c.memory (c.registers ia) b) g) =
        plantRun F i ks tape O l' tab' (g y) := by
  have hi' : A[c.pc] = .query idx ia oa := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] using hi
  have hr := (bounds_of_mem (hi' ▸ List.getElem_mem hp : Instruction.query idx ia oa ∈ A)).1
  simp only [regBoundOf] at hr
  have fetch := body_fetch (start := start) (ev := ev) hp hi
  rw [relocate] at fetch
  have g := Goes.goto (coins := pre ++ coins) (O := O) fetch (h.here hp)
  let d₁ := { d with
    pc := start.length + A.length + 1 + c.pc * handlerLength
    steps := d.steps + 1 }
  have hh : Inside (regBase A) (regionBase A) i ks tape a l tab c d₁ := by
    apply h.toInside.touch <;> intros <;> rfl
  obtain ⟨e, u, l', tab', y, go, hu, hpe, hpos, he, hl', hg⟩ :=
    handle (j := ⟨_, hj⟩) (mounted_handler (start := start) hp hi) rfl
        hh ha hl (by omega) (by omega)
      (by omega) rfl rfl O (pre ++ coins) h.parameter hev
  exact ⟨e, _, l', tab', y, g.trans go, by omega,
    ⟨he, by rw [hpe]; simp [written, min_eq_left (show c.pc + 1 ≤ A.length from hp),
      Nat.add_assoc], hpos.trans h.pos, h.parameter⟩, hl', hg⟩

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Whole executions -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework LazySampling

variable {Q b k q i n T : ℕ} {ks : Fin Q → Bits k} {tape : Fin q → Bits k}
  {A P ev : Program} {pre coins : List Bool} {O : Bits b → Bits k}
  {F : Bits k → Bits b → Bits k}

def Finishes (P : Program) (pre coins : List Bool) (O : Bits b → Bits k)
    (d cf : Configuration) (fuel : ℕ) : Prop :=
  ∃ df, (execute P 1 b k (pre ++ coins) fuel d).run (fun p => O p.2) = some df ∧
    df.coinPosition = pre.length + cf.coinPosition ∧ df.memory = cf.memory

theorem Goes.finish {c d cf : Configuration} {u f : ℕ} (g : Goes P (pre ++ coins) O c d u)
    (hu : u ≤ f) (h : Finishes P pre coins O d cf (f - u)) : Finishes P pre coins O c cf f := by
  obtain ⟨df, hd, hp⟩ := h
  refine ⟨df, ?_, hp⟩
  rw [← g, Nat.sub_add_cancel hu] at hd
  exact hd

theorem run_body {start : Program} (hev : EvaluatesWithin ev n b k T F) (pre coins : List Bool)
    (O : Bits b → Bits k) (cf : Configuration) (lf : ℕ) (tf : Table (Fin Q × Bits b) (Bits k)) :
    ∀ (t m a l : ℕ) (tab : Table (Fin Q × Bits b) (Bits k)) (c d : Configuration) (fuel : ℕ),
    Sync A start.length n i pre ks tape a l tab c d → l ≤ a → a + m ≤ q →
    t + m * overhead b k T ≤ fuel →
    FreeM.IsQueryBounded m (execute A Q b k coins t c) →
    plantRun F i ks tape O l tab (execute A Q b k coins t c) = some (some cf, lf, tf) →
    Finishes (assemble A ev start) pre coins O d cf fuel := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro m a l tab c d fuel h hl hm hf hq hr
  by_cases hhalt : A.getD c.pc .halt = .halt
  · rw [execute] at hr
    simp only [hhalt, plantRun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -, -⟩ := hr
    have halt : (assemble A ev start).getD d.pc .halt = .halt := by
      by_cases hp : c.pc < A.length
      · rw [h.here hp, body_fetch hp hhalt]; rfl
      · rw [h.pc, min_eq_right (by omega), assembled_halt]
    refine ⟨d, ?_, h.pos, h.toMatchLow.mem⟩
    rw [execute]
    simp only [halt, OracleComp.run]
  have hp : c.pc < A.length := by
    by_contra! hz
    exact hhalt (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hz])
  have hmem : A.getD c.pc .halt ∈ A := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    exact List.getElem_mem hp
  cases t with
  | zero =>
    rw [execute] at hr
    split at hr
    · contradiction
    · simp [plantRun] at hr
  | succ t =>
    by_cases hlocal : IsLocal (A.getD c.pc .halt)
    · rw [execute_local rfl hlocal] at hr hq
      have fetch := body_fetch (ev := ev) (start := start) hp rfl
      have g := Goes.one (coins := pre ++ coins) (O := O) fetch (relocated_local hlocal) (h.here hp)
      exact g.finish (by omega) (ih t (by omega) m a l tab _ _ _
        (h.local_step hp hmem hlocal _ coins) hl hm (by omega) hq hr)
    have hcases : (∃ idx ia oa, A.getD c.pc .halt = .query idx ia oa) ∨
        ∃ ev reg idx ka ia oa, A.getD c.pc .halt = .evaluate ev reg idx ka ia oa := by
      generalize A.getD c.pc .halt = ins at hhalt hlocal ⊢
      cases ins <;> first | contradiction | exact (hlocal trivial).elim |
        exact .inl ⟨_, _, _, rfl⟩ | exact .inr ⟨_, _, _, _, _, _, rfl⟩
    rcases hcases with ⟨idx, ia, oa, hins⟩ | ⟨sub, reg, idx, ka, ia, oa, hins⟩
    · rw [execute] at hr hq
      simp only [hins] at hr hq
      split at hr
      · rename_i hj
        rw [dite_eq_left hj] at hq
        cases m with
        | zero => exact hq.elim
        | succ m =>
          obtain ⟨e, u, l', tab', y, g, hu, he, hl', hg⟩ :=
            h.ask (start := start) hp hins hj hl (by omega) hev O coins
          rw [hg] at hr
          rw [Nat.succ_mul] at hf
          exact g.finish (by omega) (ih t (by omega) m (a + 1) l' tab' _ _ _ he hl'
            (by omega) (by omega) (hq y) hr)
      · simp [plantRun] at hr
    · have fetch := body_fetch (ev := ev) (start := start) hp hins
      rw [hins] at hmem
      rw [execute] at hr hq
      simp only [hins] at hr hq
      split at hr
      · rename_i ht
        rw [ite_eq_left ht] at hq
        split at hr
        · simp [plantRun] at hr
        · rename_i e he
          rw [he] at hq
          obtain ⟨d', g, hd'⟩ := h.call hp hmem fetch he O
          have hb := (run_execute_steps _ _ _ _ _ _ _ he).2.1
          simp only [initial] at hb
          exact g.finish (by omega) (ih (t + 1 - (1 + b + 2 * k) - e.steps) (by omega)
            m a l tab _ _ _ hd' hl hm (by omega) hq hr)
      · simp [plantRun] at hr

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Correctness with prescribed tapes -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.PRF Cslib.Crypto.Framework LazySampling

variable {Q b k q r i n t T : ℕ} {A ev : Program} {F : Bits k → Bits b → Bits k}

def coinPre (z : Bits (Q * k + q * k + r)) : List Bool :=
  List.ofFn fun j : Fin (Q * k + q * k) => z (Fin.castAdd r j)

theorem coinPre_length (z : Bits (Q * k + q * k + r)) : (coinPre z).length = Q * k + q * k :=
  List.length_ofFn

theorem coinPre_append (z : Bits (Q * k + q * k + r)) :
    List.ofFn z = coinPre z ++ List.ofFn (coinSplit Q k q r z).2.1 := by
  rw [List.ofFn_add]
  rfl

theorem read_coin (z : Bits r) (u : Fin r) : (List.ofFn z).getD u.val false = z u := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  simp

theorem key_coin (z : Bits (Q * k + q * k + r)) (j : Fin Q) (l : Fin k) :
    (List.ofFn z).getD (j.val * k + l.val) false = (coinSplit Q k q r z).1 j l := by
  let u := Fin.castAdd r (Fin.castAdd (q * k) (finProdFinEquiv (j, l)))
  have hu : j.val * k + l.val = u.val := by simp [u, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [hu, read_coin]
  rfl

theorem answer_coin (z : Bits (Q * k + q * k + r)) (j : Fin q) (l : Fin k) :
    (List.ofFn z).getD (Q * k + j.val * k + l.val) false = (coinSplit Q k q r z).2.2 j l := by
  let u := Fin.castAdd r (Fin.natAdd (Q * k) (finProdFinEquiv (j, l)))
  have hu : Q * k + j.val * k + l.val = u.val := by
    simp [u, finProdFinEquiv, Nat.mul_comm]; omega
  rw [hu, read_coin]
  rfl

theorem sync_start (z : Bits (Q * k + q * k + r)) :
    Sync A (setupLength Q k q) n i (coinPre z) (coinSplit Q k q r z).1 (coinSplit Q k q r z).2.2
      0 0 (Table.empty : Table (Fin Q × Bits b) (Bits k)) (initial n Q b k)
      (prepared n Q b k q i (regBase A) (regionBase A) (List.ofFn z)) := by
  have hγ : 0 < regionBase A := Nat.le_add_right _ _
  have h := ready n Q b k q i (regBase A) (regionBase A) (List.ofFn z) (Nat.le_add_right _ _) hγ
  refine ⟨⟨⟨h.reg, h.data, h.active, hγ, ?_, h.param⟩,
    ⟨h.zero, h.count, h.budget, h.index, h.lazyCount, h.width, h.height, ?_, ?_, ?_⟩⟩, ?_, ?_, rfl⟩
  · intro u hu
    exact h.empty u (by omega) (by omega)
  · intro j; funext l
    simp only [readBlock, Nat.zero_add, h.keys _ j.isLt _ l.isLt, key_coin]
  · intro j; funext l
    simp only [readBlock, Nat.zero_add, h.answers _ j.isLt _ l.isLt, answer_coin]
  · intro p
    rw [lookup, h.empty _ (by dsimp; omega) (by dsimp; omega)]
    rfl
  · simp [initial, h.pc]
  · rw [h.pos, coinPre_length]; rfl

theorem bounded_of_bind {X Y α β : Type*} (f : α → OracleComp X Y β) :
    ∀ {m : ℕ} (c : OracleComp X Y α), FreeM.IsQueryBounded m (PFunctor.FreeM.bind c f) →
      FreeM.IsQueryBounded m c
  | _, .pure _, _ => trivial
  | 0, .liftBind _ _, h => h.elim
  | _ + 1, .liftBind _ g, h => fun y => bounded_of_bind f (g y) (h y)

theorem plant_correct (hk : 0 < k) (hi : i < Q)
    (hev : EvaluatesWithin ev n b k T F) (hrun : RunsWithin A n Q b k r t)
    (hq : QueryBounded A n Q b k r t q) (z : Bits (Q * k + q * k + r)) (O : Bits b → Bits k) :
    ∃ d, (execute (plantProgram A ev Q k q i) 1 b k (List.ofFn z)
      (t + 64 * simulationCost Q b k q T) (initial n 1 b k)).run (fun p => O p.2) = some d ∧
      d.coinPosition ≤ Q * k + q * k + r ∧ d.memory 0 =
        (multiKeyReduction F q (denote A n Q b k r t) i (coinSplit Q k q r z)).run O := by
  let s := coinSplit Q k q r z
  let C := execute A Q b k (List.ofFn s.2.1) t (initial n Q b k)
  have hb : FreeM.IsQueryBounded q C := bounded_of_bind _ _ (hq s.2.1)
  have hn := plantRun_ne_none F i s.1 s.2.2 O C 0 Table.empty hb (by omega)
  obtain ⟨⟨result, lf, tf⟩, hr⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨W, -, hw⟩ := plantRun_consistent _ _ _ _ _ _ _ _ _ _ _ hr
  obtain ⟨cf, hf, hpos⟩ := hrun s.2.1 (multiKeyPlantOracle F i O s.1 W)
  have eq : result = some cf := hw.symm.trans hf
  rw [eq] at hr
  have hc := cost_bound (q := q) (b := b) (T := T) hk (Nat.zero_lt_of_lt hi)
  change setupLength Q k q + q * overhead b k T ≤ _ at hc
  have hs := sync_start (A := A) (n := n) (i := i) (b := b) z
  rw [coinPre_append z, ← length_setupCode (regBase A) (regionBase A) Q k q i] at hs
  obtain ⟨d, hd, hdpos, hmem⟩ :=
    run_body (start := setupCode (regBase A) (regionBase A) Q k q i) hev
      (coinPre z) (List.ofFn s.2.1) O cf lf tf
    t q 0 0 Table.empty _ _ (t + 64 * simulationCost Q b k q T - setupLength Q k q) hs
    le_rfl (by omega) (by omega) hb hr
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [prepared_execute (by omega), coinPre_append]
    exact hd
  · rw [hdpos, coinPre_length]; omega
  · rw [hmem]
    unfold multiKeyReduction denote
    rw [run_multiKeyPlant_bind]
    erw [hr]
    rfl

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Sampling with variable lengths -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.Framework LazySampling

variable {ρ γ b k p R Q q r n : ℕ} {P : Program} {c d : Configuration}

theorem digits_bound (s : ℕ → Bool) (j : ℕ) : digits s j < 2 ^ j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih => rw [digits, pow_succ]; split <;> omega

noncomputable def drawEquiv (w : ℕ) : Bits w ≃ Fin (2 ^ w) :=
  Equiv.ofBijective (fun x => ⟨address x, digits_bound _ _⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => address_injective (congrArg Fin.val h), by simp [Bits]⟩)

def drawCode (ρ p : ℕ) : Program :=
  [.set (ρ + 6) 0, .set (ρ + 2) 0, .less (ρ + 1) (ρ + 2) (ρ + 14),
    .branch (ρ + 1) (p + 9) (p + 4), .coin (ρ + 1), .add (ρ + 6) (ρ + 6),
    .add (ρ + 6) (ρ + 1), .succ (ρ + 2), .branch ρ (p + 2) (p + 2)]

structure DrawFrame (ρ : ℕ) (c d : Configuration) : Prop where
  active : d.bank = c.bank
  data : d.toMemoryBank = c.toMemoryBank
  param : d.parameter = c.parameter
  banks : d.banks = c.banks
  reg : ∀ u, u ≠ ρ + 1 → u ≠ ρ + 2 → u ≠ ρ + 6 → d.registers u = c.registers u

theorem draw_run {w : ℕ} (code : Mounted P p (drawCode ρ p)) (hp : c.pc = p)
    (hz : c.coinPosition = 0) (hw : c.registers (ρ + 14) = w) (s : Bits w) (rest : List Bool)
    (O : Bits b → Bits k) : ∃ d, Goes P (List.ofFn s ++ rest) O c d (2 + w * 7 + 1 + 1) ∧
      d.pc = p + 9 ∧ DrawFrame ρ c d ∧ d.coinPosition = w ∧ d.registers (ρ + 6) = address s := by
  let coins := List.ofFn s ++ rest
  let bits := fun l => if hl : l < w then s ⟨l, hl⟩ else false
  have run (j : ℕ) (hj : j ≤ w) : ∃ d, Goes P coins O c d (2 + j * 7) ∧ d.pc = p + 2 ∧
      DrawFrame ρ c d ∧ d.coinPosition = j ∧ d.registers (ρ + 2) = j ∧
      d.registers (ρ + 6) = digits bits j := by
    induction j with
    | zero =>
      have g := Goes.one (coins := coins) (O := O) code.head trivial hp
      have g' := g.trans (Goes.one code.tail.head trivial (congrArg Nat.succ hp))
      refine ⟨_, g', congrArg (· + 2) hp, ⟨rfl, rfl, rfl, rfl, ?_⟩, hz, ?_, ?_⟩
      · intro u _ h2 h6; simp [localStep, Function.update_of_ne h2, Function.update_of_ne h6]
      all_goals simp [localStep, digits, Function.update_of_ne]
    | succ j ih =>
      obtain ⟨d, g, hd, hs, hm, h2, h6⟩ := ih (by omega)
      have hw' := (hs.reg (ρ + 14) (by omega) (by omega) (by omega)).trans hw
      have hc : coins.getD d.coinPosition false = bits j := by
        have hj' : j < w := hj
        unfold coins
        rw [hm, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj'),
          ← List.getD_eq_getElem?_getD, read_coin s ⟨j, hj'⟩]
        simp [bits, hj']
      have g₀ := g.trans (Goes.one code.tail.tail.head trivial hd)
      have g₁ := g₀.trans (Goes.jump (dest := p + 4) code.tail.tail.tail.head (congrArg Nat.succ hd)
        (by simp [localStep, h2, hw', show j < w from hj]))
      have g₂ := g₁.trans (Goes.one code.tail.tail.tail.tail.head trivial rfl)
      have g₃ := g₂.trans (Goes.one code.tail.tail.tail.tail.tail.head trivial rfl)
      have g₄ := g₃.trans (Goes.one code.tail.tail.tail.tail.tail.tail.head trivial rfl)
      have g₅ := g₄.trans (Goes.one code.tail.tail.tail.tail.tail.tail.tail.head trivial rfl)
      have g₆ := g₅.trans (Goes.goto code.tail.tail.tail.tail.tail.tail.tail.tail.head rfl)
      rw [show 2 + (j + 1) * 7 = 2 + j * 7 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      refine ⟨_, g₆, rfl, ⟨hs.active, hs.data, hs.param, hs.banks, ?_⟩,
        congrArg Nat.succ hm, ?_, ?_⟩
      · intro u h1 h2' h6'
        simp [localStep, Function.update_of_ne h1, Function.update_of_ne h2',
          Function.update_of_ne h6', hs.reg _ h1 h2' h6']
      · simp [localStep, Function.update_of_ne, h2]
      · simp only [localStep, Function.update_self, hc]
        simp [Function.update_of_ne, h6, digits]
  obtain ⟨d, g, hd, hs, hm, h2, h6⟩ := run w le_rfl
  have hw' := (hs.reg (ρ + 14) (by omega) (by omega) (by omega)).trans hw
  have g₀ := g.trans (Goes.one code.tail.tail.head trivial hd)
  have g₁ := g₀.trans (Goes.jump (dest := p + 9) code.tail.tail.tail.head (congrArg Nat.succ hd)
    (by simp [localStep, h2, hw']))
  refine ⟨_, g₁, rfl, ⟨hs.active, hs.data, hs.param, hs.banks, ?_⟩, hm, ?_⟩
  · intro u h1 h2' h6'
    exact (Function.update_of_ne h1 _ _).trans (hs.reg _ h1 h2' h6')
  · simp [localStep, Function.update_of_ne, h6, address, bits]

-- One region of presampled blocks. R holds the count, ρ + 13 the block width.
def fillCode (ρ γ R p : ℕ) : Program :=
  [.set (ρ + 2) 0, .less (ρ + 1) (ρ + 2) R, .branch (ρ + 1) (p + 12) (p + 3),
    .set (ρ + 3) 0, .less (ρ + 1) (ρ + 3) (ρ + 13), .branch (ρ + 1) (p + 10) (p + 6),
    .coin (ρ + 1), .writeBank γ (ρ + 2) (ρ + 3) (ρ + 1), .succ (ρ + 3),
    .branch ρ (p + 4) (p + 4), .succ (ρ + 2), .branch ρ (p + 1) (p + 1)]

structure Preserves (ρ : ℕ) (c d : Configuration) : Prop where
  active : d.bank = c.bank
  data : d.toMemoryBank = c.toMemoryBank
  param : d.parameter = c.parameter
  reg : ∀ u, u ≤ ρ ∨ ρ + 4 ≤ u → d.registers u = c.registers u

theorem Preserves.trans {e : Configuration} (h : Preserves ρ c d) (g : Preserves ρ d e) :
    Preserves ρ c e :=
  ⟨g.active.trans h.active, g.data.trans h.data, g.param.trans h.param,
    fun _ hu => (g.reg _ hu).trans (h.reg _ hu)⟩

theorem fill_row (code : Mounted P p (fillCode ρ γ R p)) (hp : c.pc = p + 4)
    (hz : c.registers (ρ + 3) = 0) (ha : c.bank.1 < γ) (hw : c.registers (ρ + 13) = k)
    (j : ℕ) (hj : c.registers (ρ + 2) = j) (coins : List Bool) (O : Bits b → Bits k) :
    ∃ d, Goes P coins O c d (k * 6 + 1 + 1) ∧ d.pc = p + 10 ∧ Preserves ρ c d ∧
      d.registers (ρ + 2) = j ∧ d.coinPosition = c.coinPosition + k ∧
      (∀ z, z ≠ (γ, j) → d.banks z = c.banks z) ∧
      ∀ l < k, (d.banks (γ, j)).memory l = coins.getD (c.coinPosition + l) false := by
  have run (u : ℕ) (hu : u ≤ k) : ∃ d, Goes P coins O c d (u * 6) ∧ d.pc = p + 4 ∧
      Preserves ρ c d ∧ d.registers (ρ + 2) = j ∧ d.registers (ρ + 3) = u ∧
      d.coinPosition = c.coinPosition + u ∧ (∀ z, z ≠ (γ, j) → d.banks z = c.banks z) ∧
      ∀ l < u, (d.banks (γ, j)).memory l = coins.getD (c.coinPosition + l) false := by
    induction u with
    | zero => exact ⟨c, fun _ => rfl, hp, ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, hj, hz, rfl,
        fun _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ u ih =>
      obtain ⟨d, g, hd, hs, h2, h3, hm, ho, hbits⟩ := ih (by omega)
      have hw' := (hs.reg (ρ + 13) (by omega)).trans hw
      have hn : (γ, j) ≠ d.bank := by
        rw [hs.active]; intro he; rw [← he] at ha; exact lt_irrefl _ ha
      have g₀ := g.trans (Goes.one code.tail.tail.tail.tail.head trivial hd)
      have g₁ := g₀.trans (Goes.jump (dest := p + 6) code.tail.tail.tail.tail.tail.head
        (congrArg Nat.succ hd) (by simp [localStep, h3, hw', show u < k from hu]))
      have g₂ := g₁.trans (Goes.one code.tail.tail.tail.tail.tail.tail.head trivial rfl)
      have g₃ := g₂.trans (Goes.one code.tail.tail.tail.tail.tail.tail.tail.head trivial rfl)
      have g₄ := g₃.trans (Goes.one code.tail.tail.tail.tail.tail.tail.tail.tail.head trivial
        (by simp [localStep, putBank, Function.update_of_ne, h2, hn]))
      have g₅ := g₄.trans (Goes.goto code.tail.tail.tail.tail.tail.tail.tail.tail.tail.head
        (by simp [localStep, putBank, Function.update_of_ne, h2, hn]))
      rw [show (u + 1) * 6 = u * 6 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
      have boolVal (x : Bool) : ((if x then 1 else 0 : ℕ) != 0) = x := by cases x <;> rfl
      refine ⟨_, g₅, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp (disch := omega) only [localStep, putBank, getBank, Function.update_self,
        Function.update_of_ne, h2, h3, hn, ↓reduceIte, hm, boolVal]
      · refine ⟨hs.active, hs.data, hs.param, ?_⟩
        intro v hv
        simp [Function.update_of_ne (by omega : v ≠ ρ + 1),
          Function.update_of_ne (by omega : v ≠ ρ + 3),
          hs.reg _ hv]
      · omega
      · intro z hz'
        rw [Function.update_of_ne hz', ho z hz']
      · intro l hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · rw [Function.update_of_ne hl.ne, hbits l hl]
        · rw [Function.update_self]
  obtain ⟨d, g, hd, hs, h2, h3, hm, ho, hbits⟩ := run k le_rfl
  have hw' := (hs.reg (ρ + 13) (by omega)).trans hw
  have g₀ := g.trans (Goes.one code.tail.tail.tail.tail.head trivial hd)
  have g₁ := g₀.trans (Goes.jump (dest := p + 10) code.tail.tail.tail.tail.tail.head
    (congrArg Nat.succ hd) (by simp [localStep, h3, hw']))
  refine ⟨_, g₁, rfl, ⟨hs.active, hs.data, hs.param, ?_⟩, ?_, hm, ho, hbits⟩
  · intro v hv
    exact (Function.update_of_ne (by omega : v ≠ ρ + 1) _ _).trans (hs.reg _ hv)
  · simp [localStep, Function.update_of_ne, h2]

def fillCost (m k : ℕ) : ℕ := 1 + m * (6 * k + 7) + 2

structure Filled (ρ γ m k : ℕ) (coins : List Bool) (c d : Configuration) : Prop
    extends Preserves ρ c d where
  pos : d.coinPosition = c.coinPosition + m * k
  other : ∀ z, z.1 ≠ γ ∨ m ≤ z.2 → d.banks z = c.banks z
  bits : ∀ j < m, ∀ l < k, (d.banks (γ, j)).memory l =
    coins.getD (c.coinPosition + j * k + l) false

theorem fill_run {m : ℕ} (code : Mounted P p (fillCode ρ γ R p)) (hp : c.pc = p)
    (hr : R ≤ ρ ∨ ρ + 4 ≤ R) (hm : c.registers R = m) (ha : c.bank.1 < γ)
    (hw : c.registers (ρ + 13) = k) (coins : List Bool) (O : Bits b → Bits k) :
    ∃ d, Goes P coins O c d (fillCost m k) ∧ d.pc = p + 12 ∧ Filled ρ γ m k coins c d := by
  have run (u : ℕ) (hu : u ≤ m) : ∃ d, Goes P coins O c d (1 + u * (6 * k + 7)) ∧
      d.pc = p + 1 ∧ d.registers (ρ + 2) = u ∧ Filled ρ γ u k coins c d := by
    induction u with
    | zero =>
      rw [Nat.zero_mul]
      refine ⟨_, Goes.one code.head trivial hp, congrArg Nat.succ hp, ?_,
        ⟨⟨rfl, rfl, rfl, ?_⟩, ?_, fun _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
      · exact Function.update_self _ _ _
      · intro v hv; exact Function.update_of_ne (by omega : v ≠ ρ + 2) _ _
      · simp [localStep]
    | succ u ih =>
      obtain ⟨d, g, hd, h2, hs⟩ := ih (by omega)
      have hm' := (hs.reg _ hr).trans hm
      have g₀ := g.trans (Goes.one code.tail.head trivial hd)
      have g₁ := g₀.trans (Goes.jump (dest := p + 3) code.tail.tail.head (congrArg Nat.succ hd)
        (by simp [localStep, h2, hm', show u < m from hu]))
      have g₂ := g₁.trans (Goes.one code.tail.tail.tail.head trivial rfl)
      let d' := localStep (.set (ρ + 3) 0) coins
        { localStep (.less (ρ + 1) (ρ + 2) R) coins d with pc := p + 3, steps := d.steps + 2 }
      have hs' : Preserves ρ c d' := by
        refine ⟨hs.active, hs.data, hs.param, ?_⟩
        intro v hv
        simp [d', localStep, Function.update_of_ne (by omega : v ≠ ρ + 1),
          Function.update_of_ne (by omega : v ≠ ρ + 3), hs.reg _ hv]
      obtain ⟨e, ge, he, he', he2, hpos, ho, hbits⟩ := fill_row (c := d') code rfl
        (by simp [d', localStep]) (by rw [hs'.active]; exact ha)
        ((hs'.reg _ (by omega)).trans hw) u (by simp [d', localStep, Function.update_of_ne, h2])
          coins O
      have g₃ := (g₂.trans ge).trans
        (Goes.one code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head trivial he)
      have g₄ := g₃.trans
        (Goes.goto code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head
        (congrArg Nat.succ he))
      rw [show 1 + (u + 1) * (6 * k + 7) = 1 + u * (6 * k + 7) + 1 + 1 + 1 +
        (k * 6 + 1 + 1) + 1 + 1 by ring]
      refine ⟨_, g₄, rfl, ?_, ⟨(hs'.trans he').trans ⟨rfl, rfl, rfl, ?_⟩, ?_, ?_, ?_⟩⟩
      · simp [localStep, he2]
      · intro v hv; exact Function.update_of_ne (by omega : v ≠ ρ + 2) _ _
      · change e.coinPosition = _
        rw [hpos, Nat.succ_mul, ← Nat.add_assoc, ← hs.pos]; rfl
      · intro z hz
        have hn : z ≠ (γ, u) := by rintro rfl; simp at hz
        exact (ho z hn).trans (hs.other z (by omega))
      · intro j hj l hl
        change (e.banks (γ, j)).memory l = _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [ho _ (by simp [hj.ne])]
          exact hs.bits j hj l hl
        · rw [hbits l hl, ← hs.pos]; rfl
  obtain ⟨d, g, hd, h2, hs⟩ := run m le_rfl
  have hm' := (hs.reg _ hr).trans hm
  have g₀ := g.trans (Goes.one code.tail.head trivial hd)
  have g₁ := g₀.trans (Goes.jump (dest := p + 12) code.tail.tail.head (congrArg Nat.succ hd)
    (by simp [localStep, h2, hm']))
  refine ⟨_, g₁, rfl, ⟨⟨hs.active, hs.data, hs.param, ?_⟩, hs.pos, hs.other, hs.bits⟩⟩
  intro v hv
  exact (Function.update_of_ne (by omega : v ≠ ρ + 1) _ _).trans (hs.reg _ hv)

end Cslib.Crypto.SeveralIndependentKeys

/-! ## The uniform prefix -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.PRF Cslib.Crypto.Framework LazySampling

variable {n Q b k q r T : ℕ} {A ev start P clock : Program} {F : Bits k → Bits b → Bits k}

structure ClockState (ρ γ n Q b k q : ℕ) (c : Configuration) : Prop where
  active : c.bank = (0, 0)
  data : c.toMemoryBank = {}
  param : c.parameter = n
  empty : ∀ z, z.1 ≤ γ + 2 → c.banks z = {}
  reg : ∀ u < ρ, c.registers u = (initial n Q b k).registers u
  zero : c.registers ρ = 0
  count : c.registers (ρ + 4) = 0
  budget : c.registers (ρ + 5) = q
  lazyCount : c.registers (ρ + 10) = 0
  width : c.registers (ρ + 12) = b
  height : c.registers (ρ + 13) = k
  draws : c.registers (ρ + 14) = Q.size

def Counts (ρ γ : ℕ) (Q : ℕ → ℕ) (t : Polynomial ℕ) (clock : Program) (p : Polynomial ℕ) : Prop :=
  ∀ n b k (P : Program), Mounted P 0 clock → ∀ (coins : List Bool) (O : Bits b → Bits k),
    ∃ c u, Goes P coins O (initial n 1 b k) c u ∧ u ≤ p.eval n ∧ c.pc = clock.length ∧
      c.coinPosition = 0 ∧ ClockState ρ γ n (Q n) b k (t.eval n) c

def loader (ρ γ : ℕ) (clock : Program) : Program :=
  clock ++ drawCode ρ clock.length ++ fillCode ρ γ 3 (clock.length + 9) ++
    fillCode ρ (γ + 1) (ρ + 5) (clock.length + 21)

def loaderCost (Q k q : ℕ) : ℕ := 2 + Q.size * 7 + 1 + 1 + fillCost Q k + fillCost q k

theorem start_mounted : Mounted (assemble A ev start) 0 start := by
  intro j hj
  rw [assemble, Nat.zero_add, List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc,
    List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  rfl

theorem loader_run {c : Configuration} (h : ClockState (regBase A) (regionBase A) n Q b k q c)
    (hp : c.pc = clock.length) (hz : c.coinPosition = 0)
    (code : Mounted P 0 (loader (regBase A) (regionBase A) clock))
    (s : Bits Q.size) (z : Bits (Q * k + q * k + r)) (O : Bits b → Bits k) :
    ∃ d, Goes P (List.ofFn s ++ List.ofFn z) O c d (loaderCost Q k q) ∧
      Sync (b := b) A (loader (regBase A) (regionBase A) clock).length n (address s)
        (List.ofFn s ++ coinPre z) (coinSplit Q k q r z).1 (coinSplit Q k q r z).2.2
        0 0 Table.empty (initial n Q b k) d := by
  let ρ := regBase A
  let γ := regionBase A
  have hρ : 4 ≤ ρ := Nat.le_add_right _ _
  have hγ : 0 < γ := Nat.le_add_right _ _
  let coins := List.ofFn s ++ List.ofFn z
  unfold loader at code
  have hd : Mounted P clock.length (drawCode ρ clock.length) := by
    simpa only [Nat.zero_add] using code.left.left.right
  have hk : Mounted P (clock.length + 9) (fillCode ρ γ 3 (clock.length + 9)) := by
    have h' := code.left.right
    rw [Nat.zero_add, List.length_append] at h'
    exact h'
  have ht : Mounted P (clock.length + 21) (fillCode ρ (γ + 1) (ρ + 5) (clock.length + 21)) := by
    have h' := code.right
    rw [Nat.zero_add, List.length_append, List.length_append] at h'
    exact h'
  obtain ⟨u, gd, hu, hs, hpos, hi⟩ := draw_run hd hp hz h.draws s (List.ofFn z) O
  have hr (v : ℕ) (hv : v ≤ ρ ∨ v = ρ + 4 ∨ v = ρ + 5 ∨ ρ + 10 ≤ v) :
      u.registers v = c.registers v := hs.reg v (by omega) (by omega) (by omega)
  have hw : u.registers (ρ + 13) = k := (hr _ (by omega)).trans h.height
  have ha : u.bank.1 < γ := by rw [hs.active, h.active]; exact hγ
  have hc : u.registers 3 = Q := (hr _ (by omega)).trans (h.reg 3 (by change 3 < ρ; omega))
  obtain ⟨v, gk, hv, keys⟩ := fill_run hk hu (by omega) hc ha hw coins O
  have hq := (keys.reg (ρ + 5) (by omega)).trans ((hr _ (by omega)).trans h.budget)
  obtain ⟨d, gt, hp', ans⟩ := fill_run ht hv (by omega) hq (by rw [keys.active]; omega)
    ((keys.reg _ (by omega)).trans hw) coins O
  have both := keys.toPreserves.trans ans.toPreserves
  have regs (w : ℕ) (hw : w ≤ ρ ∨ w = ρ + 4 ∨ w = ρ + 5 ∨ ρ + 10 ≤ w) :
      d.registers w = c.registers w := (both.reg w (by omega)).trans (hr w hw)
  have banks (z : ℕ × ℕ) (hz : z.1 < γ ∨ z.1 = γ + 2) : d.banks z = {} := by
    rw [ans.other z (by omega), keys.other z (by omega), hs.banks]
    exact h.empty z (by change z.1 ≤ γ + 2; omega)
  have coin (m : ℕ) : coins.getD (Q.size + m) false = (List.ofFn z).getD m false := by
    unfold coins
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  refine ⟨d, (gd.trans gk).trans gt, ⟨⟨⟨fun w hw => (regs w (.inl hw.le)).trans (h.reg w hw),
    both.data.trans (hs.data.trans h.data), both.active.trans (hs.active.trans h.active), hγ,
    fun u hu => banks u (.inl hu), both.param.trans (hs.param.trans h.param)⟩,
    ⟨(regs _ (by omega)).trans h.zero, (regs _ (by omega)).trans h.count,
      (regs _ (by omega)).trans h.budget, (both.reg _ (by omega)).trans hi,
      (regs _ (by omega)).trans h.lazyCount, (regs _ (by omega)).trans h.width,
      (regs _ (by omega)).trans h.height, ?_, ?_, ?_⟩⟩, ?_, ?_, rfl⟩⟩
  · intro j; funext l
    change (d.banks (γ, j.val)).memory (0 + l.val) = _
    rw [Nat.zero_add, ans.other _ (.inl (Nat.lt_succ_self _).ne), keys.bits _ j.isLt _ l.isLt,
      hpos, Nat.add_assoc, coin, key_coin]
  · intro j; funext l
    change (d.banks (γ + 1, j.val)).memory (0 + l.val) = _
    rw [Nat.zero_add, ans.bits _ j.isLt _ l.isLt, keys.pos, hpos,
      show Q.size + Q * k + j.val * k + l.val = Q.size + (Q * k + j.val * k + l.val) by omega,
      coin, answer_coin]
  · intro p
    rw [lookup, banks _ (.inr rfl)]
    rfl
  · simp only [loader, List.length_append, initial, Nat.zero_min, Nat.add_zero]
    exact hp'
  · rw [ans.pos, keys.pos, hpos, List.length_append, List.length_ofFn, coinPre_length]
    simp [initial, Nat.add_assoc]

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Uniform resources -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.PRF Cslib.Crypto.Framework LazySampling

variable {n Q b k q r T : ℕ} {A ev start clock : Program} {F : Bits k → Bits b → Bits k}

noncomputable def fullSplit (Q k q r : ℕ) :
    Bits (Q.size + (Q * k + q * k + r)) ≃
      Fin (2 ^ Q.size) × (Fin Q → Bits k) × Bits r × (Fin q → Bits k) :=
  (((finSumFinEquiv.arrowCongr (Equiv.refl Bool)).symm.trans
    (Equiv.sumArrowEquivProdArrow _ _ _))).trans
    ((drawEquiv Q.size).prodCongr (coinSplit Q k q r))

theorem from_clock {c : Configuration} {u fuel : ℕ} (s : Bits Q.size) (z : Bits (Q * k + q * k + r))
    (O : Bits b → Bits k) (hev : EvaluatesWithin ev n b k T F) (hrun : RunsWithin A n Q b k r q)
    (hclock : Goes (assemble A ev (loader (regBase A) (regionBase A) clock))
      (List.ofFn s ++ List.ofFn z) O (initial n 1 b k) c u)
    (hc : ClockState (regBase A) (regionBase A) n Q b k q c)
    (hp : c.pc = clock.length) (hz : c.coinPosition = 0)
    (hf : u + loaderCost Q k q + (q + q * overhead b k T) ≤ fuel) :
    ∃ d, (execute (assemble A ev (loader (regBase A) (regionBase A) clock)) 1 b k
      (List.ofFn s ++ List.ofFn z) fuel (initial n 1 b k)).run (fun p => O p.2) = some d ∧
      d.coinPosition ≤ Q.size + (Q * k + q * k + r) ∧ d.memory 0 =
        (multiKeyReduction F q (denote A n Q b k r q) (address s) (coinSplit Q k q r z)).run O := by
  let w := coinSplit Q k q r z
  let C := execute A Q b k (List.ofFn w.2.1) q (initial n Q b k)
  have hb : FreeM.IsQueryBounded q C := isQueryBounded_execute _ _ _ _ _ _ _
  have hn := plantRun_ne_none F (address s) w.1 w.2.2 O C 0 Table.empty hb (by omega)
  obtain ⟨⟨result, lf, tf⟩, hr⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨W, -, hw⟩ := plantRun_consistent _ _ _ _ _ _ _ _ _ _ _ hr
  obtain ⟨cf, hc', hpos⟩ := hrun w.2.1 (multiKeyPlantOracle F (address s) O w.1 W)
  rw [show result = some cf from hw.symm.trans hc'] at hr
  obtain ⟨d, gd, hsync⟩ := loader_run hc hp hz (start_mounted (A := A) (ev := ev)) s z O
  have g := hclock.trans gd
  have hbody := run_body (start := loader (regBase A) (regionBase A) clock) hev
    (List.ofFn s ++ coinPre z) (List.ofFn w.2.1) O cf lf tf q q 0 0 Table.empty _ _
    (fuel - (u + loaderCost Q k q)) hsync le_rfl (by omega) (by omega) hb hr
  rw [coinPre_append z, ← List.append_assoc] at g ⊢
  obtain ⟨df, hd, hp', hm⟩ := g.finish (by omega) hbody
  refine ⟨df, hd, ?_, ?_⟩
  · rw [hp', List.length_append, List.length_ofFn, coinPre_length]; omega
  · rw [hm]
    unfold multiKeyReduction denote
    rw [run_multiKeyPlant_bind]
    erw [hr]
    rfl

theorem full_run {count : ℕ → ℕ} {t p : Polynomial ℕ}
    (counts : Counts (regBase A) (regionBase A) count t clock p)
    (hev : EvaluatesWithin ev n b k T F) (hrun : RunsWithin A n (count n) b k r (t.eval n))
    {fuel : ℕ} (hf : p.eval n + loaderCost (count n) k (t.eval n) +
      (t.eval n + t.eval n * overhead b k T) ≤ fuel)
    (z : Bits ((count n).size + (count n * k + t.eval n * k + r))) (O : Bits b → Bits k) :
    ∃ d, (execute (assemble A ev (loader (regBase A) (regionBase A) clock)) 1 b k
      (List.ofFn z) fuel (initial n 1 b k)).run (fun u => O u.2) = some d ∧
      d.coinPosition ≤ (count n).size + (count n * k + t.eval n * k + r) ∧ d.memory 0 =
        (multiKeyReductionUniform F (t.eval n) (denote A n (count n) b k r (t.eval n))
          (2 ^ (count n).size) (fullSplit (count n) k (t.eval n) r z)).run O := by
  let start := loader (regBase A) (regionBase A) clock
  have h : Mounted (assemble A ev start) 0 start := start_mounted
  obtain ⟨c, u, g, hu, hp, hz, hc⟩ := counts n b k _ h.left.left.left (List.ofFn z) O
  let s := fun j : Fin (count n).size => z (Fin.castAdd (count n * k + t.eval n * k + r) j)
  let w := fun j : Fin (count n * k + t.eval n * k + r) => z (Fin.natAdd (count n).size j)
  rw [List.ofFn_add] at g ⊢
  exact from_clock s w O hev hrun g hc hp hz (by omega)

theorem size_le_val (n : ℕ) : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)

theorem size_padding (n : ℕ) : 2 ^ n.size ≤ 2 * n + 1 := by
  cases h : n.size with
  | zero => simp
  | succ m =>
    have : 2 ^ m ≤ n := Nat.lt_size.mp (by omega)
    rw [pow_succ]; omega

noncomputable def runBound (p t B K M T : Polynomial ℕ) : Polynomial ℕ :=
  p + (2 + M * 7 + 1 + 1 + (1 + M * (6 * K + 7) + 2) + (1 + t * (6 * K + 7) + 2)) +
    (t + t * (32 + 8 * B + 7 * K + (1 + B + 2 * K) + T))

theorem runBound_spec {p t B K M T : Polynomial ℕ} (hb : b ≤ B.eval n) (hk : k ≤ K.eval n)
    (hQ : Q ≤ M.eval n) : p.eval n + loaderCost Q k (t.eval n) +
      (t.eval n + t.eval n * overhead b k (T.eval n)) ≤ (runBound p t B K M T).eval n := by
  have hs := (size_le_val Q).trans hQ
  simp only [runBound, loaderCost, fillCost, overhead, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  gcongr

end Cslib.Crypto.SeveralIndependentKeys

/-! ## Coded stack storage -/

namespace Cslib.Crypto.SeveralIndependentKeys.StackRAM

open _root_.Turing MetaMathlibExt.TM2Recursive

attribute [local instance] FinTM2.kFin FinTM2.σFin FinTM2.ΛFin

-- The register `ρ` is kept zero. Stack lengths are at word zero in their banks; a nonempty
-- stack has its top at the length, and symbol codes are shifted by one.
structure Base (ρ γ n b k : ℕ) (c : Configuration) : Prop where
  active : c.bank = (0, 0)
  data : c.toMemoryBank = {}
  param : c.parameter = n
  pos : c.coinPosition = 0
  empty : ∀ z, z.1 ≤ γ + 2 → c.banks z = {}
  reg : ∀ u < ρ + 15, c.registers u = (initial n 1 b k).registers u
  zero : c.registers ρ = 0

noncomputable def region (tm : FinTM2) (γ : ℕ) (j : tm.K) : ℕ :=
  γ + 3 + (Fintype.equivFin tm.K j).val

def Encodes (w : ℕ → ℕ) (s : List ℕ) : Prop :=
  w 0 = s.length ∧ ∀ j < s.length, w (s.length - j) = s[j]! + 1

def top (s : List ℕ) : ℕ := (s.head?.map Nat.succ).getD 0

variable {tm : FinTM2} {ρ γ n b k p : ℕ} {c d : Configuration} {coins : List Bool}
  {O : Bits b → Bits k} {P : Program} {S : tm.K → List ℕ}

theorem Encodes.top_eq {w : ℕ → ℕ} {s : List ℕ} (h : Encodes w s) : w (w 0) = top s := by
  rw [h.1]
  cases s with
  | nil => exact h.1
  | cons a s => simpa [top] using h.2 0 (by simp)

theorem Encodes.push {w : ℕ → ℕ} {s : List ℕ} (h : Encodes w s) (x : ℕ) :
    Encodes (Function.update (Function.update w (w 0 + 1) (x + 1)) 0 (w 0 + 1)) (x :: s) := by
  rw [h.1]
  refine ⟨Function.update_self _ _ _, ?_⟩
  intro j hj
  rw [List.length_cons] at hj ⊢
  rw [Function.update_of_ne (show s.length + 1 - j ≠ 0 by omega)]
  cases j with
  | zero => simp
  | succ j =>
    rw [show s.length + 1 - (j + 1) = s.length - j by omega,
      Function.update_of_ne (by omega : s.length - j ≠ s.length + 1), h.2 j (by omega)]
    rfl

theorem Encodes.pop {w : ℕ → ℕ} {s : List ℕ} (h : Encodes w s) :
    Encodes (Function.update w 0 (w 0 - 1)) s.tail := by
  refine ⟨by simp [h.1], ?_⟩
  intro j hj
  cases s with
  | nil => simp at hj
  | cons a s =>
    simp only [List.tail_cons] at hj ⊢
    rw [Function.update_of_ne (show s.length - j ≠ 0 by omega)]
    have := h.2 (j + 1) (by simpa)
    simpa using this

structure Rep (tm : FinTM2) (ρ γ n b k : ℕ) (S : tm.K → List ℕ) (c : Configuration) : Prop
    extends Base ρ γ n b k c where
  stack : ∀ j, Encodes (c.banks (region tm γ j, 0)).words (S j)

theorem Rep.stable (h : Rep tm ρ γ n b k S c) (hb : d.banks = c.banks)
    (ha : d.bank = c.bank) (hd : d.toMemoryBank = c.toMemoryBank)
    (hp : d.parameter = c.parameter) (hz : d.coinPosition = c.coinPosition)
    (hr : ∀ u < ρ + 15, d.registers u = c.registers u) : Rep tm ρ γ n b k S d := by
  refine ⟨⟨ha.trans h.active, hd.trans h.data, hp.trans h.param, hz.trans h.pos, ?_,
    fun u hu => (hr _ hu).trans (h.reg _ hu), (hr ρ (by omega)).trans h.zero⟩, ?_⟩
  · rw [hb]; exact h.empty
  · rw [hb]; exact h.stack

theorem Rep.save (h : Rep tm ρ γ n b k S c) (j : tm.K) (w : ℕ → ℕ) (s : List ℕ)
    (hs : Encodes w s) : Rep tm ρ γ n b k (Function.update S j s)
    { c with
      banks := Function.update c.banks (region tm γ j, 0)
        { c.banks (region tm γ j, 0) with words := w } } := by
  refine ⟨⟨h.active, h.data, h.param, h.pos, ?_, h.reg, h.zero⟩, ?_⟩
  · intro z hz
    have hn : z ≠ (region tm γ j, 0) := by
      rintro rfl; dsimp [region] at hz; omega
    simp [Function.update_of_ne hn, h.empty _ hz]
  · intro u
    by_cases hj : u = j
    · simpa [hj] using hs
    · have hn : (region tm γ u, 0) ≠ (region tm γ j, 0) := by
        simp only [region, ne_eq, Prod.mk.injEq, Nat.add_left_cancel_iff, and_true]
        exact fun e => hj ((Fintype.equivFin tm.K).injective (Fin.ext e))
      simp only [Function.update_of_ne hn, Function.update_of_ne hj]
      exact h.stack u

theorem Rep.off (h : Rep tm ρ γ n b k S c) (j : tm.K) : (region tm γ j, 0) ≠ c.bank := by
  simp [h.active, region]

def pushCode (ρ r x : ℕ) : Program :=
  [.readBankWord (ρ + 16) r ρ ρ, .succ (ρ + 16), .set (ρ + 15) (x + 1),
    .writeBankWord r ρ (ρ + 16) (ρ + 15), .writeBankWord r ρ ρ (ρ + 16)]

theorem push_run (j : tm.K) (x : ℕ) (h : Rep tm ρ γ n b k S c)
    (code : Mounted P p (pushCode ρ (region tm γ j) x)) (hp : c.pc = p)
    (coins : List Bool) (O : Bits b → Bits k) :
    ∃ d, Goes P coins O c d 5 ∧ d.pc = p + 5 ∧ d.registers (ρ + 17) = c.registers (ρ + 17) ∧
      Rep tm ρ γ n b k (Function.update S j (x :: S j)) d := by
  have g := Goes.block (coins := coins) (O := O) code (by
    intro ins hi; simp only [pushCode, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial) hp
  refine ⟨_, g, ?_, ?_, ?_⟩
  · simp [pushCode, runLocal, localStep, putBank, Function.update_of_ne, h.zero, h.off, hp]
  · simp [pushCode, runLocal, localStep, putBank, Function.update_of_ne, h.zero, h.off]
  · apply (h.save j _ _ ((h.stack j).push x)).stable
    all_goals simp only [pushCode, runLocal, localStep, putBank, getBank, h.zero, h.off,
        ↓reduceIte, Function.update_self, Function.update_idem, ne_eq, Nat.left_eq_add,
        OfNat.ofNat_ne_zero, not_false_eq_true, Function.update_of_ne, Nat.succ_ne_self]
    intro u hu
    simp [Function.update_of_ne (by omega : u ≠ ρ + 15),
      Function.update_of_ne (by omega : u ≠ ρ + 16)]

def popCode (ρ r : ℕ) (remove : Bool) : Program :=
  [.readBankWord (ρ + 16) r ρ ρ, .readBankWord (ρ + 15) r ρ (ρ + 16)] ++
    if remove then [.pred (ρ + 16), .writeBankWord r ρ ρ (ρ + 16)] else []

def popStacks (S : tm.K → List ℕ) (j : tm.K) (remove : Bool) : tm.K → List ℕ :=
  if remove then Function.update S j (S j).tail else S

theorem pop_run (j : tm.K) (remove : Bool) (h : Rep tm ρ γ n b k S c)
    (code : Mounted P p (popCode ρ (region tm γ j) remove)) (hp : c.pc = p)
    (coins : List Bool) (O : Bits b → Bits k) :
    let l := (popCode ρ (region tm γ j) remove).length
    ∃ d, Goes P coins O c d l ∧ d.pc = p + l ∧ d.registers (ρ + 15) = top (S j) ∧
      Rep tm ρ γ n b k (popStacks S j remove) d := by
  have g := Goes.block (coins := coins) (O := O) code (by
    intro ins hi; cases remove <;>
      simp only [popCode, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    · rcases hi with rfl | rfl <;> trivial
    · rcases hi with rfl | rfl | rfl | rfl <;> trivial) hp
  refine ⟨_, g, ?_, ?_, ?_⟩
  · cases remove <;> simp [popCode, runLocal, localStep, putBank, h.off, hp,
      h.zero, Function.update_of_ne]
  · cases remove <;> simp [popCode, runLocal, localStep, putBank, getBank, h.off, h.zero,
      Function.update_of_ne, (h.stack j).top_eq]
  · cases remove
    · apply h.stable <;> try rfl
      intro u hu
      simp [popCode, runLocal, localStep, Function.update_of_ne (by omega : u ≠ ρ + 15),
        Function.update_of_ne (by omega : u ≠ ρ + 16)]
    · apply (h.save j _ _ (h.stack j).pop).stable
      all_goals simp only [popCode, ↓reduceIte, List.cons_append, List.nil_append, runLocal,
          localStep, putBank, getBank, h.zero, h.off, ne_eq, Nat.left_eq_add, OfNat.ofNat_ne_zero,
          not_false_eq_true, Function.update_of_ne, Function.update_self, Nat.succ_ne_self]
      intro u hu
      simp [Function.update_of_ne (by omega : u ≠ ρ + 15),
        Function.update_of_ne (by omega : u ≠ ρ + 16)]

end Cslib.Crypto.SeveralIndependentKeys.StackRAM

/-! ## Compiling a stack statement -/

namespace Cslib.Crypto.SeveralIndependentKeys.StackRAM

open _root_.Turing MetaMathlibExt.TM2Recursive

attribute [local instance] FinTM2.kFin FinTM2.σFin FinTM2.ΛFin

noncomputable def ctl (tm : FinTM2) (l : Option tm.Λ) (v : tm.σ) : ℕ :=
  match l with
  | none => 0
  | some j => (Fintype.equivFin (tm.Λ × tm.σ) (j, v)).val + 1

structure AtLoop (tm : FinTM2) (ρ γ n b k L : ℕ) (s : CodedCfg tm) (c : Configuration) : Prop
    extends Rep tm ρ γ n b k s.2.2 c where
  pc : c.pc = L
  state : c.registers (ρ + 15) = ctl tm s.1 s.2.1

-- A finite fragment, at any address, with a fixed cost bound. Returning means transferring
-- control to the loop header, with the new control state in its dispatch register.
def Dispatch (tm : FinTM2) (ρ γ L : ℕ)
    (F : ℕ → (tm.K → List ℕ) → CodedCfg tm) : Prop :=
  ∀ p, ∃ (prog : Program) (cost : ℕ), ∀ P, Mounted P p prog →
    ∀ (n b k : ℕ) (coins : List Bool) (O : Bits b → Bits k) (S : tm.K → List ℕ) (c : Configuration),
      c.pc = p → Rep tm ρ γ n b k S c → ∃ d u, Goes P coins O c d u ∧ u ≤ cost ∧
        AtLoop tm ρ γ n b k L (F (c.registers (ρ + 15)) S) d

def Compiles (tm : FinTM2) (ρ γ L : ℕ) (f : (tm.K → List ℕ) → CodedCfg tm) : Prop :=
  Dispatch tm ρ γ L (fun _ => f)

variable {tm : FinTM2} {ρ γ L : ℕ}

theorem dispatch_of_finite {F : ℕ → (tm.K → List ℕ) → CodedCfg tm} (m : ℕ)
    (h : ∀ i, Compiles tm ρ γ L (F i)) (he : ∀ i, m ≤ i → F i = F m) :
    Dispatch tm ρ γ L F := by
  induction m generalizing F with
  | zero =>
    have hh : F = fun _ => F 0 := funext fun i => he i (Nat.zero_le _)
    rw [hh]; exact h 0
  | succ m ih =>
    intro p
    obtain ⟨a, ca, ha⟩ := h 0 (p + 1)
    obtain ⟨b', cb, hb⟩ := ih (F := fun i => F (i + 1)) (fun i => h (i + 1))
      (fun i hi => he _ (by omega)) (p + 1 + a.length + 1)
    let branch := Instruction.branch (ρ + 15) (p + 1) (p + 1 + a.length)
    refine ⟨[branch] ++ a ++ [.pred (ρ + 15)] ++ b', ca + cb + 2, ?_⟩
    intro P code n b k coins O S c hp hc
    have h₀ := code.left.left.left.head
    have h₁ := code.left.left.right
    have h₂ := code.left.right.head
    have h₃ := code.right
    simp only [List.length_append, List.length_cons, List.length_nil, ← Nat.add_assoc] at h₁ h₂ h₃
    cases hx : c.registers (ρ + 15) with
    | zero =>
      let d := { c with pc := p + 1, steps := c.steps + 1 }
      have g : Goes P coins O c d 1 := Goes.jump h₀ hp (by rw [hx]; rfl)
      have hd : Rep tm ρ γ n b k S d := by apply hc.stable <;> intros <;> rfl
      obtain ⟨e, u, ge, hu, he⟩ := ha P h₁ n b k coins O S d rfl hd
      exact ⟨e, _, g.trans ge, by omega, he⟩
    | succ x =>
      let d := { c with pc := p + 1 + a.length, steps := c.steps + 1 }
      let d' := localStep (.pred (ρ + 15)) coins d
      have g : Goes P coins O c d 1 := Goes.jump h₀ hp (by simp [hx])
      have g' : Goes P coins O c d' 2 := g.trans (Goes.one h₂ trivial rfl)
      have hd : Rep tm ρ γ n b k S d' := by
        apply hc.stable <;> try rfl
        intro u hu; exact Function.update_of_ne hu.ne _ _
      obtain ⟨e, u, ge, hu, he⟩ := hb P h₃ n b k coins O S d' rfl hd
      have hx' : d'.registers (ρ + 15) = x := by simp [d', d, localStep, hx]
      rw [hx'] at he
      exact ⟨e, _, g'.trans ge, by omega, he⟩

theorem compiles_return (l : Option tm.Λ) (v : tm.σ) :
    Compiles tm ρ γ L (fun S => (l, v, S)) := by
  intro p
  refine ⟨[.set (ρ + 15) (ctl tm l v), .branch ρ L L], 2, ?_⟩
  intro P code n b k coins O S c hp hc
  have g := Goes.one (O := O) (coins := coins) code.head trivial hp
  have g' := g.trans (Goes.goto code.tail.head (congrArg Nat.succ hp))
  refine ⟨_, _, g', le_rfl, ⟨?_, rfl, by simp [localStep]⟩⟩
  apply hc.stable <;> try rfl
  intro u hu; exact Function.update_of_ne hu.ne _ _

theorem compiles_push (j : tm.K) (x : ℕ) {f : (tm.K → List ℕ) → CodedCfg tm}
    (h : Compiles tm ρ γ L f) :
    Compiles tm ρ γ L (fun S => f (Function.update S j (x :: S j))) := by
  intro p
  obtain ⟨a, ca, ha⟩ := h (p + 5)
  refine ⟨pushCode ρ (region tm γ j) x ++ a, 5 + ca, ?_⟩
  intro P code n b k coins O S c hp hc
  obtain ⟨d, g, hd, -, hs⟩ := push_run j x hc code.left hp coins O
  obtain ⟨e, u, ge, hu, he⟩ := ha P code.right n b k coins O _ d hd hs
  exact ⟨e, _, g.trans ge, by omega, he⟩

noncomputable def decodeTop (tm : FinTM2) (j : tm.K) : ℕ → Option (tm.Γ j)
  | 0 => none
  | i + 1 => decode tm j i

theorem compiles_read (j : tm.K) (remove : Bool)
    (f : Option (tm.Γ j) → (tm.K → List ℕ) → CodedCfg tm)
    (h : ∀ x, Compiles tm ρ γ L (f x)) :
    Compiles tm ρ γ L (fun S => f (readTop tm j S) (popStacks S j remove)) := by
  have hdisp : Dispatch tm ρ γ L (fun i => f (decodeTop tm j i)) := by
    apply dispatch_of_finite ((symList tm j).length + 1) (fun i => h _)
    rintro (_ | i) hi
    · omega
    · simp only [decodeTop, decode_eq_none tm (show (symList tm j).length ≤ i by omega),
        decode_eq_none tm le_rfl]
  intro p
  let a := popCode ρ (region tm γ j) remove
  obtain ⟨b', cb, hb⟩ := hdisp (p + a.length)
  refine ⟨a ++ b', a.length + cb, ?_⟩
  intro P code n b k coins O S c hp hc
  obtain ⟨d, g, hd, hx, hs⟩ := pop_run j remove hc code.left hp coins O
  obtain ⟨e, u, ge, hu, he⟩ := hb P code.right n b k coins O _ d hd hs
  have hx' : decodeTop tm j (top (S j)) = readTop tm j S := by
    unfold readTop top
    cases (S j).head? <;> rfl
  simp only [hx, hx'] at he
  exact ⟨e, _, g.trans ge, Nat.add_le_add_left hu _, he⟩

theorem compiles_stmt (s : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) :
    Compiles tm ρ γ L (fun S => stepAuxC tm s v S) := by
  induction s generalizing v with
  | push j f s ih =>
    unfold stepAuxC
    exact compiles_push j (code tm j (f v)) (ih v)
  | peek j f s ih =>
    unfold stepAuxC
    exact compiles_read j false (fun x => stepAuxC tm s (f v x)) (fun _ => ih _)
  | pop j f s ih =>
    unfold stepAuxC
    exact compiles_read j true (fun x => stepAuxC tm s (f v x)) (fun _ => ih _)
  | load a s ih => unfold stepAuxC; exact ih _
  | branch f s t ih is' =>
    unfold stepAuxC
    cases f v
    · exact is' _
    · exact ih _
  | goto f => unfold stepAuxC; exact compiles_return _ _
  | halt => unfold stepAuxC; exact compiles_return _ _

end Cslib.Crypto.SeveralIndependentKeys.StackRAM

/-! ## The dispatch loop -/

namespace Cslib.Crypto.SeveralIndependentKeys.StackRAM

open _root_.Turing MetaMathlibExt.TM2Recursive

attribute [local instance] FinTM2.kFin FinTM2.σFin FinTM2.ΛFin

variable {tm : FinTM2} {ρ γ n b k L cost : ℕ} {c d : Configuration} {coins : List Bool}
  {O : Bits b → Bits k} {P prog : Program}

noncomputable def dispatchFn (tm : FinTM2) (i : ℕ) (S : tm.K → List ℕ) : CodedCfg tm :=
  if h : i < Fintype.card (tm.Λ × tm.σ) then
    let u := (Fintype.equivFin (tm.Λ × tm.σ)).symm ⟨i, h⟩
    stepAuxC tm (tm.m u.1) u.2 S
  else (none, tm.initialState, S)

theorem dispatchFn_ctl (l : tm.Λ) (v : tm.σ) (S : tm.K → List ℕ) :
    dispatchFn tm (ctl tm (some l) v - 1) S = stepAuxC tm (tm.m l) v S := by
  simp [dispatchFn, ctl, -Fintype.card_prod]

theorem compile_dispatch (tm : FinTM2) (ρ γ L : ℕ) : Dispatch tm ρ γ L (dispatchFn tm) := by
  apply dispatch_of_finite (Fintype.card (tm.Λ × tm.σ))
  · intro i
    unfold dispatchFn
    by_cases hi : i < Fintype.card (tm.Λ × tm.σ)
    · simp only [hi, ↓reduceDIte]; exact compiles_stmt _ _
    · simp only [hi, ↓reduceDIte]; exact compiles_return _ _
  · intro i hi; funext S; simp [dispatchFn, not_lt.mpr hi, -Fintype.card_prod]

def loopCode (ρ L : ℕ) (prog : Program) : Program :=
  [.branch (ρ + 15) (L + 2 + prog.length) (L + 1), .pred (ρ + 15)] ++ prog

def LoopBody (tm : FinTM2) (ρ γ L : ℕ) (prog : Program) (cost : ℕ) : Prop :=
  ∀ P, Mounted P (L + 2) prog →
    ∀ (n b k : ℕ) (coins : List Bool) (O : Bits b → Bits k) (S : tm.K → List ℕ) (c : Configuration),
      c.pc = L + 2 → Rep tm ρ γ n b k S c → ∃ d u, Goes P coins O c d u ∧ u ≤ cost ∧
        AtLoop tm ρ γ n b k L (dispatchFn tm (c.registers (ρ + 15)) S) d

theorem loop_step (body : LoopBody tm ρ γ L prog cost)
    (code : Mounted P L (loopCode ρ L prog)) (l : tm.Λ) (v : tm.σ) (S : tm.K → List ℕ)
    (h : AtLoop tm ρ γ n b k L (some l, v, S) c) (coins : List Bool) (O : Bits b → Bits k) :
    ∃ d u, Goes P coins O c d u ∧ u ≤ 2 + cost ∧
      AtLoop tm ρ γ n b k L (stepAuxC tm (tm.m l) v S) d := by
  unfold loopCode at code
  let d := { c with pc := L + 1, steps := c.steps + 1 }
  let d' := localStep (.pred (ρ + 15)) coins d
  have g : Goes P coins O c d 1 := Goes.jump code.left.head h.pc (by simp [h.state, ctl])
  have g' : Goes P coins O c d' 2 := g.trans (Goes.one code.left.tail.head trivial rfl)
  have hd : Rep tm ρ γ n b k S d' := by
    apply h.toRep.stable <;> try rfl
    intro u hu; exact Function.update_of_ne hu.ne _ _
  obtain ⟨e, u, ge, hu, he⟩ := body P code.right n b k coins O S d' rfl hd
  have hx : d'.registers (ρ + 15) = ctl tm (some l) v - 1 := by
    simp only [d', d, localStep, Function.update_self, h.state]
  rw [hx, dispatchFn_ctl] at he
  exact ⟨e, _, g'.trans ge, by omega, he⟩

theorem loop_steps (body : LoopBody tm ρ γ L prog cost)
    (code : Mounted P L (loopCode ρ L prog)) (coins : List Bool) (O : Bits b → Bits k)
    (t : ℕ) (s s' : CodedCfg tm) (run : (optStepC tm)^[t] (some s) = some s')
    (h : AtLoop tm ρ γ n b k L s c) :
    ∃ d u, Goes P coins O c d u ∧ u ≤ t * (2 + cost) ∧ AtLoop tm ρ γ n b k L s' d := by
  induction t generalizing s c with
  | zero =>
    obtain rfl := Option.some.inj run
    exact ⟨c, 0, fun _ => rfl, Nat.zero_le _, h⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply] at run
    obtain ⟨l, v, S⟩ := s
    cases l with
    | none =>
      have hn (u : ℕ) : (optStepC tm)^[u] none = none := by
        induction u with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply']; rw [ih]; rfl
      change (optStepC tm)^[t] none = some s' at run
      rw [hn] at run; contradiction
    | some l =>
      obtain ⟨d, u, g, hu, hd⟩ := loop_step body code l v S h coins O
      obtain ⟨e, w, ge, hw, he⟩ := ih _ run hd
      exact ⟨e, _, g.trans ge, by rw [Nat.succ_mul]; omega, he⟩

theorem loop_run (body : LoopBody tm ρ γ L prog cost)
    (code : Mounted P L (loopCode ρ L prog)) (coins : List Bool) (O : Bits b → Bits k)
    (t : ℕ) (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁))
    (run : (flip bind tm.step)^[t] (some (initList tm input)) = some (haltList tm output))
    (h : AtLoop tm ρ γ n b k L (enc tm (initList tm input)) c) :
    ∃ d u, Goes P coins O c d u ∧ u ≤ t * (2 + cost) + 1 ∧
      d.pc = L + (loopCode ρ L prog).length ∧ Base ρ γ n b k d ∧
      Encodes (d.banks (region tm γ tm.k₁, 0)).words
        (output.map (MetaMathlibExt.TM2Recursive.code tm tm.k₁)) ∧
      ∀ x ∈ output, x ∈ relevant tm tm.k₁ := by
  obtain ⟨hr, hs⟩ := optStepC_iterate tm t (o := some (initList tm input))
    (by intro x hx; cases hx; exact relevant_initList tm _)
  rw [run] at hr hs
  obtain ⟨d, u, g, hu, hd⟩ := loop_steps body code coins O t _ (enc tm (haltList tm output)) hr h
  unfold loopCode at code
  have g' := g.trans (Goes.jump (dest := L + 2 + prog.length) code.left.head hd.pc (by
    rw [hd.state]; rfl))
  refine ⟨_, _, g', by omega, by simp [loopCode]; omega, ?_, ?_, ?_⟩
  · exact ⟨hd.active, hd.data, hd.param, hd.pos, hd.empty, hd.reg, hd.zero⟩
  · have hs' := hd.stack tm.k₁
    simpa [enc, encStk, haltList_stk_k₁] using hs'
  · have hs' := hs _ rfl tm.k₁
    rwa [haltList_stk_k₁] at hs'

end Cslib.Crypto.SeveralIndependentKeys.StackRAM

/-! ## Input conversion -/

namespace Cslib.Crypto.SeveralIndependentKeys.StackRAM

open _root_.Turing MetaMathlibExt.TM2Recursive

attribute [local instance] FinTM2.kFin FinTM2.σFin FinTM2.ΛFin

variable {tm : FinTM2} {ρ γ n b k L cost : ℕ} {c d : Configuration} {coins : List Bool}
  {O : Bits b → Bits k} {P prog : Program}

noncomputable def inputCode (tm : FinTM2) (ρ γ : ℕ) (x : tm.Γ tm.k₀) : Program :=
  [.copy (ρ + 17) 0, .branch (ρ + 17) 10 2] ++
    pushCode ρ (region tm γ tm.k₀) (code tm tm.k₀ x) ++
    [.pred (ρ + 17), .branch ρ 1 1, .halt, .set (ρ + 15) (ctl tm (some tm.main) tm.initialState)]

theorem input_run (tm : FinTM2) (hρ : 4 ≤ ρ) (x : tm.Γ tm.k₀)
    (h : Mounted P 0 (inputCode tm ρ γ x)) (n : ℕ) (coins : List Bool) (O : Bits b → Bits k) :
    ∃ d, Goes P coins O (initial n 1 b k) d (1 + n * 8 + 1 + 1) ∧
      AtLoop tm ρ γ n b k 11 (enc tm (initList tm (List.replicate n x))) d := by
  unfold inputCode at h
  let S := fun j => Function.update (fun _ : tm.K => ([] : List ℕ)) tm.k₀
    (List.replicate j (code tm tm.k₀ x))
  have run (j : ℕ) (hj : j ≤ n) : ∃ d, Goes P coins O (initial n 1 b k) d (1 + j * 8) ∧
      d.pc = 1 ∧ d.registers (ρ + 17) = n - j ∧ Rep tm ρ γ n b k (S j) d := by
    induction j with
    | zero =>
      have g := Goes.one (O := O) (coins := coins) (c := initial n 1 b k)
        h.left.left.head trivial rfl
      refine ⟨_, g, rfl, ?_, ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩, ?_⟩⟩
      · simp [localStep, initial]
      · intro u hu; exact Function.update_of_ne (by omega : u ≠ ρ + 17) _ _
      · simp [localStep, Function.update_of_ne, initial_high hρ]
      · intro u
        have hh : S 0 u = [] := by by_cases he : u = tm.k₀ <;> simp [S, he]
        rw [hh]
        exact ⟨rfl, fun _ h' => (Nat.not_lt_zero _ h').elim⟩
    | succ j ih =>
      obtain ⟨d, g, hd, hx, hs⟩ := ih (by omega)
      let d' := { d with pc := 2, steps := d.steps + 1 }
      have g' : Goes P coins O d d' 1 :=
        Goes.jump h.left.left.tail.head hd (by rw [hx]; split <;> omega)
      have hs' : Rep tm ρ γ n b k (S j) d' := by apply hs.stable <;> intros <;> rfl
      obtain ⟨e, ge, he, hreg, he'⟩ := push_run tm.k₀ (code tm tm.k₀ x) hs' h.left.right rfl coins O
      have g₁ := (g.trans g').trans ge
      have g₂ := g₁.trans (Goes.one h.right.head trivial he)
      have g₃ := g₂.trans (Goes.goto h.right.tail.head (congrArg Nat.succ he))
      rw [show 1 + (j + 1) * 8 = 1 + j * 8 + 1 + 5 + 1 + 1 by omega]
      refine ⟨_, g₃, rfl, ?_, ?_⟩
      · simp [localStep, hreg, d', hx]; omega
      · have hup : Function.update (S j) tm.k₀ (code tm tm.k₀ x :: S j tm.k₀) = S (j + 1) := by
          simp [S, List.replicate_succ, Function.update_idem]
        rw [hup] at he'
        apply he'.stable <;> try rfl
        intro u hu; exact Function.update_of_ne (by omega : u ≠ ρ + 17) _ _
  obtain ⟨d, g, hd, hx, hs⟩ := run n le_rfl
  have g₁ := g.trans (Goes.jump (dest := 10) h.left.left.tail.head hd (by simp [hx]))
  have g₂ := g₁.trans (Goes.one h.right.tail.tail.tail.head trivial rfl)
  refine ⟨_, g₂, ⟨?_, rfl, by simp [localStep, enc, initList]⟩⟩
  have he : (enc tm (initList tm (List.replicate n x))).2.2 = S n := by
    simp only [enc, encStk_initList, List.map_replicate, S]
  rw [he]
  apply hs.stable <;> try rfl
  intro u hu; exact Function.update_of_ne hu.ne _ _

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.TM2Composition Computability

theorem unary_machine {Q : ℕ → ℕ} (h : Cslib.Complexity.IsPolyTime Q) :
    Nonempty (TM2ComputableInPolyTime (fun l : List Bool => l) encodeNat
      (fun l => Q l.length)) := by
  obtain ⟨lengthTM⟩ := PolyTime.length
  obtain ⟨qt⟩ := h
  exact ⟨compComputable
    (compComputable Cslib.Complexity.DenseSAT.EncodeBits.computable lengthTM) qt⟩

end Cslib.Crypto.SeveralIndependentKeys.StackRAM

/-! ## Output conversion -/

namespace Cslib.Crypto.SeveralIndependentKeys.StackRAM

open _root_.Turing MetaMathlibExt.TM2Recursive

inductive Holds (w : ℕ → ℕ) (t : ℕ) : List Bool → Prop
  | nil : Holds w t []
  | cons {x : Bool} {l : List Bool} (h : Holds w t l) (hx : w (l.length + 1) = t ↔ x = true) :
      Holds w t (x :: l)

variable {tm : FinTM2} {ρ γ n b k p t r : ℕ} {c d : Configuration} {coins : List Bool}
  {O : Bits b → Bits k} {P : Program} {w : ℕ → ℕ}

noncomputable def trueWord (tm : FinTM2) (e : tm.Γ tm.k₁ ≃ Bool) : ℕ := by
  classical
  exact if e.symm true ∈ relevant tm tm.k₁ then code tm tm.k₁ (e.symm true) + 1 else 0

theorem trueWord_eq (e : tm.Γ tm.k₁ ≃ Bool) {v : Bool}
    (hv : e.symm v ∈ relevant tm tm.k₁) :
    code tm tm.k₁ (e.symm v) + 1 = trueWord tm e ↔ v = true := by
  classical
  unfold trueWord
  split
  · rename_i ht
    constructor
    · intro he
      have := congrArg (decode tm tm.k₁) (Nat.add_right_cancel he)
      rw [decode_code tm hv, decode_code tm ht] at this
      exact e.symm.injective (Option.some.inj this)
    · rintro rfl; rfl
  · rename_i hn
    have hv' : v ≠ true := by rintro rfl; contradiction
    simp [hv']

theorem holds_of_output (e : tm.Γ tm.k₁ ≃ Bool) (l : List Bool)
    (h : ∀ j < l.length, w (l.length - j) =
      (((l.map e.symm).map (code tm tm.k₁))[j]!) + 1)
    (hr : ∀ x ∈ l.map e.symm, x ∈ relevant tm tm.k₁) : Holds w (trueWord tm e) l := by
  induction l with
  | nil => exact .nil
  | cons v l ih =>
    refine .cons (ih ?_ (fun x hx => hr x (List.mem_cons_of_mem _ hx))) ?_
    · intro j hj
      simpa using h (j + 1) (by simpa using hj)
    · have ht : w (l.length + 1) = code tm tm.k₁ (e.symm v) + 1 := by simpa using h 0 (by simp)
      rw [ht, trueWord_eq e (hr _ List.mem_cons_self)]

theorem Base.keep (h : Base ρ γ n b k c) (ha : d.bank = c.bank)
    (hd : d.toMemoryBank = c.toMemoryBank) (hp : d.parameter = c.parameter)
    (hz : d.coinPosition = c.coinPosition) (hb : d.banks = c.banks)
    (hr : ∀ u < ρ + 15, d.registers u = c.registers u) : Base ρ γ n b k d := by
  refine ⟨ha.trans h.active, hd.trans h.data, hp.trans h.param, hz.trans h.pos, ?_,
    fun u hu => (hr u hu).trans (h.reg u hu), (hr _ (by omega)).trans h.zero⟩
  rw [hb]; exact h.empty

def decodeBlock (ρ r t : ℕ) : Program :=
  [.succ (ρ + 16), .readBankWord (ρ + 18) r ρ (ρ + 16), .set (ρ + 19) t,
    .less (ρ + 20) (ρ + 18) (ρ + 19), .less (ρ + 21) (ρ + 19) (ρ + 18), .add (ρ + 20) (ρ + 21),
    .set (ρ + 21) 1, .less (ρ + 20) (ρ + 20) (ρ + 21),
    .add (ρ + 15) (ρ + 15), .add (ρ + 15) (ρ + 20)]

def outCode (ρ r t p : ℕ) : Program :=
  [.set (ρ + 15) 0, .set (ρ + 16) 0, .readBankWord (ρ + 17) r ρ ρ,
    .less (ρ + 18) (ρ + 16) (ρ + 17), .branch (ρ + 18) (p + 16) (p + 5)] ++
    decodeBlock ρ r t ++ [.branch ρ (p + 3) (p + 3)]

structure ReadState (ρ γ n b k r p : ℕ) (w : ℕ → ℕ) (l : List Bool) (c : Configuration) : Prop
    extends Base ρ γ n b k c where
  bank : (c.banks (r, 0)).words = w
  pc : c.pc = p + 3
  val : c.registers (ρ + 15) = bitsVal l
  count : c.registers (ρ + 16) = l.length
  len : c.registers (ρ + 17) = w 0

theorem eq_test {u v : ℕ} {x : Bool} (h : u = v ↔ x = true) :
    (if (if u < v then 1 else 0) + (if v < u then 1 else 0) < 1 then 1 else 0 : ℕ) =
    cond x 1 0 := by
  cases x <;> simp at h ⊢ <;> omega

theorem decode_run {l : List Bool} {x : Bool} (hr : 0 < r)
    (code : Mounted P p (outCode ρ r t p)) (coins : List Bool) (O : Bits b → Bits k)
    (h : ReadState ρ γ n b k r p w l c) (hl : l.length < w 0)
    (hx : w (l.length + 1) = t ↔ x = true) :
    ∃ d, Goes P coins O c d 13 ∧ ReadState ρ γ n b k r p w (x::l) d := by
  unfold outCode at code
  have g₀ := Goes.one (coins := coins) (O := O) code.left.left.tail.tail.tail.head trivial h.pc
  have g₁ := g₀.trans (Goes.jump (dest := p + 5) code.left.left.tail.tail.tail.tail.head
    (congrArg Nat.succ h.pc) (by simp [localStep, h.count, h.len, hl]))
  have g₂ := g₁.trans (Goes.block code.left.right (by
    intro ins hi; simp only [decodeBlock, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial) rfl)
  have g₃ := g₂.trans (Goes.goto code.right.head rfl)
  refine ⟨_, g₃, ⟨?_, h.bank, rfl, ?_, ?_, ?_⟩⟩
  · apply h.toBase.keep <;> try rfl
    intro u hu
    simp (disch := omega) only [localStep, runLocal, decodeBlock, Function.update_of_ne,
      Function.update_self]
  · have hn : (r, 0) ≠ c.bank := by rw [h.active]; simp [hr.ne']
    simp (disch := omega) only [decodeBlock, runLocal, localStep, Function.update_self,
      Function.update_of_ne, h.zero, h.count, h.val, getBank, hn, ↓reduceIte, h.bank, eq_test hx]
    simp [bitsVal, two_mul]
  · simp [decodeBlock, runLocal, localStep, Function.update_of_ne, h.count]
  · simp [decodeBlock, runLocal, localStep, Function.update_of_ne, h.len]

theorem out_run (hr : 0 < r) (code : Mounted P p (outCode ρ r t p)) (coins : List Bool)
    (O : Bits b → Bits k) (h : Base ρ γ n b k c) (hp : c.pc = p)
    (hw : (c.banks (r, 0)).words = w) (l : List Bool) (hholds : Holds w t l) (hl : l.length = w 0) :
    ∃ d, Goes P coins O c d (3 + l.length * 13 + 1 + 1) ∧ d.pc = p + 16 ∧
      Base ρ γ n b k d ∧ d.registers (ρ + 15) = bitsVal l ∧ d.registers (ρ + 16) = l.length := by
  have entry := code
  unfold outCode at entry
  have run (s : List Bool) (hs : Holds w t s) (hle : s.length ≤ w 0) :
      ∃ d, Goes P coins O c d (3 + s.length * 13) ∧ ReadState ρ γ n b k r p w s d := by
    induction hs with
    | nil =>
      have g₀ := Goes.one (coins := coins) (O := O) entry.left.left.head trivial hp
      have g₁ := g₀.trans (Goes.one entry.left.left.tail.head trivial (congrArg Nat.succ hp))
      have g₂ := g₁.trans (Goes.one entry.left.left.tail.tail.head trivial (congrArg (· + 2) hp))
      have hn : (r, 0) ≠ c.bank := by rw [h.active]; simp [hr.ne']
      refine ⟨_, g₂, ⟨?_, hw, congrArg (· + 3) hp, ?_, ?_, ?_⟩⟩
      · apply h.keep <;> try rfl
        intro u hu
        simp (disch := omega) only [localStep, Function.update_of_ne]
      all_goals simp [localStep, Function.update_of_ne, getBank, h.zero, hn, hw, bitsVal]
    | @cons x s hs hx ih =>
      simp only [List.length_cons] at hle ⊢
      obtain ⟨d, g, hd⟩ := ih (by omega)
      obtain ⟨e, ge, he⟩ := decode_run hr code coins O hd hle hx
      rw [show 3 + (s.length + 1) * 13 = 3 + s.length * 13 + 13 by ring]
      exact ⟨e, g.trans ge, he⟩
  obtain ⟨d, g, hd⟩ := run l hholds hl.le
  have g₀ := g.trans (Goes.one entry.left.left.tail.tail.tail.head trivial hd.pc)
  have g₁ := g₀.trans (Goes.jump (dest := p + 16) entry.left.left.tail.tail.tail.tail.head
    (congrArg Nat.succ hd.pc) (by simp [localStep, hd.count, hd.len, hl]))
  refine ⟨_, g₁, rfl, ?_, ?_, ?_⟩
  · apply hd.toBase.keep <;> try rfl
    intro u hu; exact Function.update_of_ne (by omega : u ≠ ρ + 18) _ _
  · simp [localStep, Function.update_of_ne, hd.val]
  · simp [localStep, Function.update_of_ne, hd.count]

end Cslib.Crypto.SeveralIndependentKeys.StackRAM

/-! ## Evaluating a polynomial -/

namespace Cslib.Crypto.SeveralIndependentKeys.StackRAM

open Polynomial

-- A private area of the register file, starting at u, is sufficient for evaluating a polynomial.
structure Keeps (u : ℕ) (c d : Configuration) : Prop where
  reg : ∀ v < u, d.registers v = c.registers v
  data : d.toMemoryBank = c.toMemoryBank
  active : d.bank = c.bank
  banks : d.banks = c.banks
  param : d.parameter = c.parameter
  pos : d.coinPosition = c.coinPosition

variable {u p n b k : ℕ} {c d e : Configuration} {P : Program} {coins : List Bool}
  {O : Bits b → Bits k}

theorem Keeps.trans {v : ℕ} (a : Keeps u c d) (h : u ≤ v) (g : Keeps v d e) : Keeps u c e :=
  ⟨fun j hj => (g.reg j (hj.trans_le h)).trans (a.reg _ hj), g.data.trans a.data,
    g.active.trans a.active, g.banks.trans a.banks, g.param.trans a.param, g.pos.trans a.pos⟩

def mulCode (u p : ℕ) : Program :=
  [.copy (u + 1) 0, .set (u + 2) 0, .branch (u + 1) (p + 6) (p + 3), .add (u + 2) u,
    .pred (u + 1), .branch u (p + 2) (p + 2), .copy u (u + 2)]

theorem mul_run (code : Mounted P p (mulCode u p)) (hp : c.pc = p)
    (hn : c.registers 0 = n) (coins : List Bool) (O : Bits b → Bits k) :
    ∃ d, Goes P coins O c d (2 + n * 4 + 1 + 1) ∧ d.pc = p + 7 ∧ Keeps u c d ∧
      d.registers u = c.registers u * n := by
  have run (j : ℕ) (hj : j ≤ n) : ∃ d, Goes P coins O c d (2 + j * 4) ∧ d.pc = p + 2 ∧
      Keeps (u + 1) c d ∧ d.registers (u + 1) = n - j ∧
        d.registers (u + 2) = c.registers u * j := by
    induction j with
    | zero =>
      have g := Goes.one (coins := coins) (O := O) code.head trivial hp
      have g' := g.trans (Goes.one code.tail.head trivial (congrArg Nat.succ hp))
      refine ⟨_, g', congrArg (· + 2) hp, ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
      · intro v hv; simp (disch := omega) only [localStep, Function.update_of_ne]
      all_goals simp [localStep, Function.update_of_ne, hn]
    | succ j ih =>
      obtain ⟨d, g, hd, hs, h1, h2⟩ := ih (by omega)
      have g₀ := g.trans (Goes.jump (dest := p + 3) code.tail.tail.head hd
        (by rw [h1]; split <;> omega))
      have g₁ := g₀.trans (Goes.one code.tail.tail.tail.head trivial rfl)
      have g₂ := g₁.trans (Goes.one code.tail.tail.tail.tail.head trivial rfl)
      have g₃ := g₂.trans (Goes.goto code.tail.tail.tail.tail.tail.head rfl)
      rw [show 2 + (j + 1) * 4 = 2 + j * 4 + 1 + 1 + 1 + 1 by omega]
      refine ⟨_, g₃, rfl, hs.trans le_rfl ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
      · intro v hv; simp (disch := omega) only [localStep, Function.update_of_ne]
      · simp [localStep, Function.update_of_ne, h1]; omega
      · simp [localStep, Function.update_of_ne, h2, hs.reg u (by omega), Nat.mul_succ]
  obtain ⟨d, g, hd, hs, h1, h2⟩ := run n le_rfl
  have g₀ := g.trans (Goes.jump (dest := p + 6) code.tail.tail.head hd (by simp [h1]))
  have g₁ := g₀.trans (Goes.one code.tail.tail.tail.tail.tail.tail.head trivial rfl)
  refine ⟨_, g₁, rfl, ⟨?_, hs.data, hs.active, hs.banks, hs.param, hs.pos⟩, ?_⟩
  · intro v hv
    exact (Function.update_of_ne hv.ne _ _).trans (hs.reg _ (by omega))
  · simp [localStep, h2]

theorem compile_poly (t : Polynomial ℕ) (u p : ℕ) (hu : 0 < u) :
    ∃ (l : Program) (bound : Polynomial ℕ), ∀ P, Mounted P p l →
    ∀ (n b k : ℕ) (coins : List Bool) (O : Bits b → Bits k) (c : Configuration),
      c.pc = p → c.registers 0 = n → ∃ d f, Goes P coins O c d f ∧ f ≤ bound.eval n ∧
        d.pc = p + l.length ∧ Keeps u c d ∧ d.registers u = t.eval n := by
  induction t using Polynomial.induction_on generalizing u p with
  | C a =>
    refine ⟨[.set u a], 1, ?_⟩
    intro P code n b k coins O c hp hn
    refine ⟨_, 1, Goes.one code.head trivial hp, by simp, congrArg Nat.succ hp,
      ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · intro v hv; exact Function.update_of_ne hv.ne _ _
    · simp [localStep]
  | add f g ihf ihg =>
    obtain ⟨a, ca, ha⟩ := ihf u p hu
    obtain ⟨b', cb, hb⟩ := ihg (u + 1) (p + a.length) (by omega)
    refine ⟨a ++ b' ++ [.add u (u + 1)], ca + cb + 1, ?_⟩
    intro P code n b k coins O c hp hn
    obtain ⟨d, v, gd, hv, hd, hs, hy⟩ := ha P code.left.left n b k coins O c hp hn
    obtain ⟨e, w, ge, hw, he, hr, hz⟩ :=
      hb P code.left.right n b k coins O d hd ((hs.reg _ hu).trans hn)
    have g' := (gd.trans ge).trans (Goes.one code.right.head trivial
      (by rw [he, List.length_append, Nat.add_assoc]))
    refine ⟨_, _, g', by simp; omega, ?_,
      (hs.trans (by omega) hr).trans le_rfl ⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · simp [localStep, he, Nat.add_assoc]
    · intro i hi; exact Function.update_of_ne hi.ne _ _
    · simp [localStep, hr.reg u (by omega), hy, hz]
  | monomial m a ih =>
    obtain ⟨l, cl, hl⟩ := ih u p hu
    refine ⟨l ++ mulCode u (p + l.length), cl + (2 + X * 4 + 1 + 1), ?_⟩
    intro P code n b k coins O c hp hn
    obtain ⟨d, v, gd, hv, hd, hs, hy⟩ := hl P code.left n b k coins O c hp hn
    obtain ⟨e, ge, he, hr, hz⟩ := mul_run code.right hd ((hs.reg _ hu).trans hn) coins O
    refine ⟨_, _, gd.trans ge, ?_, ?_, hs.trans le_rfl hr, ?_⟩
    · simp only [eval_add, eval_mul, eval_X, eval_ofNat, eval_one]; omega
    · rw [List.length_append, ← Nat.add_assoc]; exact he
    · rw [hz, hy, pow_succ, ← mul_assoc]; simp

end Cslib.Crypto.SeveralIndependentKeys.StackRAM

/-! ## Computing the size parameters -/

namespace Cslib.Crypto.SeveralIndependentKeys.StackRAM

open _root_.Turing MetaMathlibExt.TM2Recursive Computability Polynomial

variable {ρ γ n b k p Q q : ℕ} {c : Configuration} {P : Program}

def publish (ρ : ℕ) : Program :=
  [.copy 3 (ρ + 15), .copy (ρ + 14) (ρ + 16), .copy (ρ + 5) (ρ + 17),
    .copy (ρ + 12) 1, .copy (ρ + 13) 2]

theorem publish_run (hρ : 4 ≤ ρ) (h : Base ρ γ n b k c)
    (hp : c.pc = p) (hc : c.registers (ρ + 15) = Q) (hs : c.registers (ρ + 16) = Q.size)
    (ht : c.registers (ρ + 17) = q) (code : Mounted P p (publish ρ)) (coins : List Bool)
    (O : Bits b → Bits k) :
    ∃ d, Goes P coins O c d 5 ∧ d.pc = p + 5 ∧ d.coinPosition = 0 ∧ ClockState ρ γ n Q b k q d := by
  have g := Goes.block (coins := coins) (O := O) code (by
    intro ins hi; simp only [publish, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial) hp
  have h1 : c.registers 1 = b := h.reg _ (by omega)
  have h2 : c.registers 2 = k := h.reg _ (by omega)
  have hz (u : ℕ) (hu : ρ ≤ u) (hu' : u < ρ + 15) : c.registers u = 0 :=
    (h.reg _ hu').trans (initial_high (by omega) _ _ _ _)
  refine ⟨_, g, congrArg (· + 5) hp, h.pos,
    ⟨h.active, h.data, h.param, h.empty, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu
    simp (disch := omega) only [publish, runLocal, localStep, Function.update_of_ne, hc]
    by_cases he : u = 3
    · subst u; rw [Function.update_self]; rfl
    rw [Function.update_of_ne he, h.reg _ (by omega)]
    by_cases hl : 4 ≤ u
    · rw [initial_high hl, initial_high hl]
    interval_cases u <;> first | rfl | contradiction
  all_goals simp (disch := omega) only [publish, runLocal, localStep, Function.update_self,
    Function.update_of_ne, hc, hs, ht, h1, h2, h.zero, hz]

theorem number_program {count : ℕ → ℕ} (ρ γ : ℕ) (hρ : 4 ≤ ρ)
    (hQ : PolynomiallyBounded count) (hQt : Cslib.Complexity.IsPolyTime count) :
    ∃ (l : Program) (bound : Polynomial ℕ), ∀ n b k (P : Program), Mounted P 0 l →
      ∀ (coins : List Bool) (O : Bits b → Bits k),
      ∃ d u, Goes P coins O (initial n 1 b k) d u ∧ u ≤ bound.eval n ∧ d.pc = l.length ∧
        Base ρ γ n b k d ∧ d.registers (ρ + 15) = count n ∧
          d.registers (ρ + 16) = (count n).size := by
  obtain ⟨M, hM⟩ := hQ
  obtain ⟨T⟩ := unary_machine hQt
  let tm := T.tm
  let x := T.inputAlphabet.symm false
  obtain ⟨prog, cost, hprog⟩ := compile_dispatch tm ρ γ 11 13
  have hbody : LoopBody tm ρ γ 11 prog cost := hprog
  let l₁ := inputCode tm ρ γ x
  let l₂ := loopCode ρ 11 prog
  let l₃ := outCode ρ (region tm γ tm.k₁) (trueWord tm T.outputAlphabet) (11 + l₂.length)
  let bound : Polynomial ℕ := 1 + X * 8 + 1 + 1 + (T.time * C (2 + cost) + 1) + (3 + M * 13 + 1 + 1)
  refine ⟨l₁ ++ l₂ ++ l₃, bound, ?_⟩
  intro n b k P mount coins O
  let out := (encodeNat (count n)).map T.outputAlphabet.symm
  obtain ⟨⟨j, hj⟩, hle⟩ := T.outputsFun (List.replicate n false)
  have hr : (flip bind tm.step)^[j] (some (initList tm (List.replicate n x))) =
      some (haltList tm out) := by
    simp only [List.map_replicate, List.length_replicate, Option.map_some] at hj
    exact hj
  have htime : j ≤ T.time.eval n := by simpa using hle
  obtain ⟨d, gd, hd⟩ := input_run tm hρ x mount.left.left n coins O
  obtain ⟨e, u, ge, hu, he, hbase, hout, hrel⟩ :=
    loop_run hbody mount.left.right coins O j _ out hr hd
  have hwords := holds_of_output T.outputAlphabet (encodeNat (count n))
    (w := (e.banks (region tm γ tm.k₁, 0)).words)
    (fun i hi => by simpa [out] using hout.2 i (by simpa [out] using hi)) hrel
  have hlen : (encodeNat (count n)).length = (e.banks (region tm γ tm.k₁, 0)).words 0 := by
    simpa [out] using hout.1.symm
  have hmount : Mounted P (11 + l₂.length) l₃ := by
    have h := mount.right
    rw [Nat.zero_add, List.length_append] at h
    exact h
  obtain ⟨d', g', hp, hb, hv, hs⟩ := out_run (by unfold region; omega) hmount coins O hbase he
    rfl _ hwords hlen
  rw [bitsVal_encodeNat] at hv
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at hs
  refine ⟨_, _, (gd.trans ge).trans g', ?_, ?_, hb, hv, hs⟩
  · simp only [bound, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat,
      MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
    have := (size_le_val _).trans (hM n)
    have := Nat.mul_le_mul_right (2 + cost) htime
    omega
  · rw [List.length_append, List.length_append]; exact hp

theorem clock_program {count : ℕ → ℕ} (ρ γ : ℕ) (hρ : 4 ≤ ρ)
    (hQ : PolynomiallyBounded count) (hQt : Cslib.Complexity.IsPolyTime count) (t : Polynomial ℕ) :
    ∃ (clock : Program) (p : Polynomial ℕ), Counts ρ γ count t clock p := by
  obtain ⟨l, p, hl⟩ := number_program ρ γ hρ hQ hQt
  obtain ⟨m, p', hm⟩ := compile_poly t (ρ + 17) l.length (by omega)
  refine ⟨l ++ m ++ publish ρ, p + p' + 5, ?_⟩
  intro n b k P code coins O
  obtain ⟨c, u, g, hu, hp, hb, hv, hs⟩ := hl n b k P code.left.left coins O
  have hm' := code.left.right
  rw [Nat.zero_add] at hm'
  obtain ⟨d, w, gd, hw, hd, hr, ht⟩ := hm P hm' n b k coins O c hp (hb.reg 0 (by omega))
  have hb' : Base ρ γ n b k d := hb.keep hr.active hr.data hr.param hr.pos hr.banks
    (fun i hi => hr.reg i (by omega))
  have hc : Mounted P (l.length + m.length) (publish ρ) := by
    have h := code.right
    rwa [Nat.zero_add, List.length_append] at h
  obtain ⟨e, ge, he, hz, hh⟩ := publish_run hρ hb' hd ((hr.reg _ (by omega)).trans hv)
    ((hr.reg _ (by omega)).trans hs) ht hc coins O
  refine ⟨_, _, (g.trans gd).trans ge, ?_, ?_, hz, hh⟩
  · simp only [eval_add, eval_ofNat]; omega
  · rw [List.length_append, List.length_append]; exact he

end Cslib.Crypto.SeveralIndependentKeys.StackRAM

/-! ## Main bounds -/

namespace Cslib.Crypto.SeveralIndependentKeys

open Cslib.Crypto.PRF Cslib.Crypto.Framework Finset

section PlantProgram

variable {n Q b k r t q T : ℕ} {F : Bits k → Bits b → Bits k} {evaluator adversary : Program}
  {i : ℕ}

theorem plantProgram_runsWithin (hk : 0 < k) (hi : i < Q)
    (hev : EvaluatesWithin evaluator n b k T F) (hrun : RunsWithin adversary n Q b k r t)
    (hq : QueryBounded adversary n Q b k r t q) :
    RunsWithin (plantProgram adversary evaluator Q k q i) n 1 b k (Q * k + q * k + r)
      (t + 64 * simulationCost Q b k q T) := by
  intro tape oracle
  obtain ⟨d, hd, hp, -⟩ := plant_correct hk hi hev hrun hq tape (fun x => oracle (0, x))
  have he : (fun p : Fin 1 × Bits b => oracle (0, p.2)) = oracle := by
    funext p
    rw [show (0, p.2) = p from Prod.ext (Subsingleton.elim _ _) rfl]
  rw [he] at hd
  exact ⟨d, hd, hp⟩

theorem plantProgram_queryBounded (t : ℕ) (hk : 0 < k) (hi : i < Q) :
    QueryBounded (plantProgram adversary evaluator Q k q i) n 1 b k (Q * k + q * k + r)
      (t + 64 * simulationCost Q b k q T) q := by
  apply queryBounded_plant
  have := cost_bound (T := T) (q := q) (b := b) hk (Nat.zero_lt_of_lt hi)
  omega

theorem plantProgram_run (hk : 0 < k) (hi : i < Q)
    (hev : EvaluatesWithin evaluator n b k T F) (hrun : RunsWithin adversary n Q b k r t)
    (hq : QueryBounded adversary n Q b k r t q) (tape : Bits (Q * k + q * k + r))
    (O : Bits b → Bits k) :
    (singleTree (denote (plantProgram adversary evaluator Q k q i) n 1 b k
      (Q * k + q * k + r) (t + 64 * simulationCost Q b k q T) tape)).run O =
    (multiKeyReduction F q (denote adversary n Q b k r t) i (coinSplit Q k q r tape)).run O := by
  obtain ⟨d, hd, -, hm⟩ := plant_correct hk hi hev hrun hq tape O
  rw [run_singleTree, denote, OracleComp.run_bind, hd]
  exact hm

end PlantProgram

/-! ### The concrete reduction -/

-- For each planted position there is a RAM reduction whose run against every oracle is the
-- run of `multiKeyReduction` on decoded coins, within the stated time and query budgets.
theorem exists_plantProgram : ∃ c : ℕ, 0 < c ∧
    ∀ (n Q b k r t q T : ℕ) (F : Bits k → Bits b → Bits k) (evaluator adversary : Program),
      0 < k → EvaluatesWithin evaluator n b k T F → RunsWithin adversary n Q b k r t →
      QueryBounded adversary n Q b k r t q → ∀ i < Q,
      ∃ (reduction : Program) (coins : ℕ)
        (e : Bits coins ≃ (Fin Q → Bits k) × Bits r × (Fin q → Bits k)),
        RunsWithin reduction n 1 b k coins (t + c * simulationCost Q b k q T) ∧
        QueryBounded reduction n 1 b k coins (t + c * simulationCost Q b k q T) q ∧
        ∀ tape (O : Bits b → Bits k),
          (singleTree (denote reduction n 1 b k coins (t + c * simulationCost Q b k q T)
            tape)).run O =
          (multiKeyReduction F q (denote adversary n Q b k r t) i (e tape)).run O :=
  ⟨64, by norm_num, fun _ _ _ _ _ _ _ _ _ _ _ hk hev hrun hq _ hi =>
    ⟨_, _, coinSplit _ _ _ _, plantProgram_runsWithin hk hi hev hrun hq,
      plantProgram_queryBounded _ hk hi, plantProgram_run hk hi hev hrun hq⟩⟩

theorem exists_concrete_reduction : ∃ c : ℕ, 0 < c ∧
    ∀ (n Q b k r t q T : ℕ) (F : Bits k → Bits b → Bits k) (evaluator adversary : Program),
      EvaluatesWithin evaluator n b k T F → RunsWithin adversary n Q b k r t →
      QueryBounded adversary n Q b k r t q →
      ∃ (reduction : Program) (coins : ℕ),
        RunsWithin reduction n 1 b k coins (t + c * simulationCost Q b k q T) ∧
        QueryBounded reduction n 1 b k coins (t + c * simulationCost Q b k q T) q ∧
        prfAdvantage (multiKey F Q) (denote adversary n Q b k r t) ≤ (Q : ℝ) * prfAdvantage F
          (fun tape => singleTree (denote reduction n 1 b k coins
            (t + c * simulationCost Q b k q T) tape)) := by
  obtain ⟨c, hc, h⟩ := exists_plantProgram
  refine ⟨c, hc, fun n Q b k r t q T F ev adv hev hrun hq => ?_⟩
  have hsum := prfAdvantage_multiKey_le_sum F (t := q) (D := denote adv n Q b k r t) hq
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨[], 0, runsWithin_nil _ _ _ _ _, queryBounded_nil _ _ _ _ _ _, ?_⟩
    rw [prfAdvantage_eq_zero_of_subsingleton]
    exact mul_nonneg (Nat.cast_nonneg Q) (abs_nonneg _)
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · refine ⟨[], 0, runsWithin_nil _ _ _ _ _, queryBounded_nil _ _ _ _ _ _, ?_⟩
    simpa using hsum
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (range Q)
      (fun i => prfAdvantage F (multiKeyReduction F q (denote adv n Q b k r t) i))
      ⟨0, mem_range.mpr hQ⟩
    obtain ⟨red, coins, e, h1, h2, h3⟩ :=
      h n Q b k r t q T F ev adv hk hev hrun hq i (mem_range.mp hi)
    refine ⟨red, coins, h1, h2, ?_⟩
    rw [prfAdvantage_congr_equiv F e (fun s O => h3 s O)]
    calc _ ≤ _ := hsum
      _ ≤ ∑ _j ∈ range Q, prfAdvantage F (multiKeyReduction F q (denote adv n Q b k r t) i) :=
          sum_le_sum fun j hj => hmax j hj
      _ = _ := by simp [sum_const, card_range, nsmul_eq_mul]

theorem severalIndependentKeys_concrete : ∃ c : ℕ, 0 < c ∧
      ∀ (n Q b k r t q T : ℕ) (F : Bits k → Bits b → Bits k)
        (evaluator adversary : Program),
        EvaluatesWithin evaluator n b k T F →
        RunsWithin adversary n Q b k r t → QueryBounded adversary n Q b k r t q →
        let budget := t + c * simulationCost Q b k q T
        let adv := prfAdvantage (Cslib.Crypto.PRF.multiKey F Q) (denote adversary n Q b k r t)
        (∃ (reduction : Program) (coins : ℕ),
          RunsWithin reduction n 1 b k coins budget ∧
          QueryBounded reduction n 1 b k coins budget q ∧
          adv ≤ (Q : ℝ) * prfAdvantage F
            (fun tape => singleTree (denote reduction n 1 b k coins budget tape))) ∧
        adv ≤ (Q : ℝ) * bestSingleAdvantage n b k q budget F := by
  obtain ⟨c, hc, h⟩ := exists_concrete_reduction
  refine ⟨c, hc, fun n Q b k r t q T F ev adv hev hrun hq => ?_⟩
  intro budget advantage
  obtain ⟨red, coins, h1, h2, h3⟩ := h n Q b k r t q T F ev adv hev hrun hq
  exact ⟨⟨red, coins, h1, h2, h3⟩, h3.trans
    (mul_le_mul_of_nonneg_left (le_bestSingleAdvantage h1 h2) (Nat.cast_nonneg Q))⟩

/-! ### The uniform reduction -/

-- The uniform RAM reduction: one program for all security parameters, which computes the
-- instance count, draws a position below `m n ≥ Q n` and runs the planting simulation.
theorem exists_uniformPlantProgram (Q b k : ℕ → ℕ)
    (F : (n : ℕ) → Bits (k n) → Bits (b n) → Bits (k n))
    (hQ : PolynomiallyBounded Q) (hQt : Cslib.Complexity.IsPolyTime Q)
    (hb : PolynomiallyBounded b) (hk : PolynomiallyBounded k)
    (hF : ∃ (evaluator : Program) (T : Polynomial ℕ), ∀ n,
      EvaluatesWithin evaluator n (b n) (k n) (T.eval n) (F n))
    (r : ℕ → ℕ) (hr : PolynomiallyBounded r) (program : Program) (t : Polynomial ℕ)
    (hrun : ∀ n, RunsWithin program n (Q n) (b n) (k n) (r n) (t.eval n)) :
    ∃ (r' m : ℕ → ℕ) (reduction : Program) (t' p : Polynomial ℕ),
      PolynomiallyBounded r' ∧ (∀ n, Q n ≤ m n ∧ 0 < m n ∧ m n ≤ p.eval n) ∧
      (∀ n, RunsWithin reduction n 1 (b n) (k n) (r' n) (t'.eval n)) ∧
      ∀ n, ∃ e : Bits (r' n) ≃ Fin (m n) × (Fin (Q n) → Bits (k n)) × Bits (r n) ×
          (Fin (t.eval n) → Bits (k n)),
        ∀ tape (O : Bits (b n) → Bits (k n)),
          (singleTree (denote reduction n 1 (b n) (k n) (r' n) (t'.eval n) tape)).run O =
          (multiKeyReductionUniform (F n) (t.eval n)
            (denote program n (Q n) (b n) (k n) (r n) (t.eval n)) (m n) (e tape)).run O := by
  obtain ⟨clock, p, hclock⟩ := StackRAM.clock_program (regBase program) (regionBase program)
    (Nat.le_add_right _ _) hQ hQt t
  obtain ⟨ev, T, hev⟩ := hF
  obtain ⟨M, hM⟩ := hQ
  obtain ⟨K, hK⟩ := hk
  obtain ⟨B, hB⟩ := hb
  obtain ⟨R, hR⟩ := hr
  let red := assemble program ev (loader (regBase program) (regionBase program) clock)
  let t' := runBound p t B K M T
  let r' := fun n => (Q n).size + (Q n * k n + t.eval n * k n + r n)
  refine ⟨r', fun n => 2 ^ (Q n).size, red, t', 2 * M + 1,
    ⟨M + (M * K + t * K + R), ?_⟩, ?_, ?_, ?_⟩
  · intro n
    have hs := (size_le_val (Q n)).trans (hM n)
    simp only [r', Polynomial.eval_add, Polynomial.eval_mul]
    gcongr <;> first | exact hM n | exact hK n | exact hR n
  · intro n
    refine ⟨(Nat.lt_size_self _).le, by positivity, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]
    exact (size_padding _).trans (by gcongr; exact hM n)
  · intro n z oracle
    obtain ⟨d, hd, hpos, -⟩ := full_run hclock (hev n) (hrun n)
      (runBound_spec (hB n) (hK n) (hM n)) z (fun x => oracle (0, x))
    have he : (fun p : Fin 1 × Bits (b n) => oracle (0, p.2)) = oracle := by
      funext p
      rw [show (0, p.2) = p from Prod.ext (Subsingleton.elim _ _) rfl]
    rw [he] at hd
    exact ⟨d, hd, hpos⟩
  · intro n
    refine ⟨fullSplit (Q n) (k n) (t.eval n) (r n), ?_⟩
    intro z O
    obtain ⟨d, hd, -, hm⟩ := full_run hclock (hev n) (hrun n)
      (runBound_spec (hB n) (hK n) (hM n)) z O
    rw [run_singleTree, denote, OracleComp.run_bind]
    erw [hd]
    exact hm

theorem severalIndependentKeys_asymptotic :
    ∀ (Q b k : ℕ → ℕ) (F : (n : ℕ) → Bits (k n) → Bits (b n) → Bits (k n)),
      PolynomiallyBounded Q → Cslib.Complexity.IsPolyTime Q →
      PolynomiallyBounded b → PolynomiallyBounded k →
      (∃ (evaluator : Program) (T : Polynomial ℕ), ∀ n,
        EvaluatesWithin evaluator n (b n) (k n) (T.eval n) (F n)) →
      (∀ r : ℕ → ℕ, PRFSecure F (SinglePPT b k r)) →
      ∀ r : ℕ → ℕ, PRFSecure (fun n => Cslib.Crypto.PRF.multiKey (F n) (Q n))
        (MultiPPT Q b k r) := by
  intro Q b k F hQ hQt hb hk hF hsec r D hD
  obtain ⟨hr, program, t, hprog⟩ := hD
  obtain ⟨r', m, red, t', p, hr', hm, hrun', heq⟩ :=
    exists_uniformPlantProgram Q b k F hQ hQt hb hk hF r hr program t (fun n => (hprog n).1)
  let D' : (n : ℕ) → Bits (r' n) → OracleComp (Bits (b n)) (Bits (k n)) Bool :=
    fun n tape => singleTree (denote red n 1 (b n) (k n) (r' n) (t'.eval n) tape)
  have hD' : SinglePPT b k r' D' := ⟨hr', red, t', fun n => ⟨hrun' n, rfl⟩⟩
  have hneg : NegligibleAdv fun n => prfAdvantage (F n) (D' n) := hsec r' D' hD'
  have hbound : ∀ n, prfAdvantage (multiKey (F n) (Q n)) (D n) ≤
      ((p.eval n : ℕ) : ℝ) * prfAdvantage (F n) (D' n) := by
    intro n
    obtain ⟨e, he⟩ := heq n
    have : NeZero (m n) := ⟨(hm n).2.1.ne'⟩
    have hcongr := prfAdvantage_congr_equiv (F n) e (D₁ := D' n) (fun s O => he s O)
    rw [(hprog n).2, prfAdvantage_multiKey_eq_mul (F n)
      (fun s => queryBounded_denote program n (Q n) (b n) (k n) (r n) (t.eval n) s) (hm n).1,
      ← hcongr]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hm n).2.2) (abs_nonneg _)
  have hdecay := (hneg.superpolynomialDecay
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)).polynomial_mul
      (p.map (Nat.castRingHom ℝ))
  refine (NegligibleAdv.of_superpolynomialDecay hdecay).mono fun n => ?_
  simp only [Polynomial.eval_natCast_map, Nat.coe_castRingHom]
  exact hbound n

/-- **Several independent PRF keys, concrete security and its asymptotic consequence.**
For `F` mapping `k`-bit keys and `b`-bit inputs to `k`-bit outputs, computed by an oracle-free
program in at most `T` steps (`EvaluatesWithin`), and `Q` independent uniform keys, a
distinguisher that halts within `t` steps on every oracle and `r`-bit coin tape (`RunsWithin`)
and makes at most `q` queries in total has advantage at most `Q * ε`, where `ε` is the best
single-key advantage with at most `q` queries and time at most
`t + c * (Qk + qT + q(k+b) ⌈log₂ max(2, q)⌉)`.
The constant `c` is independent of all lengths, programs, and budgets. There is also a
single-key distinguisher with these resources whose advantage times `Q` bounds the
original advantage, including when `Q = 0` or `k = 0`, where the two worlds coincide.
For polynomial lengths and instance counts, an efficiently evaluated PRF
secure against the uniform polynomial-time class `SinglePPT` is jointly pseudorandom
against `MultiPPT`. The polynomially bounded instance count is computable uniformly in
polynomial time; this supplies the count to the uniform reduction. Security quantifies over
every polynomial coin-length bound, so the
reduction's additional random bits remain covered by the assumption.

Source: M. Bellare, R. Canetti and H. Krawczyk, *Pseudorandom Functions Revisited: The Cascade
Construction and its Concrete Security*, FOCS 1996, pp. 514–523, full-version Lemma 3.3.
The RAM convention and the lower-bounded integer logarithm specify the concrete cost model.
The source states the concrete bound for `m ≥ 1` keys, with time measured in its own RAM model;
the source does not prove the asymptotic statement. `Cslib.Crypto.PRF.multiKey_prf_of_prf`
proves the query-bounded hybrid without running time.
-/
public theorem severalIndependentKeys :
    (∃ c : ℕ, 0 < c ∧
      ∀ (n Q b k r t q T : ℕ) (F : Bits k → Bits b → Bits k)
        (evaluator adversary : Program),
        EvaluatesWithin evaluator n b k T F →
        RunsWithin adversary n Q b k r t → QueryBounded adversary n Q b k r t q →
        let budget := t + c * simulationCost Q b k q T
        let adv := prfAdvantage (Cslib.Crypto.PRF.multiKey F Q) (denote adversary n Q b k r t)
        (∃ (reduction : Program) (coins : ℕ),
          RunsWithin reduction n 1 b k coins budget ∧
          QueryBounded reduction n 1 b k coins budget q ∧
          adv ≤ (Q : ℝ) * prfAdvantage F
            (fun tape => singleTree (denote reduction n 1 b k coins budget tape))) ∧
        adv ≤ (Q : ℝ) * bestSingleAdvantage n b k q budget F) ∧
    (∀ (Q b k : ℕ → ℕ) (F : (n : ℕ) → Bits (k n) → Bits (b n) → Bits (k n)),
      PolynomiallyBounded Q → Cslib.Complexity.IsPolyTime Q →
      PolynomiallyBounded b → PolynomiallyBounded k →
      (∃ (evaluator : Program) (T : Polynomial ℕ), ∀ n,
        EvaluatesWithin evaluator n (b n) (k n) (T.eval n) (F n)) →
      (∀ r : ℕ → ℕ, PRFSecure F (SinglePPT b k r)) →
      ∀ r : ℕ → ℕ, PRFSecure (fun n => Cslib.Crypto.PRF.multiKey (F n) (Q n)) (MultiPPT Q b k r)) :=
  ⟨severalIndependentKeys_concrete, severalIndependentKeys_asymptotic⟩

end Cslib.Crypto.SeveralIndependentKeys
