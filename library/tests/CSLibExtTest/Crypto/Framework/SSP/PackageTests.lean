/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.SSP.Package

/-!
# Tests for the packages of state-separating proofs

Small packages whose compositions are computed: a counter, its sessions, the identity package in
front of it and indexed sessions of the identity package in front of its sessions, with an
instance of the identity rule; a real and an ideal random function on `Fin 2` told apart with
advantage `1/2`; and a key package shared by two oracles, or not, with an instance of the
interchange law.
-/

namespace Cslib.Crypto.FrameworkTests.SSPPackageTests

open Cslib.Crypto.Framework Cslib.Crypto.Framework.SSP Cslib.Probability.PMF
open CSLibExt.Privacy.Fingerprinting (pmfIID pmfIID_pure)

/-! ### Computation steps -/

-- One step of the lazy run of an oracle algorithm.
private theorem runState_liftBind {σ X Y α : Type} (O : σ → X → PMF (Y × σ)) (x : X)
    (k : Y → OracleComp X Y α) (s : σ) :
    LazySampling.runState O (.liftBind x k) s =
      (O s x).bind fun p => LazySampling.runState O (k p.1) p.2 := rfl

private theorem runState_pure {σ X Y α : Type} (O : σ → X → PMF (Y × σ)) (a : α) (s : σ) :
    LazySampling.runState O (.pure a : OracleComp X Y α) s = PMF.pure (a, s) := rfl

-- A uniform draw from `Fin (n + 1)` in the code of a game.
private theorem evalPMF_uniformThen {P : PFunctor.{0, 0}} {X : Type}
    (O : (a : P.A) → PMF (P.B a)) (n : ℕ)
    (k : Fin (n + 1) → (WithSample uniformFinFamily P).FreeM X) :
    FreeM.evalPMF (withSampleOracle uniformFinFamily O) (uniformThen n k) =
      (uniformOfFintype (Fin (n + 1))).bind fun x =>
        FreeM.evalPMF (withSampleOracle uniformFinFamily O) (k x) := by
  rw [uniformThen, evalPMF_sampleThen,
    ← uniformOfFintype_map_equiv (Equiv.ulift : ULift (Fin (n + 1)) ≃ Fin (n + 1)), PMF.bind_map]
  rfl

private theorem simulate_queryThen' {P Q : PFunctor.{0, 0}} {α : Type}
    (f : (a : P.A) → (WithSample uniformFinFamily Q).FreeM (P.B a)) (q : P.A)
    (k : P.B q → (WithSample uniformFinFamily P).FreeM α) :
    simulate f (queryThen q k) = (f q).bind fun b => simulate f (k b) := rfl

private theorem simulate_queryThen_pure' {P Q : PFunctor.{0, 0}}
    (f : (a : P.A) → (WithSample uniformFinFamily Q).FreeM (P.B a)) (q : P.A) :
    simulate f (queryThen q pure) = f q := by
  change (f q).bind (fun b => PFunctor.FreeM.pure b) = f q
  exact PFunctor.FreeM.bind_pure _

private theorem simulate_pure' {P Q : PFunctor.{0, 0}} {α : Type}
    (f : (a : P.A) → (WithSample uniformFinFamily Q).FreeM (P.B a)) (x : α) :
    simulate f (pure x : (WithSample uniformFinFamily P).FreeM α) = pure x := rfl

/-! ### A counter, its sessions and identity packages -/

-- One oracle, `inc ()`: it returns the count and increments it.
private noncomputable abbrev counter : Game uniformFinFamily (OracleSig Unit ℕ) where
  State := ℕ
  init := PMF.pure 0
  code _ n := pure (n, n + 1)

private theorem counter_oracle (n : ℕ) : counter.oracle n () = PMF.pure (n, n + 1) := rfl

-- Two calls see the counts `0` and `1`: the composition threads the state of the counter.
private def twice : OracleComp Unit ℕ Bool :=
  .liftBind () fun x => .liftBind () fun y => .pure (x == 0 && y == 1)

example : ((Adversary.ofOracleComp twice).comp counter).outcome = PMF.pure true := by
  rw [Package.outcome_ofOracleComp]
  simp only [counter_oracle, twice, runState_liftBind, runState_pure, PMF.pure_bind, PMF.pure_map]
  rfl

private theorem sessions_counter_oracle (s : Fin 2 → ℕ) (i : Fin 2) :
    Package.oracle (E := OracleSig (Fin 2 × Unit) ℕ) (Package.sessions 2 counter) s (i, ()) =
      PMF.pure (s i, Function.update s i (s i + 1)) := rfl

-- Two calls to session `0` and then one to session `1` see the counts `0`, `1` and `0`: the
-- sessions have separate states.
private def twiceThenOther : OracleComp (Fin 2 × Unit) ℕ Bool :=
  .liftBind (0, ()) fun x => .liftBind (0, ()) fun y => .liftBind (1, ()) fun z =>
    .pure (x == 0 && y == 1 && z == 0)

example : ((Adversary.ofOracleComp twiceThenOther).comp (Package.sessions 2 counter)).outcome =
    PMF.pure true := by
  rw [Package.outcome_ofOracleComp]
  change (pmfIID (PMF.pure 0) 2).bind _ = _
  rw [pmfIID_pure, PMF.pure_bind]
  simp only [twiceThenOther, runState_liftBind, runState_pure, sessions_counter_oracle,
    PMF.pure_bind, PMF.pure_map]
  simp

-- The identity package forwards each call: `identity ◦ counter` counts as the counter does.
private theorem identity_counter_oracle
    (st : (Package.identity (OracleSig Unit ℕ) ◦ counter).State) :
    (Package.identity _ ◦ counter).oracle st () = PMF.pure (st.2, st.1, st.2 + 1) := by
  obtain ⟨u, n⟩ := st
  rw [Package.oracle_comp]
  simp only [Package.identity, Package.stateless]
  rw [runProbabilisticOracle_map, runProbabilisticOracle_queryThen, counter_oracle, PMF.pure_bind,
    runProbabilisticOracle_pure, PMF.pure_map, PMF.pure_map]
  rfl

example : ((Adversary.ofOracleComp twice).comp (Package.identity _ ◦ counter)).outcome =
    PMF.pure true := by
  rw [Package.outcome_ofOracleComp]
  change ((PMF.pure PUnit.unit).bind fun u => (PMF.pure 0).map fun n => (u, n)).bind _ = _
  rw [PMF.pure_bind, PMF.pure_map, PMF.pure_bind]
  simp only [twice, runState_liftBind, runState_pure, identity_counter_oracle, PMF.pure_bind,
    PMF.pure_map]
  rfl

-- The identity rule gives the outcome against the counter alone.
example : ((Adversary.ofOracleComp twice).comp (Package.identity _ ◦ counter)).outcome =
    ((Adversary.ofOracleComp twice).comp counter).outcome :=
  ((Package.CodeEquiv.refl _).comp (Package.identity_comp counter)).outcome_eq

-- Two sessions of the identity package with indexed imports, in front of two counters: session
-- `i` of the identity forwards its call to counter `i`.
private theorem indexed_counters_oracle
    (st : (Package.sessionsIndexed 2 (Package.identity (OracleSig Unit ℕ)) ◦
      Package.sessions 2 counter).State) (i : Fin 2) :
    Package.oracle (E := OracleSig (Fin 2 × Unit) ℕ)
        (Package.sessionsIndexed 2 (Package.identity (OracleSig Unit ℕ)) ◦
          Package.sessions 2 counter) st (i, ()) =
      PMF.pure (st.2 i, Function.update st.1 i PUnit.unit,
        Function.update st.2 i (st.2 i + 1)) := by
  obtain ⟨u, s⟩ := st
  rw [Package.oracle_comp]
  simp only [Package.sessionsIndexed, Package.identity, Package.stateless]
  rw [runProbabilisticOracle_map, simulate_map, simulate_queryThen_pure',
    runProbabilisticOracle_map, runProbabilisticOracle_queryThen, sessions_counter_oracle,
    PMF.pure_bind, runProbabilisticOracle_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  rfl

example : ((Adversary.ofOracleComp twiceThenOther).comp
      (Package.sessionsIndexed 2 (Package.identity (OracleSig Unit ℕ)) ◦
        Package.sessions 2 counter)).outcome =
    PMF.pure true := by
  rw [Package.outcome_ofOracleComp]
  change ((pmfIID (PMF.pure PUnit.unit) 2).bind fun u =>
    (pmfIID (PMF.pure 0) 2).map fun s => (u, s)).bind _ = _
  rw [pmfIID_pure, pmfIID_pure, PMF.pure_bind, PMF.pure_map, PMF.pure_bind]
  simp only [twiceThenOther, runState_liftBind, runState_pure, indexed_counters_oracle,
    PMF.pure_bind, PMF.pure_map]
  simp

/-! ### A real and an ideal random function -/

-- The real function `x ↦ x + k` with a uniform key `k`, drawn by the initial distribution, and the
-- ideal one, a random function sampled lazily.
private noncomputable abbrev realRF : Game uniformFinFamily (OracleSig (Fin 2) (Fin 2)) where
  State := Fin 2
  init := uniformOfFintype (Fin 2)
  code x k := pure (x + k, k)

private noncomputable abbrev idealRF : Game uniformFinFamily (OracleSig (Fin 2) (Fin 2)) where
  State := Fin 2 → Option (Fin 2)
  init := PMF.pure fun _ => none
  code x T := match T x with
    | some y => pure (y, T)
    | none => uniformThen 1 fun y => pure (y, Function.update T x (some y))

private theorem realRF_oracle (k x : Fin 2) : realRF.oracle k x = PMF.pure (x + k, k) := rfl

private theorem idealRF_oracle_none (T : Fin 2 → Option (Fin 2)) (x : Fin 2) (hx : T x = none) :
    idealRF.oracle T x =
      (uniformOfFintype (Fin 2)).bind fun y => PMF.pure (y, Function.update T x (some y)) := by
  simp only [Package.oracle, hx]
  rw [evalPMF_uniformThen]
  rfl

-- Query `0` and `1` and say whether the answers differ.
private def distinct : OracleComp (Fin 2) (Fin 2) Bool :=
  .liftBind 0 fun y₀ => .liftBind 1 fun y₁ => .pure (y₀ != y₁)

private theorem realRF_outcome :
    ((Adversary.ofOracleComp distinct).comp realRF).outcome = PMF.pure true := by
  rw [Package.outcome_ofOracleComp]
  simp only [realRF_oracle, distinct, runState_liftBind, runState_pure, PMF.pure_bind, PMF.pure_map]
  have h : ∀ k : Fin 2, (0 + k != 1 + k) = true := by decide
  simp only [h]
  exact PMF.bind_const _ _

private theorem idealRF_outcome : ((Adversary.ofOracleComp distinct).comp idealRF).outcome =
    (uniformOfFintype (Fin 2)).bind fun y₀ =>
      (uniformOfFintype (Fin 2)).map fun y₁ => y₀ != y₁ := by
  rw [Package.outcome_ofOracleComp]
  simp only [distinct, runState_liftBind, runState_pure, PMF.pure_bind]
  rw [idealRF_oracle_none _ _ rfl, PMF.bind_bind, PMF.map_bind]
  refine congrArg (fun f => (uniformOfFintype (Fin 2)).bind f) (funext fun y₀ => ?_)
  simp only [PMF.pure_bind]
  rw [idealRF_oracle_none _ _ (by simp), PMF.bind_bind, PMF.map_bind]
  simp only [PMF.pure_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  rfl

private theorem winProb_distinct : winProb ((uniformOfFintype (Fin 2)).bind fun y₀ =>
    (uniformOfFintype (Fin 2)).map fun y₁ => y₀ != y₁) = 1 / 2 := by
  rw [winProb, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [PMF.map_apply, tsum_fintype, Fin.sum_univ_two, uniformOfFintype_apply,
    Fintype.card_fin]
  norm_num
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp))
    (ENNReal.mul_ne_top (by simp) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

-- The two outputs of the real function always differ, those of the ideal one half of the time.
example : advantage (Adversary.ofOracleComp distinct) realRF idealRF = 1 / 2 := by
  rw [SSP.advantage, Cslib.Crypto.Framework.advantage, realRF_outcome, idealRF_outcome,
    winProb_distinct, winProb_pure]
  norm_num

-- So the two functions are not code equivalent.
example : ¬ realRF ≡ᶜ idealRF := by
  intro h
  have := (Package.CodeEquiv.refl (Adversary.ofOracleComp distinct)).advantage_eq
    (Package.CodeEquiv.refl realRF) h
  rw [SSP.advantage, SSP.advantage, Cslib.Crypto.Framework.advantage_self, realRF_outcome,
    idealRF_outcome, Cslib.Crypto.Framework.advantage, winProb_distinct, winProb_pure] at this
  norm_num at this

/-! ### A key shared by two oracles -/

private inductive KeyQ
  | gen
  | set (k : Fin 2)
  | get

private abbrev KeySig : PFunctor.{0, 0} := OracleSig KeyQ (Fin 2)

-- Brzuska et al.'s key package with one-bit keys: GEN draws the key and SET sets it, each only
-- while no key is set, and GET returns the key. A call that their assertions forbid returns `0`
-- and changes nothing.
private noncomputable abbrev key : Game uniformFinFamily KeySig where
  State := Option (Fin 2)
  init := PMF.pure none
  code
    | .gen, none => uniformThen 1 fun k => pure (0, some k)
    | .set k, none => pure (0, some k)
    | .get, s => pure (s.getD 0, s)
    | _, s => pure (0, s)

private theorem key_oracle_gen : key.oracle none .gen =
    (uniformOfFintype (Fin 2)).bind fun k => PMF.pure (0, some k) := by
  simp only [Package.oracle]
  rw [evalPMF_uniformThen]
  rfl

private theorem key_oracle_get (s : Option (Fin 2)) :
    key.oracle s .get = PMF.pure (s.getD 0, s) := rfl

-- The adversary's GEN, forwarded to the key package.
private noncomputable abbrev genFwd : Package uniformFinFamily (OracleSig Unit (Fin 2)) KeySig :=
  Package.stateless fun _ => queryThen KeyQ.gen pure

-- One-time pad with the key of the key package.
private noncomputable abbrev enc : Package uniformFinFamily (OracleSig (Fin 2) (Fin 2)) KeySig :=
  Package.stateless fun m => queryThen KeyQ.get fun k => pure (m + k)

private abbrev OtpSig : PFunctor.{0, 0} := OracleSig Unit (Fin 2) + OracleSig (Fin 2) (Fin 2)

-- GEN and ENC share the key.
private noncomputable abbrev otp : Game uniformFinFamily OtpSig := (genFwd ∥ enc) ◦ key

private theorem otp_oracle_gen (s : PUnit × PUnit) : otp.oracle (s, none) (Sum.inl ()) =
    (uniformOfFintype (Fin 2)).bind fun k => PMF.pure ((0 : Fin 2), s, some k) := by
  rw [Package.oracle_comp]
  simp only [Package.par, Package.stateless]
  rw [runProbabilisticOracle_map, runProbabilisticOracle_map,
    runProbabilisticOracle_queryThen, key_oracle_gen]
  simp only [PMF.bind_bind, PMF.pure_bind, runProbabilisticOracle_pure, PMF.map_bind,
    PMF.pure_map]
  rfl

private theorem otp_oracle_enc (s : PUnit × PUnit) (k m : Fin 2) :
    otp.oracle (s, some k) (Sum.inr m) = PMF.pure ((m + k : Fin 2), s, some k) := by
  rw [Package.oracle_comp]
  simp only [Package.par, Package.stateless]
  rw [runProbabilisticOracle_map, runProbabilisticOracle_map,
    runProbabilisticOracle_queryThen, key_oracle_get]
  simp only [PMF.pure_bind, runProbabilisticOracle_pure, PMF.pure_map]
  rfl

private theorem otp_init : otp.init = PMF.pure ((PUnit.unit, PUnit.unit), none) := by
  simp only [Package.comp, Package.par, Package.stateless, PMF.pure_bind, PMF.pure_map]

private noncomputable def genThenEncZero : (WithSample uniformFinFamily OtpSig).FreeM Bool :=
  queryThen (Sum.inl ()) fun _ => queryThen (Sum.inr 0) fun (c : Fin 2) => pure (c == 0)

-- GEN and then ENC(0): the ciphertext is the key, uniform.
private theorem otp_outcome : ((Adversary.ofProgram genThenEncZero).comp otp).outcome =
    (uniformOfFintype (Fin 2)).map fun k => k == 0 := by
  rw [Package.outcome_ofProgram]
  unfold genThenEncZero
  rw [otp_init, PMF.pure_bind, runProbabilisticOracle_queryThen, otp_oracle_gen, PMF.bind_bind,
    PMF.map_bind]
  simp only [PMF.pure_bind, runProbabilisticOracle_queryThen, runProbabilisticOracle_pure]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  rw [otp_oracle_enc, PMF.pure_bind, PMF.pure_map, zero_add]
  rfl

-- So the ciphertext of `0` is `0` half of the time.
example : winProb ((Adversary.ofProgram genThenEncZero).comp otp).outcome = 1 / 2 := by
  have h : (Finset.univ.filter fun k : Fin 2 => (k == 0) = true).card = 1 := by decide
  rw [otp_outcome, winProb_map_uniform, h, Fintype.card_fin]
  norm_num

-- GEN and ENC with separate keys: ENC uses the key of a package whose GEN is never called, so the
-- ciphertext of `0` is always `0`.
private noncomputable abbrev otpSeparate : Game uniformFinFamily OtpSig :=
  (genFwd ◦ key) ∥ (enc ◦ key)

private theorem otpSeparate_init :
    otpSeparate.init = PMF.pure ((PUnit.unit, none), (PUnit.unit, none)) := by
  simp only [Package.comp, Package.par, Package.stateless, PMF.pure_bind, PMF.pure_map]

private theorem genKey_oracle (u : PUnit) : (genFwd ◦ key).oracle (u, none) () =
    (uniformOfFintype (Fin 2)).bind fun k => PMF.pure ((0 : Fin 2), u, some k) := by
  rw [Package.oracle_comp]
  simp only [Package.stateless]
  rw [runProbabilisticOracle_map, runProbabilisticOracle_queryThen, key_oracle_gen]
  simp only [PMF.bind_bind, PMF.pure_bind, runProbabilisticOracle_pure, PMF.map_bind,
    PMF.pure_map]
  rfl

private theorem encKey_oracle (u : PUnit) (s : Option (Fin 2)) (m : Fin 2) :
    (enc ◦ key).oracle (u, s) m = PMF.pure ((m + s.getD 0 : Fin 2), u, s) := by
  rw [Package.oracle_comp]
  simp only [Package.stateless]
  rw [runProbabilisticOracle_map, runProbabilisticOracle_queryThen, key_oracle_get]
  simp only [PMF.pure_bind, runProbabilisticOracle_pure, PMF.pure_map]
  rfl

example : ((Adversary.ofProgram genThenEncZero).comp otpSeparate).outcome = PMF.pure true := by
  rw [Package.outcome_ofProgram]
  unfold genThenEncZero
  rw [otpSeparate_init, PMF.pure_bind, runProbabilisticOracle_queryThen, Package.oracle_par_inl,
    genKey_oracle]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map,
    runProbabilisticOracle_queryThen]
  refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
  rw [Package.oracle_par_inr, encKey_oracle, PMF.pure_map, PMF.pure_bind,
    runProbabilisticOracle_pure, PMF.pure_map]
  rfl

-- The right-hand side of the interchange law for `genFwd`, `key`, `enc` and `key`.
private noncomputable abbrev otpInterchanged : Game uniformFinFamily OtpSig :=
  genFwd.parSum enc ◦ (key ∥ key)

private theorem otpInterchanged_init :
    otpInterchanged.init = PMF.pure ((PUnit.unit, PUnit.unit), (none, none)) := by
  simp only [Package.comp, Package.par, Package.mapImports, Package.stateless, PMF.pure_bind,
    PMF.pure_map]

private theorem parSum_code_inl {E₁ E₂ I₁ I₂ : PFunctor.{0, 0}} (P : Package uniformFinFamily E₁ I₁)
    (R : Package uniformFinFamily E₂ I₂) (a : E₁.A) (st : P.State × R.State) :
    (P.parSum R).code (.inl a) st =
      (simulate (fun q => queryThen (Sum.inl q) pure) (P.code a st.1)).map
        fun p => (p.1, p.2, st.2) :=
  rfl

private theorem parSum_code_inr {E₁ E₂ I₁ I₂ : PFunctor.{0, 0}} (P : Package uniformFinFamily E₁ I₁)
    (R : Package uniformFinFamily E₂ I₂) (a : E₂.A) (st : P.State × R.State) :
    (P.parSum R).code (.inr a) st =
      (simulate (fun q => queryThen (Sum.inr q) pure) (R.code a st.2)).map
        fun p => (p.1, st.1, p.2) :=
  rfl

private theorem otpInterchanged_oracle_gen (u : PUnit × PUnit) (t : Option (Fin 2)) :
    otpInterchanged.oracle (u, (none, t)) (Sum.inl ()) =
      (uniformOfFintype (Fin 2)).bind fun k => PMF.pure ((0 : Fin 2), u, (some k, t)) := by
  rw [Package.oracle_comp, parSum_code_inl]
  simp only [Package.stateless]
  rw [simulate_map, simulate_queryThen_pure', runProbabilisticOracle_map,
    runProbabilisticOracle_map, runProbabilisticOracle_queryThen,
    Package.oracle_par_inl, key_oracle_gen]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, runProbabilisticOracle_pure]
  rfl

private theorem otpInterchanged_oracle_enc (u : PUnit × PUnit) (s t : Option (Fin 2)) (m : Fin 2) :
    otpInterchanged.oracle (u, (s, t)) (Sum.inr m) =
      PMF.pure ((m + t.getD 0 : Fin 2), u, (s, t)) := by
  rw [Package.oracle_comp, parSum_code_inr]
  simp only [Package.stateless]
  rw [simulate_map, runProbabilisticOracle_map,
    runProbabilisticOracle_map, simulate_queryThen', runProbabilisticOracle_bind,
    runProbabilisticOracle_queryThen, Package.oracle_par_inr, key_oracle_get]
  simp only [PMF.pure_bind, PMF.pure_map, runProbabilisticOracle_pure, simulate_pure']
  rfl

example : ((Adversary.ofProgram genThenEncZero).comp otpInterchanged).outcome = PMF.pure true := by
  rw [Package.outcome_ofProgram]
  unfold genThenEncZero
  rw [otpInterchanged_init, PMF.pure_bind, runProbabilisticOracle_queryThen,
    otpInterchanged_oracle_gen]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.pure_bind, runProbabilisticOracle_queryThen]
  refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
  rw [otpInterchanged_oracle_enc, PMF.pure_bind, runProbabilisticOracle_pure, PMF.pure_map]
  rfl

-- The interchange law gives the same outcome.
example : ((Adversary.ofProgram genThenEncZero).comp otpSeparate).outcome =
    ((Adversary.ofProgram genThenEncZero).comp otpInterchanged).outcome :=
  ((Package.CodeEquiv.refl _).comp (Package.interchange genFwd key enc key)).outcome_eq

end Cslib.Crypto.FrameworkTests.SSPPackageTests
