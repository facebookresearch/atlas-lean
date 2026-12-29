/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Oracle
public import CSLibExt.Crypto.Framework.Advantage
public import CSLibExt.Crypto.Framework.SSP.Package

/-!
# Packages in state-separating proofs

Typed probabilistic oracle programs and their sequential, parallel and session composition.
-/

namespace Cslib.Crypto.StatePackages

open Cslib.Crypto.Framework
open Cslib.Crypto.Framework.SSP (Sessions)

universe u v w

@[expose] public section

/-- An interface specifies the answer type of each oracle query. -/
abbrev Interface := PFunctor.{u, u}

/-- Imported oracle calls and internal sampling from arbitrary discrete distributions. -/
def effects (I : Interface.{u}) : PFunctor.{u + 1, u} :=
  ⟨I.A ⊕ (Σ T : Type u, PMF T), Sum.rec I.B (fun d => d.1)⟩

/-- Terminating adaptive programs with internal random sampling. -/
abbrev Program (I : Interface.{u}) (α : Type v) := (effects I).FreeM α

/-- Include the prerequisite's single-oracle computations without changing their queries. -/
def ofOracleComp {X Y : Type u} {α : Type v} :
    OracleComp X Y α → Program (OracleSig X Y) α
  | .pure a => .pure a
  | .liftBind x k => .liftBind (.inl x) fun y => ofOracleComp (k y)

/-- Evaluate sampling with fresh coins and thread the imported oracles' persistent state. -/
noncomputable def runProgram {I : Interface.{u}} {α : Type v} {R : Type w}
    (O : (q : I.A) → R → PMF (I.B q × R)) : Program I α → R → PMF (α × R)
  | .pure a, r => PMF.pure (a, r)
  | .liftBind (.inl q) k, r =>
      (O q r).bind fun z => runProgram O (k z.1) z.2
  | .liftBind (.inr d) k, r =>
      d.2.bind fun a => runProgram O (k a) r

/-- A package with state type `S`, exported interface `E` and imported interface `I`: an
initial distribution of its state, and, for every exported query `q` and state `s`, a
program that may call the oracles of `I` and draw random values and returns an answer to
`q` and the next state. -/
structure Package (S : Type u) (E I : Interface.{u}) where
  initial : PMF S
  body : (q : E.A) → S → Program I (E.B q × S)

/-- A closed package has an empty imported interface. -/
def IsClosed {S : Type u} {E I : Interface.{u}} (_P : Package S E I) : Prop :=
  IsEmpty I.A

/-- A game is a package together with the fact that it has no imports. -/
structure Game (S : Type u) (E : Interface.{u}) where
  imports : Interface.{u}
  package : Package S E imports
  closed : IsClosed package

/-- An adversary makes adaptive calls to the exported interface and outputs a bit. -/
abbrev Adversary (E : Interface.{u}) := Program E Bool

/-- Execute one exported call, retaining both the local and imported states. -/
noncomputable def runOracle {S R : Type u} {E I : Interface.{u}} (P : Package S E I)
    (O : (q : I.A) → R → PMF (I.B q × R)) (q : E.A) (st : S × R) :
    PMF (E.B q × (S × R)) :=
  (runProgram O (P.body q st.1) st.2).map fun z => (z.1.1, (z.1.2, z.2))

/-- For a game `G`, an exported query `q` and a state `s`, the distribution of the answer to
`q` and of the next state of `G` when `G` runs its code for `q` from `s`; a game calls no
oracle. -/
noncomputable def gameOracle {S : Type u} {E : Interface.{u}} (G : Game S E)
    (q : E.A) (s : S) : PMF (E.B q × S) :=
  (runProgram (fun q (_ : Unit) => (G.closed.false q).elim)
    (G.package.body q s) ()).map Prod.fst

/-- Sample the initial state once, then retain its updates throughout the adversary's run. -/
noncomputable def outputDistribution {S : Type u} {E : Interface.{u}} (G : Game S E)
    (A : Adversary E) : PMF Bool :=
  G.package.initial.bind fun s => (runProgram (gameOracle G) A s).map Prod.fst

/-- For an adversary `A` and games `G₀`, `G₁` with the same exported interface, `|Pr[A outputs
true against G₀] − Pr[A outputs true against G₁]|`. -/
noncomputable def distinguishingAdvantage {S T : Type u} {E : Interface.{u}}
    (A : Adversary E) (G₀ : Game S E) (G₁ : Game T E) : ℝ :=
  advantage (outputDistribution G₀ A) (outputDistribution G₁ A)

/-- The composition operations on packages, each specified by its behaviour against every
stateful import handler: sequential composition (the first package's imports answered by
the second's exports, both states retained), parallel composition (the interfaces tagged
by a sum, only the called component's state updated), and session replication (both
interfaces tagged by session, only the called session's state updated, the initial state
the product law); together with the advantage identity `distinguishingAdvantage A G₀ G₁ =
|Pr[true | G₀] − Pr[true | G₁]|`. -/
structure PackageComposition where
  sequential : {S T : Type u} → {E I J : Interface.{u}} →
    Package S E I → Package T I J → Package (S × T) E J
  sequential_initial : ∀ {S T : Type u} {E I J : Interface.{u}}
    (P : Package S E I) (Q : Package T I J),
    (sequential P Q).initial = P.initial.bind fun s => Q.initial.map fun t => (s, t)
  sequential_call : ∀ {S T R : Type u} {E I J : Interface.{u}}
    (P : Package S E I) (Q : Package T I J)
    (O : (q : J.A) → R → PMF (J.B q × R)) (q : E.A) (s : S) (t : T) (r : R),
    runOracle (sequential P Q) O q ((s, t), r) =
      (runOracle P (runOracle Q O) q (s, (t, r))).map
        fun z => (z.1, ((z.2.1, z.2.2.1), z.2.2.2))
  parallel : {S T : Type u} → {E F I J : Interface.{u}} →
    Package S E I → Package T F J → Package (S × T) (E + F) (I + J)
  parallel_initial : ∀ {S T : Type u} {E F I J : Interface.{u}}
    (P : Package S E I) (Q : Package T F J),
    (parallel P Q).initial = P.initial.bind fun s => Q.initial.map fun t => (s, t)
  parallel_left : ∀ {S T R : Type u} {E F I J : Interface.{u}}
    (P : Package S E I) (Q : Package T F J)
    (O : (q : (I + J).A) → R → PMF ((I + J).B q × R))
    (q : E.A) (s : S) (t : T) (r : R),
    runOracle (parallel P Q) O (.inl q) ((s, t), r) =
      (runOracle P (fun i => O (.inl i)) q (s, r)).map
        fun z => (z.1, ((z.2.1, t), z.2.2))
  parallel_right : ∀ {S T R : Type u} {E F I J : Interface.{u}}
    (P : Package S E I) (Q : Package T F J)
    (O : (q : (I + J).A) → R → PMF ((I + J).B q × R))
    (q : F.A) (s : S) (t : T) (r : R),
    runOracle (parallel P Q) O (.inr q) ((s, t), r) =
      (runOracle Q (fun j => O (.inr j)) q (t, r)).map
        fun z => (z.1, ((s, z.2.1), z.2.2))
  replicate : {S : Type u} → {E I : Interface.{u}} →
    (m : ℕ) → Package S E I →
      Package (Fin m → S) (Sessions m E) (Sessions m I)
  replicate_initial : ∀ {S : Type u} {E I : Interface.{u}} (m : ℕ)
    (P : Package S E I) (s : Fin m → S),
    (replicate m P).initial s = ∏ i, P.initial (s i)
  replicate_call : ∀ {S R : Type u} {E I : Interface.{u}} (m : ℕ) (P : Package S E I)
    (O : (q : (Sessions m I).A) → R → PMF ((Sessions m I).B q × R))
    (i : Fin m) (q : E.A) (s : Fin m → S) (r : R),
    runOracle (replicate m P) O (i, q) (s, r) =
      (runOracle P (fun j => O (i, j)) q (s i, r)).map
        fun z => (z.1, (Function.update s i z.2.1, z.2.2))
  advantage_eq : ∀ {S T : Type u} {E : Interface.{u}}
    (A : Adversary E) (G₀ : Game S E) (G₁ : Game T E),
    distinguishingAdvantage A G₀ G₁ =
      |(outputDistribution G₀ A true).toReal - (outputDistribution G₁ A true).toReal|

end

private theorem runProgram_bind {I : Interface.{u}} {α β R : Type*}
    (O : (q : I.A) → R → PMF (I.B q × R)) (f : α → Program I β) :
    ∀ (c : Program I α) (r : R),
      runProgram O (c.bind f) r =
        (runProgram O c r).bind fun z => runProgram O (f z.1) z.2
  | .pure _, _ => by simp only [PFunctor.FreeM.bind, runProgram, PMF.pure_bind]
  | .liftBind (.inl q) k, r => by
    simp only [PFunctor.FreeM.bind, runProgram, PMF.bind_bind, runProgram_bind O f]
  | .liftBind (.inr d) k, r => by
    simp only [PFunctor.FreeM.bind, runProgram, PMF.bind_bind, runProgram_bind O f]

-- Substitute a program for each import call, threading its local state.
private def inlineProgram {I J : Interface.{u}} {T : Type u} {α β : Type v}
    (h : (q : I.A) → T → Program J (I.B q × T)) (ret : α → T → β) :
    Program I α → T → Program J β
  | .pure a, t => .pure (ret a t)
  | .liftBind (.inl q) k, t => (h q t).bind fun z => inlineProgram h ret (k z.1) z.2
  | .liftBind (.inr d) k, t => .liftBind (.inr d) fun a => inlineProgram h ret (k a) t

private theorem run_inlineProgram {I J : Interface.{u}} {T R : Type u} {α β : Type v}
    (h : (q : I.A) → T → Program J (I.B q × T)) (ret : α → T → β)
    (O : (q : J.A) → R → PMF (J.B q × R)) :
    ∀ (c : Program I α) (t : T) (r : R),
      runProgram O (inlineProgram h ret c t) r =
        (runProgram (fun q (tr : T × R) => (runProgram O (h q tr.1) tr.2).map
          fun z => (z.1.1, (z.1.2, z.2))) c (t, r)).map
          fun z => (ret z.1 z.2.1, z.2.2)
  | .pure _, _, _ => by simp only [inlineProgram, runProgram, PMF.pure_map]
  | .liftBind (.inl q) k, t, r => by
    simp only [inlineProgram, runProgram_bind, runProgram, PMF.map_bind, PMF.bind_map,
      Function.comp_apply, run_inlineProgram h ret O]
  | .liftBind (.inr d) k, t, r => by
    simp only [inlineProgram, runProgram, PMF.map_bind, run_inlineProgram h ret O]

-- Forward each import under a tag and map the returned value.
private def retag {I J : Interface.{u}} {α β : Type v}
    (tag : I.A → J.A) (answer : ∀ q, J.B (tag q) → I.B q) (ret : α → β) :
    Program I α → Program J β
  | .pure a => .pure (ret a)
  | .liftBind (.inl q) k => .liftBind (.inl (tag q)) fun b => retag tag answer ret (k (answer q b))
  | .liftBind (.inr d) k => .liftBind (.inr d) fun a => retag tag answer ret (k a)

private theorem run_retag {I J : Interface.{u}} {α β : Type v} {R : Type w}
    (tag : I.A → J.A) (answer : ∀ q, J.B (tag q) → I.B q) (ret : α → β)
    (O : (q : J.A) → R → PMF (J.B q × R)) :
    ∀ (c : Program I α) (r : R),
      runProgram O (retag tag answer ret c) r =
        (runProgram (fun q r => (O (tag q) r).map (Prod.map (answer q) id)) c r).map
          fun z => (ret z.1, z.2)
  | .pure _, _ => by simp only [retag, runProgram, PMF.pure_map]
  | .liftBind (.inl q) k, r => by
    simp only [retag, runProgram, PMF.map_bind, PMF.bind_map, Function.comp_apply,
      Prod.map_fst, Prod.map_snd, id, run_retag tag answer ret O]
  | .liftBind (.inr d) k, r => by
    simp only [retag, runProgram, PMF.map_bind, run_retag tag answer ret O]

open CSLibExt.Privacy.Fingerprinting (pmfIID pmfIID_zero pmfIID_succ)

private theorem pmfIID_mass {S : Type u} (μ : PMF S) :
    ∀ (m : ℕ) (s : Fin m → S), pmfIID μ m s = ∏ i, μ (s i)
  | 0, s => by
    have hs : s = Fin.elim0 := funext fun i => i.elim0
    rw [pmfIID_zero, hs, PMF.pure_apply_self]
    simp
  | m + 1, s => by
    classical
    rw [pmfIID_succ, PMF.bind_apply, Fin.prod_univ_succ, tsum_eq_single (s 0)]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail s)]
      · simp [Fin.cons_self_tail, pmfIID_mass μ m, Fin.tail]
      · intro t ht
        exact ite_eq_right fun h => ht (by simpa using (congrArg Fin.tail h).symm)
    · intro a ha
      have hne (t : Fin m → S) : s ≠ Fin.cons a t := fun h =>
        ha (by simpa using (congrFun h 0).symm)
      simp [PMF.map_apply, hne]

private noncomputable def sequential {S T : Type u} {E I J : Interface.{u}}
    (P : Package S E I) (Q : Package T I J) : Package (S × T) E J where
  initial := P.initial.bind fun s => Q.initial.map fun t => (s, t)
  body q st := inlineProgram Q.body (fun z t => (z.1, (z.2, t))) (P.body q st.1) st.2

private noncomputable def parallel {S T : Type u} {E F I J : Interface.{u}}
    (P : Package S E I) (Q : Package T F J) : Package (S × T) (E + F) (I + J) where
  initial := P.initial.bind fun s => Q.initial.map fun t => (s, t)
  body q st := match q with
    | .inl e => retag (J := I + J) Sum.inl (fun _ => id)
        (fun z => (z.1, (z.2, st.2))) (P.body e st.1)
    | .inr f => retag (J := I + J) Sum.inr (fun _ => id)
        (fun z => (z.1, (st.1, z.2))) (Q.body f st.2)

private noncomputable def replicate {S : Type u} {E I : Interface.{u}} (m : ℕ)
    (P : Package S E I) : Package (Fin m → S) (Sessions m E) (Sessions m I) where
  initial := pmfIID P.initial m
  body q s := retag (J := Sessions m I) (fun a => (q.1, a)) (fun _ => id)
    (fun z => (z.1, Function.update s q.1 z.2)) (P.body q.2 (s q.1))

/-- **Packages with an initial state law and separate imports, and their composition.**
Packages are stateful probabilistic oracle programs with typed exports and imports and an
initial state law.
Sequential composition answers the first package's imports using the second package's
exports, retaining both states. Parallel composition tags the interfaces and updates only
the called component's state. Replication tags both interfaces by session, updates only
that session, and starts with the product joint law of the initial states.
Games have no imports; adversaries call their exports and output a bit. Their advantage
is the absolute difference of the two probabilities of outputting `true`.

Programs use terminating computation trees and discrete probability mass functions;
no running-time restriction is imposed. Session independence concerns local initial
states and fresh internal samples; connections to shared external packages are explicit
in the imported interface. These operations are requested as data, not a security theorem.

Source: Chris Brzuska et al., *State Separation for Code-Based Game-Playing Proofs*,
Advances in Cryptology – ASIACRYPT 2018, 2018. -/
public noncomputable def statePackages : PackageComposition.{u} where
  sequential := sequential
  sequential_initial := fun _ _ => rfl
  sequential_call := by
    intro S T R E I J P Q O q s t r
    simp only [sequential, runOracle, run_inlineProgram, PMF.map_comp, Function.comp_def]
    rfl
  parallel := parallel
  parallel_initial := fun _ _ => rfl
  parallel_left := by
    intro S T R E F I J P Q O q s t r
    simp only [parallel, runOracle, run_retag, Prod.map_id, PMF.map_id, PMF.map_comp,
      Function.comp_def]
  parallel_right := by
    intro S T R E F I J P Q O q s t r
    simp only [parallel, runOracle, run_retag, Prod.map_id, PMF.map_id, PMF.map_comp,
      Function.comp_def]
  replicate := replicate
  replicate_initial := fun m P s => pmfIID_mass P.initial m s
  replicate_call := by
    intro S R E I m P O i q s r
    simp only [replicate, runOracle, run_retag, Prod.map_id, PMF.map_id, PMF.map_comp,
      Function.comp_def]
  advantage_eq := fun _ _ _ => rfl

end Cslib.Crypto.StatePackages
