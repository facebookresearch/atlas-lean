/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.HashFunction

/-!
# Enhanced target collision resistance

Uniform keys are sampled from finite nonempty sets of bitstrings. Adversaries are uniform
polynomial-time machines with a polynomial fair-bit tape, a unary security parameter and
bitstring state between stages. Each second-stage output coordinate has its own machine;
both machines receive the same state and random tape, so their outputs may be correlated.
Computing the coordinates separately covers pair-output PPT algorithms by running their
deterministic, fixed-coin computations twice.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.EnhancedTargetCollisionResistanceWanted

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

abbrev Bits := List Bool

/-- The finite bitstring key space at one security parameter. -/
abbrev Key (keys : Finset Bits) := {k : Bits // k ∈ keys}

/-- Unary parameter, challenge key, saved state and presampled fair-bit tape. -/
abbrev StageTwoInput := Bits × Bits × Bits × Bits

/-- A polynomial-time output coordinate. A machine may use the whole second-stage input or
only the challenge key. The latter includes copying the key with the identity machine.
The full-input constructor allows arbitrary dependence on state and coins. -/
inductive StageTwoAlgorithm where
  | full (run : StageTwoInput → Bits) (poly : IsPolyTime run)
  | keyOnly (run : Bits → Bits) (poly : IsPolyTime run)

def StageTwoAlgorithm.run (A : StageTwoAlgorithm) (x : StageTwoInput) : Bits :=
  match A with
  | .full f _ => f x
  | .keyOnly f _ => f x.2.1

/-- A uniform two-stage PPT algorithm. The first stage receives the unary parameter and its
random tape, and returns a commitment and saved state. The second stage receives the key as
well. Presampling the whole tape permits both stages to share randomness; the saved state
can include the position of the next unused random bit. -/
structure TCRAlgorithm where
  start : Bits × Bits → Bits × Bits
  start_poly : IsPolyTime start
  finish : StageTwoAlgorithm

/-- An enhanced adversary also computes an output key, using the same state and coins as its
output message. -/
structure ETCRAlgorithm extends TCRAlgorithm where
  finishKey : StageTwoAlgorithm

/-- Copying a bitstring is polynomial time. -/
theorem isPolyTime_id_bits : IsPolyTime (id : Bits → Bits) := by
  exact ⟨Turing.idComputableInPolyTime MetaMathlibExt.BitstringEncoding.bitEncode⟩

/-- The TCR reduction retains its two stages and copies the challenge key. -/
def TCRAlgorithm.toEtcr (A : TCRAlgorithm) : ETCRAlgorithm where
  toTCRAlgorithm := A
  finishKey := .keyOnly id isPolyTime_id_bits

/-- This family uses the uniform distribution, with no free key-generation distribution. -/
noncomputable def uniformHashFamily {Y : Type*} (keys : Finset Bits)
    [Nonempty (Key keys)] (hash : Key keys → Bits → Y) : HashFamily (Key keys) Bits Y where
  gen := uniformOfFintype (Key keys)
  hash := hash

/-- An enhanced target-collision adversary: coins, a commitment computed from the coins, and a
second stage that, given the key, returns a key-message pair or nothing. -/
structure ETCRAdversary (K X R : Type*) where
  coins : PMF R
  commit : R → X
  find : K → R → Option (K × X)

/-- A pair `(k', m') ≠ (k, m₀)` with `hash k' m' = hash k m₀`: a collision may change the key,
the message, or both. -/
def IsEnhancedCollision {K X Y : Type*} (hash : K → X → Y) (k : K) (m₀ : X)
    (p : K × X) : Prop :=
  p ≠ (k, m₀) ∧ hash p.1 p.2 = hash k m₀

open Classical in
/-- The enhanced target-collision game: a key `k ← H.gen` and coins `r` are drawn independently,
the adversary commits to `commit r`, and it wins when `find k r` returns a pair that is an
enhanced collision with `(k, commit r)`; returning no pair loses. -/
noncomputable def etcrGame {K X Y R : Type*} (H : HashFamily K X Y)
    (A : ETCRAdversary K X R) : PMF Bool :=
  H.gen.bind fun k => A.coins.map fun r =>
    match A.find k r with
    | none => false
    | some p => decide (IsEnhancedCollision H.hash k (A.commit r) p)

noncomputable def etcrAdvantage {K X Y R : Type*} (H : HashFamily K X Y)
    (A : ETCRAdversary K X R) : ℝ :=
  winProb (etcrGame H A)

-- Undocumented notation, structure fields and auxiliary functions: they get no pages of their own.
attribute [nolint docBlame] Bits StageTwoAlgorithm.run TCRAlgorithm.start TCRAlgorithm.finish
  ETCRAlgorithm.finishKey ETCRAdversary.coins ETCRAdversary.commit ETCRAdversary.find
  etcrAdvantage

/-- Preserve the target and random tape and return the unchanged challenge key. -/
def tcrToEtcr {K X R : Type*} (A : TCRAdversary K X R) : ETCRAdversary K X R where
  coins := A.coins
  commit := A.commit
  find k r := some (k, A.find k r)

/-- Interpret a uniform TCR machine on `p(n)` independent fair bits. -/
noncomputable def tcrInstance (keys : ℕ → Finset Bits) (p : Polynomial ℕ)
    (A : TCRAlgorithm) (n : ℕ) : TCRAdversary (Key (keys n)) Bits (Fin (p.eval n) → Bool) where
  coins := uniformOfFintype (Fin (p.eval n) → Bool)
  commit r := (A.start (List.replicate n true, List.ofFn r)).1
  find k r := A.finish.run (List.replicate n true, k.val,
    (A.start (List.replicate n true, List.ofFn r)).2, List.ofFn r)

/-- Interpret an enhanced machine on the same fair-bit tape. Outputs outside the key space
are failures, rather than collisions under another security parameter. -/
noncomputable def etcrInstance (keys : ℕ → Finset Bits) (p : Polynomial ℕ)
    (A : ETCRAlgorithm) (n : ℕ) :
    ETCRAdversary (Key (keys n)) Bits (Fin (p.eval n) → Bool) where
  coins := uniformOfFintype (Fin (p.eval n) → Bool)
  commit r := (A.start (List.replicate n true, List.ofFn r)).1
  find k r :=
    let x := (List.replicate n true, k.val,
      (A.start (List.replicate n true, List.ofFn r)).2, List.ofFn r)
    let k' := A.finishKey.run x
    if hk' : k' ∈ keys n then some (⟨k', hk'⟩, A.finish.run x) else none

/-- Concrete uniform PPT families with this polynomial fair-bit budget. -/
def PPTTCR (keys : ℕ → Finset Bits) (p : Polynomial ℕ)
    (A : (n : ℕ) → TCRAdversary (Key (keys n)) Bits (Fin (p.eval n) → Bool)) : Prop :=
  ∃ M : TCRAlgorithm, A = tcrInstance keys p M

/-- Concrete uniform PPT enhanced families with this polynomial fair-bit budget. -/
def PPTETCR (keys : ℕ → Finset Bits) (p : Polynomial ℕ)
    (A : (n : ℕ) → ETCRAdversary (Key (keys n)) Bits (Fin (p.eval n) → Bool)) : Prop :=
  ∃ M : ETCRAlgorithm, A = etcrInstance keys p M

/-- Both PPT classes contain concrete machines, for every fair-bit budget. -/
theorem exists_ppt_adversaries (keys : ℕ → Finset Bits) (p : Polynomial ℕ) :
    (∃ A, PPTTCR keys p A) ∧ (∃ A, PPTETCR keys p A) := by
  let M : TCRAlgorithm :=
    { start := id
      start_poly := ⟨Turing.idComputableInPolyTime
        MetaMathlibExt.BitstringEncoding.bitEncode⟩
      finish := .keyOnly id isPolyTime_id_bits }
  exact ⟨⟨tcrInstance keys p M, M, rfl⟩, ⟨etcrInstance keys p M.toEtcr, M.toEtcr, rfl⟩⟩

theorem tcrToEtcr_instance (keys : ℕ → Finset Bits) (p : Polynomial ℕ)
    (A : TCRAlgorithm) (n : ℕ) :
    tcrToEtcr (tcrInstance keys p A n) = etcrInstance keys p A.toEtcr n := by
  unfold tcrToEtcr tcrInstance etcrInstance
  dsimp [TCRAlgorithm.toEtcr, StageTwoAlgorithm.run]
  congr 1
  funext k r
  simp [k.property]

/-- `tcrToEtcr` maps each concrete uniform PPT target-collision family to a concrete uniform
PPT enhanced family. -/
theorem ppt_tcrToEtcr (keys : ℕ → Finset Bits) (p : Polynomial ℕ)
    (A : (n : ℕ) → TCRAdversary (Key (keys n)) Bits (Fin (p.eval n) → Bool))
    (hA : PPTTCR keys p A) : PPTETCR keys p (fun n => tcrToEtcr (A n)) := by
  obtain ⟨M, rfl⟩ := hA
  exact ⟨M.toEtcr, funext (tcrToEtcr_instance keys p M)⟩

/-- The two winning events agree for the key-preserving reduction. -/
theorem etcrAdvantage_tcrToEtcr {K X Y R : Type*} [DecidableEq X] [DecidableEq Y]
    (H : HashFamily K X Y) (A : TCRAdversary K X R) :
    etcrAdvantage H (tcrToEtcr A) = tcrAdvantage H A := by
  classical
  unfold etcrAdvantage tcrAdvantage etcrGame tcrGame
  congr 2
  funext k
  congr 1
  funext r
  change decide _ = decide _
  exact decide_eq_decide.2
    ⟨fun h => ⟨fun he => h.1 (congrArg (Prod.mk k) he.symm), h.2.symm⟩,
      fun h => ⟨fun he => h.1 (congrArg Prod.snd he).symm, h.2.symm⟩⟩

/-- **Enhanced target collision resistance.** For every polynomial fair-bit budget, every
uniform PPT two-stage adversary has negligible probability of winning the enhanced
target-collision game against the uniform hash family: it commits to a message without the
key, then, given an independent uniform key, must return a key-message pair that is an
enhanced collision. -/
def EnhancedTargetCollisionResistant {Y : ℕ → Type*} (keys : ℕ → Finset Bits)
    [∀ n, Nonempty (Key (keys n))] (hash : (n : ℕ) → Key (keys n) → Bits → Y n) : Prop :=
  ∀ p : Polynomial ℕ,
    AsymptoticallySecure (fun n A => etcrAdvantage (uniformHashFamily (keys n) (hash n)) A)
      (PPTETCR keys p)

/-- **Enhanced implies ordinary target collision resistance, for keys of any length.** For each
security parameter $n$, let $K_n$ be a finite nonempty set of bitstrings of arbitrary lengths,
let $Y_n$ be a type with decidable equality, and let $h_n$ be any function sending a key
$k \in K_n$ and a bitstring $m$ to $h_n(k, m) \in Y_n$. Suppose that $(h_n)$ is enhanced target
collision resistant: for every polynomial $p$ with natural coefficients, every uniform PPT
two-stage algorithm with $p(n)$ fair bits that commits to a message $m_0$ without the key and
then, given an independent uniform key $k \in K_n$, outputs a key and a message, outputs a key
$k' \in K_n$ and a message $m'$ with $(k', m') \ne (k, m_0)$ and $h_n(k', m') = h_n(k, m_0)$ only
with negligible probability. Then $(h_n)$ is target collision resistant for every such $p$: every
uniform PPT two-stage algorithm with $p(n)$ fair bits that commits to a message $m_0$ without the
key and then, given an independent uniform key $k \in K_n$, outputs a message $m'$, outputs one
with $m' \ne m_0$ and $h_n(k, m') = h_n(k, m_0)$ only with negligible probability.

Source: derived here. -/
theorem EnhancedTargetCollisionResistant.targetCollisionResistant {Y : ℕ → Type*}
    [∀ n, DecidableEq (Y n)] {keys : ℕ → Finset Bits} [∀ n, Nonempty (Key (keys n))]
    {hash : (n : ℕ) → Key (keys n) → Bits → Y n}
    (h : EnhancedTargetCollisionResistant keys hash) (p : Polynomial ℕ) :
    TargetCollisionResistant (fun n => uniformHashFamily (keys n) (hash n))
      (fun n => Fin (p.eval n) → Bool) (PPTTCR keys p) :=
  AsymptoticallySecure.of_reduction (fun A n => tcrToEtcr (A n)) (ppt_tcrToEtcr keys p)
    negligibleAdv_zero (fun A _ n => by rw [etcrAdvantage_tcrToEtcr, add_zero]) (h p)

-- `EnhancedTargetCollisionResistant.targetCollisionResistant` proves this without the key-length
-- bound `hkeys`, which the statement keeps from the page.
set_option linter.unusedVariables false in
/-- **Enhanced target collision resistance implies target collision resistance.** Keys are
uniform in a finite nonempty bitstring key space; their lengths are polynomially bounded,
as for the source's efficiently generated keys. Both notions quantify over uniform PPT
two-stage algorithms with arbitrary polynomially many fair bits, unary security parameter,
and saved state. The enhanced winning event permits changing the key, message, or both.
The conclusion is `TargetCollisionResistant` for this PPT class and uniform family. The
proof uses `ppt_tcrToEtcr` and `etcrAdvantage_tcrToEtcr`.

Source: S. Halevi and H. Krawczyk, "Strengthening Digital Signatures via Randomized Hashing",
Advances in Cryptology – CRYPTO 2006, Springer, 2006, pp. 41–59. -/
@[nolint unusedArguments]
theorem targetCollisionResistant_of_enhancedTargetCollisionResistant
    {Y : ℕ → Type*} [∀ n, DecidableEq (Y n)] (keys : ℕ → Finset Bits)
    [∀ n, Nonempty (Key (keys n))]
    (hkeys : ∃ q : Polynomial ℕ, ∀ n (k : Key (keys n)), k.val.length ≤ q.eval n)
    (hash : (n : ℕ) → Key (keys n) → Bits → Y n)
    (h : EnhancedTargetCollisionResistant keys hash) :
    ∀ p : Polynomial ℕ, TargetCollisionResistant
      (fun n => uniformHashFamily (keys n) (hash n)) (fun n => Fin (p.eval n) → Bool)
      (PPTTCR keys p) :=
  h.targetCollisionResistant

end Cslib.EnhancedTargetCollisionResistanceWanted
