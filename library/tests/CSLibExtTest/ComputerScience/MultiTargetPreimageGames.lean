/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MultiTargetPreimageGames

/-!
# Multi-target and one-more preimage games: tests

The main theorem on two toy schemes: one over `Bool` whose trapdoor function is the
identity, and one collapsing `Bool` to `Unit` whose trapdoor function is many-to-one with
a proper domain. Honest signatures are preimages, the one-more game is unwinnable both
strictly below and at the budget, and the budget-zero embedding preserves the outcome
distribution for a failing, a hitting and a missing multi-target adversary, hence the
success probability. The hitting adversary wins with probability one and the missing one
with probability zero, so the embedding relates games that can be won.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
-/

namespace CSLibExtTest.ComputerScience.MultiTargetPreimageGames

open Cslib.Crypto.Preimage
open Cslib.Crypto.Framework (SigScheme winProb)
open Cslib.Crypto.Framework.FreeM (isQueryBounded_pure isQueryBounded_liftBind)

/-- A toy trapdoor function on `Bool`: the preimage of a target is the target itself. -/
private noncomputable def toyScheme : SigScheme Bool Unit Unit Bool where
  gen := PMF.pure ((), ())
  sign := fun _ y => PMF.pure y
  verify := fun _ y x => x == y

/-- Every signature is in the domain. -/
private def toyDomain : Unit → Set Bool := fun _ => Set.univ

/-- The trapdoor function is the identity. -/
private def toyFun : Unit → Bool → Bool := fun _ x => x

/-- Verification accepts exactly the identity preimage. -/
private theorem toy_hverify (pk : Unit) (y x : Bool) :
    toyScheme.verify pk y x = true ↔ x ∈ toyDomain pk ∧ toyFun pk x = y := by
  have hv : toyScheme.verify pk y x = (x == y) := rfl
  have hd : toyDomain pk = Set.univ := rfl
  have hf : toyFun pk x = x := rfl
  rw [hv, hd, hf, beq_iff_eq]
  simp

/-- Honest signatures verify. -/
private theorem toy_hcorrect : toyScheme.Correct := by
  intro kp hkp m σ hσ
  have hgen : toyScheme.gen = PMF.pure ((), ()) := rfl
  have hsign : ∀ (sk : Unit) (y : Bool), toyScheme.sign sk y = PMF.pure y := fun sk y => rfl
  rw [hgen, PMF.mem_support_pure_iff] at hkp
  rw [hsign, PMF.mem_support_pure_iff] at hσ
  subst hkp
  subst hσ
  have hv : toyScheme.verify ((), ()).1 σ σ = (σ == σ) := rfl
  rw [hv]
  cases σ <;> decide

/-- The main theorem on the toy scheme. -/
private theorem toy_multiTarget_oneMore :
    (∀ kp ∈ toyScheme.gen.support, ∀ y, ∀ x ∈ (toyScheme.sign kp.2 y).support,
      x ∈ toyDomain kp.1 ∧ toyFun kp.1 x = y) ∧
    (∀ (N b : ℕ) (R : Type) (coins : PMF R) (A : OneMoreAdversary Bool Unit Bool R N b),
      N ≤ b → winProb (oneMoreGame toyScheme N b coins A) = 0) ∧
    (∀ (N : ℕ) (R : Type) (coins : PMF R)
      (A : Unit → (Fin N → Bool) → R → Option (Fin N × Bool)),
      oneMoreGame toyScheme N 0 coins (toOneMore A) =
        multiTargetGame toyScheme N coins A) :=
  multiTarget_oneMore toyScheme toyFun toyDomain toy_hverify toy_hcorrect

/-- Honest signatures are preimages: the supported signature on `true` is `true`. -/
example : ∀ x ∈ (toyScheme.sign () true).support, x ∈ toyDomain () ∧ toyFun () x = true := by
  have hmem : ((), ()) ∈ toyScheme.gen.support := by
    have hgen : toyScheme.gen = PMF.pure ((), ()) := rfl
    rw [hgen, PMF.mem_support_pure_iff]
  exact toy_multiTarget_oneMore.1 ((), ()) hmem true

/-- A one-more adversary that requests nothing and answers nothing. -/
private def silentAdversary (N b : ℕ) : OneMoreAdversary Bool Unit Bool Unit N b :=
  fun _ _ _ => ⟨.pure (fun _ => none), isQueryBounded_pure b _⟩

/-- With fewer targets than the budget allows, the one-more game never succeeds. -/
example : winProb (oneMoreGame toyScheme 2 3 (PMF.pure ()) (silentAdversary 2 3)) = 0 :=
  toy_multiTarget_oneMore.2.1 2 3 Unit (PMF.pure ()) (silentAdversary 2 3) (by decide)

/-- The game is unwinnable also when the budget merely covers the targets. -/
example : winProb (oneMoreGame toyScheme 2 2 (PMF.pure ()) (silentAdversary 2 2)) = 0 :=
  toy_multiTarget_oneMore.2.1 2 2 Unit (PMF.pure ()) (silentAdversary 2 2) (by decide)

/-- A one-more adversary that makes one preimage request and answers nothing. -/
private def queryOnceAdversary : OneMoreAdversary Bool Unit Bool Unit 2 3 :=
  fun _ _ _ => ⟨.liftBind true (fun _ => .pure (fun _ => none)),
    isQueryBounded_liftBind (fun _ => isQueryBounded_pure 2 _)⟩

/-- One request does not help against two targets with budget three. -/
example : winProb (oneMoreGame toyScheme 2 3 (PMF.pure ()) queryOnceAdversary) = 0 :=
  toy_multiTarget_oneMore.2.1 2 3 Unit (PMF.pure ()) queryOnceAdversary (by decide)

/-- A multi-target adversary that always fails. -/
private def failAdversary (N : ℕ) : Unit → (Fin N → Bool) → Unit → Option (Fin N × Bool) :=
  fun _ _ _ => none

/-- A multi-target adversary that plays slot `0` with the challenge target itself. -/
private def playZeroAdversary : Unit → (Fin 2 → Bool) → Unit → Option (Fin 2 × Bool) :=
  fun _ targets _ => some (0, targets 0)

/-- A multi-target adversary that plays slot `0` with the wrong preimage. -/
private def playWrongAdversary : Unit → (Fin 2 → Bool) → Unit → Option (Fin 2 × Bool) :=
  fun _ targets _ => some (0, !(targets 0))

/-- The budget-zero embedding preserves the outcome distribution when the adversary fails. -/
example : oneMoreGame toyScheme 2 0 (PMF.pure ()) (toOneMore (failAdversary 2)) =
    multiTargetGame toyScheme 2 (PMF.pure ()) (failAdversary 2) :=
  toy_multiTarget_oneMore.2.2 2 Unit (PMF.pure ()) (failAdversary 2)

/-- The budget-zero embedding preserves the outcome distribution on a hit. -/
example : oneMoreGame toyScheme 2 0 (PMF.pure ()) (toOneMore playZeroAdversary) =
    multiTargetGame toyScheme 2 (PMF.pure ()) playZeroAdversary :=
  toy_multiTarget_oneMore.2.2 2 Unit (PMF.pure ()) playZeroAdversary

/-- The budget-zero embedding preserves the outcome distribution on a miss. -/
example : oneMoreGame toyScheme 2 0 (PMF.pure ()) (toOneMore playWrongAdversary) =
    multiTargetGame toyScheme 2 (PMF.pure ()) playWrongAdversary :=
  toy_multiTarget_oneMore.2.2 2 Unit (PMF.pure ()) playWrongAdversary

/-- The budget-zero embedding preserves the success probability. -/
example : winProb (oneMoreGame toyScheme 2 0 (PMF.pure ()) (toOneMore playZeroAdversary)) =
    winProb (multiTargetGame toyScheme 2 (PMF.pure ()) playZeroAdversary) := by
  rw [toy_multiTarget_oneMore.2.2]

/-- The hitting adversary always succeeds: its win probability is one. -/
example : winProb (multiTargetGame toyScheme 2 (PMF.pure ()) playZeroAdversary) = 1 := by
  have hself : ∀ b : Bool, (b == b) = true := fun b => by cases b <;> rfl
  have hmap : ∀ (kp : Unit × Unit) (targets : Fin 2 → Bool),
      (PMF.pure ()).map (fun r => match playZeroAdversary kp.1 targets r with
        | none => false
        | some (i, s) => toyScheme.verify kp.1 (targets i) s) = PMF.pure true := by
    intro kp targets
    rw [PMF.pure_map]
    congr 1
    have hA : playZeroAdversary kp.1 targets () = some (0, targets 0) := rfl
    simp only [hA]
    have hv : toyScheme.verify kp.1 (targets 0) (targets 0) = ((targets 0) == (targets 0)) := rfl
    rw [hv]
    exact hself (targets 0)
  have hmid : ∀ kp : Unit × Unit,
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)).bind (fun targets =>
        (PMF.pure ()).map (fun r => match playZeroAdversary kp.1 targets r with
          | none => false
          | some (i, s) => toyScheme.verify kp.1 (targets i) s)) = PMF.pure true := by
    intro kp
    have hfun : (fun targets : Fin 2 → Bool => (PMF.pure ()).map (fun r =>
        match playZeroAdversary kp.1 targets r with
        | none => false
        | some (i, s) => toyScheme.verify kp.1 (targets i) s)) = (fun _ => PMF.pure true) :=
      funext fun targets => hmap kp targets
    rw [hfun]
    exact PMF.bind_const _ _
  have hgame : multiTargetGame toyScheme 2 (PMF.pure ()) playZeroAdversary = PMF.pure true := by
    unfold multiTargetGame
    trans toyScheme.gen.bind (fun _ => PMF.pure true)
    · congr 1
      funext kp
      exact hmid kp
    · exact PMF.bind_const _ _
  rw [hgame]
  simp

/-- The missing adversary never succeeds: its win probability is zero. -/
example : winProb (multiTargetGame toyScheme 2 (PMF.pure ()) playWrongAdversary) = 0 := by
  have hmiss : ∀ b : Bool, ((!b) == b) = false := fun b => by cases b <;> rfl
  have hmap : ∀ (kp : Unit × Unit) (targets : Fin 2 → Bool),
      (PMF.pure ()).map (fun r => match playWrongAdversary kp.1 targets r with
        | none => false
        | some (i, s) => toyScheme.verify kp.1 (targets i) s) = PMF.pure false := by
    intro kp targets
    rw [PMF.pure_map]
    congr 1
    have hA : playWrongAdversary kp.1 targets () = some (0, !(targets 0)) := rfl
    simp only [hA]
    have hv : toyScheme.verify kp.1 (targets 0) (!(targets 0)) = (((!(targets 0))) == (targets 0)) := rfl
    rw [hv]
    exact hmiss (targets 0)
  have hmid : ∀ kp : Unit × Unit,
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)).bind (fun targets =>
        (PMF.pure ()).map (fun r => match playWrongAdversary kp.1 targets r with
          | none => false
          | some (i, s) => toyScheme.verify kp.1 (targets i) s)) = PMF.pure false := by
    intro kp
    have hfun : (fun targets : Fin 2 → Bool => (PMF.pure ()).map (fun r =>
        match playWrongAdversary kp.1 targets r with
        | none => false
        | some (i, s) => toyScheme.verify kp.1 (targets i) s)) = (fun _ => PMF.pure false) :=
      funext fun targets => hmap kp targets
    rw [hfun]
    exact PMF.bind_const _ _
  have hgame : multiTargetGame toyScheme 2 (PMF.pure ()) playWrongAdversary = PMF.pure false := by
    unfold multiTargetGame
    trans toyScheme.gen.bind (fun _ => PMF.pure false)
    · congr 1
      funext kp
      exact hmid kp
    · exact PMF.bind_const _ _
  rw [hgame]
  simp

/-- A toy trapdoor function collapsing `Bool` to `Unit`: both signatures map to `()`. -/
private noncomputable def manyToOneScheme : SigScheme Unit Unit Unit Bool where
  gen := PMF.pure ((), ())
  sign := fun _ _ => PMF.pure true
  verify := fun _ _ x => x

/-- Only `true` is in the domain; `false` maps to `()` but is rejected. -/
private def manyToOneDomain : Unit → Set Bool := fun _ => {true}

/-- The trapdoor function is constant, hence many-to-one. -/
private def manyToOneFun : Unit → Bool → Unit := fun _ _ => ()

/-- Verification accepts exactly domain elements mapping to the target. -/
private theorem manyToOne_hverify (pk : Unit) (y : Unit) (x : Bool) :
    manyToOneScheme.verify pk y x = true ↔ x ∈ manyToOneDomain pk ∧ manyToOneFun pk x = y := by
  have hv : manyToOneScheme.verify pk y x = x := rfl
  have hd : manyToOneDomain pk = {true} := rfl
  have hf : manyToOneFun pk x = () := rfl
  rw [hv, hd, hf]
  cases y
  simp

/-- Honest signatures verify. -/
private theorem manyToOne_hcorrect : manyToOneScheme.Correct := by
  intro kp hkp m σ hσ
  have hgen : manyToOneScheme.gen = PMF.pure ((), ()) := rfl
  have hsign : ∀ (sk : Unit) (y : Unit), manyToOneScheme.sign sk y = PMF.pure true := fun sk y => rfl
  rw [hgen, PMF.mem_support_pure_iff] at hkp
  rw [hsign, PMF.mem_support_pure_iff] at hσ
  subst hkp
  subst hσ
  rfl

/-- The main theorem on the many-to-one scheme. -/
private theorem manyToOne_multiTarget_oneMore :
    (∀ kp ∈ manyToOneScheme.gen.support, ∀ y, ∀ x ∈ (manyToOneScheme.sign kp.2 y).support,
      x ∈ manyToOneDomain kp.1 ∧ manyToOneFun kp.1 x = y) ∧
    (∀ (N b : ℕ) (R : Type) (coins : PMF R) (A : OneMoreAdversary Unit Unit Bool R N b),
      N ≤ b → winProb (oneMoreGame manyToOneScheme N b coins A) = 0) ∧
    (∀ (N : ℕ) (R : Type) (coins : PMF R)
      (A : Unit → (Fin N → Unit) → R → Option (Fin N × Bool)),
      oneMoreGame manyToOneScheme N 0 coins (toOneMore A) =
        multiTargetGame manyToOneScheme N coins A) :=
  multiTarget_oneMore manyToOneScheme manyToOneFun manyToOneDomain manyToOne_hverify manyToOne_hcorrect

/-- The trapdoor function is many-to-one: both signatures map to `()`. -/
example : manyToOneFun () true = manyToOneFun () false := rfl

/-- The domain is proper: `false` maps to `()` but is rejected. -/
example : false ∉ manyToOneDomain () := by
  have hd : manyToOneDomain () = {true} := rfl
  rw [hd]
  simp

/-- A one-more adversary on the collapsing scheme that requests nothing. -/
private def silentManyToOneAdversary (N b : ℕ) : OneMoreAdversary Unit Unit Bool Unit N b :=
  fun _ _ _ => ⟨.pure (fun _ => none), isQueryBounded_pure b _⟩

/-- The collapsing scheme's one-more game is unwinnable when `N ≤ b`. -/
example : winProb (oneMoreGame manyToOneScheme 2 3 (PMF.pure ()) (silentManyToOneAdversary 2 3)) = 0 :=
  manyToOne_multiTarget_oneMore.2.1 2 3 Unit (PMF.pure ()) (silentManyToOneAdversary 2 3) (by decide)

/-- A multi-target adversary on the collapsing scheme that always plays `true`. -/
private def playTrueAdversary : Unit → (Fin 2 → Unit) → Unit → Option (Fin 2 × Bool) :=
  fun _ _ _ => some (0, true)

/-- A multi-target adversary on the collapsing scheme that always plays `false`. -/
private def playFalseAdversary : Unit → (Fin 2 → Unit) → Unit → Option (Fin 2 × Bool) :=
  fun _ _ _ => some (0, false)

/-- The collapsing scheme's hitting adversary always succeeds. -/
example : winProb (multiTargetGame manyToOneScheme 2 (PMF.pure ()) playTrueAdversary) = 1 := by
  have hmap : ∀ (kp : Unit × Unit) (targets : Fin 2 → Unit),
      (PMF.pure ()).map (fun r => match playTrueAdversary kp.1 targets r with
        | none => false
        | some (i, s) => manyToOneScheme.verify kp.1 (targets i) s) = PMF.pure true := by
    intro kp targets
    rw [PMF.pure_map]
    congr 1
  have hmid : ∀ kp : Unit × Unit,
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Unit)).bind (fun targets =>
        (PMF.pure ()).map (fun r => match playTrueAdversary kp.1 targets r with
          | none => false
          | some (i, s) => manyToOneScheme.verify kp.1 (targets i) s)) = PMF.pure true := by
    intro kp
    have hfun : (fun targets : Fin 2 → Unit => (PMF.pure ()).map (fun r =>
        match playTrueAdversary kp.1 targets r with
        | none => false
        | some (i, s) => manyToOneScheme.verify kp.1 (targets i) s)) = (fun _ => PMF.pure true) :=
      funext fun targets => hmap kp targets
    rw [hfun]
    exact PMF.bind_const _ _
  have hgame : multiTargetGame manyToOneScheme 2 (PMF.pure ()) playTrueAdversary = PMF.pure true := by
    unfold multiTargetGame
    trans manyToOneScheme.gen.bind (fun _ => PMF.pure true)
    · congr 1
      funext kp
      exact hmid kp
    · exact PMF.bind_const _ _
  rw [hgame]
  simp

/-- The collapsing scheme's missing adversary never succeeds. -/
example : winProb (multiTargetGame manyToOneScheme 2 (PMF.pure ()) playFalseAdversary) = 0 := by
  have hmap : ∀ (kp : Unit × Unit) (targets : Fin 2 → Unit),
      (PMF.pure ()).map (fun r => match playFalseAdversary kp.1 targets r with
        | none => false
        | some (i, s) => manyToOneScheme.verify kp.1 (targets i) s) = PMF.pure false := by
    intro kp targets
    rw [PMF.pure_map]
    congr 1
  have hmid : ∀ kp : Unit × Unit,
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Unit)).bind (fun targets =>
        (PMF.pure ()).map (fun r => match playFalseAdversary kp.1 targets r with
          | none => false
          | some (i, s) => manyToOneScheme.verify kp.1 (targets i) s)) = PMF.pure false := by
    intro kp
    have hfun : (fun targets : Fin 2 → Unit => (PMF.pure ()).map (fun r =>
        match playFalseAdversary kp.1 targets r with
        | none => false
        | some (i, s) => manyToOneScheme.verify kp.1 (targets i) s)) = (fun _ => PMF.pure false) :=
      funext fun targets => hmap kp targets
    rw [hfun]
    exact PMF.bind_const _ _
  have hgame : multiTargetGame manyToOneScheme 2 (PMF.pure ()) playFalseAdversary = PMF.pure false := by
    unfold multiTargetGame
    trans manyToOneScheme.gen.bind (fun _ => PMF.pure false)
    · congr 1
      funext kp
      exact hmid kp
    · exact PMF.bind_const _ _
  rw [hgame]
  simp

/-- The budget-zero embedding preserves the collapsing scheme's outcome distribution. -/
example : oneMoreGame manyToOneScheme 2 0 (PMF.pure ()) (toOneMore playTrueAdversary) =
    multiTargetGame manyToOneScheme 2 (PMF.pure ()) playTrueAdversary :=
  manyToOne_multiTarget_oneMore.2.2 2 Unit (PMF.pure ()) playTrueAdversary

end CSLibExtTest.ComputerScience.MultiTargetPreimageGames
