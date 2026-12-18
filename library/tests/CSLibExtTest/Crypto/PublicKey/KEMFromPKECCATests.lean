/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.KEMFromPKECCA

/-!
# Tests for CCA-secure key encapsulation from public-key encryption

* `idPKE M`, the public-key scheme over `M` whose ciphertext is the message, is correct, and so
  is its KEM `idKEM` with keys in `Bool`; decapsulating `k` gives `k`.
* With the message space `Fin 3` containing `Bool` by `false ↦ 0` and `true ↦ 1`, the
  ciphertext `1` decapsulates to `true`, and `2`, a message that is no key, is rejected.
* The decapsulation oracle answers `⊥` on the challenge encapsulation and decapsulates any other.
* `keyCheck` guesses "random" when the candidate key is not the encapsulation. Its KEM CPA
  advantage against `idKEM` is `1/4`, so is its KEM CCA advantage as a CCA adversary making no
  queries, and so is the public-key CCA advantage of its reduction, by `kemCcaAdvantage_ofPKE`;
  the distinguishing advantage is `1/2`.
* `flipQuery` learns the key from one decapsulation query, of the other encapsulation; it has the
  same CCA experiment as `keyCheck`, and its reduction makes at most one decryption query.
-/

@[expose] public section

namespace Cslib.Crypto.KEMFromPKECCATests

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.KEM FreeM OracleComp Finset
open Cslib.Probability.PMF (uniformOfFintype)

/-! ### The identity scheme and its KEM -/

/-- The public-key scheme over `M` whose ciphertext is the message itself. -/
noncomputable def idPKE (M : Type) : PKEScheme M Unit Unit M where
  gen := PMF.pure ((), ())
  enc _ m := PMF.pure m
  dec _ c := some c

theorem idPKE_correct (M : Type) : (idPKE M).Correct := by
  intro _ _ m c hc
  rw [idPKE, PMF.support_pure, Set.mem_singleton_iff] at hc
  rw [hc]
  rfl

/-- The KEM of `idPKE Bool`, with keys in `Bool`: the encapsulation of `k` is `k`. -/
noncomputable abbrev idKEM : KEMScheme Bool Unit Unit Bool :=
  KEMScheme.ofPKE (idPKE Bool) (Function.Embedding.refl Bool)

example : idKEM.Correct := KEMScheme.ofPKE_correct (idPKE_correct Bool) _

example (k : Bool) : idKEM.decaps () k = some k :=
  Function.partialInv_left (Function.Embedding.refl Bool).injective k

/-- `Bool` inside `Fin 3`: `false ↦ 0`, `true ↦ 1`. -/
def boolFin3 : Bool ↪ Fin 3 := ⟨fun b => if b then 1 else 0, by decide⟩

/-- The KEM, with keys in `Bool`, of the identity scheme over `Fin 3`. -/
noncomputable abbrev fin3KEM : KEMScheme Bool Unit Unit (Fin 3) :=
  KEMScheme.ofPKE (idPKE (Fin 3)) boolFin3

example : fin3KEM.Correct := KEMScheme.ofPKE_correct (idPKE_correct (Fin 3)) _

example : fin3KEM.decaps () 1 = some true :=
  Function.partialInv_left boolFin3.injective true

/-- The ciphertext `2` decrypts to a message that is no key, so decapsulation rejects it. -/
example : fin3KEM.decaps () 2 = none := by
  change Function.partialInv boolFin3 2 = none
  rw [Option.eq_none_iff_forall_ne_some]
  intro k hk
  have h := (boolFin3.injective.isPartialInv k 2).1 hk
  revert h
  cases k <;> decide

/-! ### The decapsulation oracle -/

example (ch : Bool) : decapsOracle idKEM () ch ch = PMF.pure none := by
  simp [decapsOracle]

example (ch : Bool) : decapsOracle idKEM () ch (!ch) = PMF.pure (some (!ch)) := by
  simp only [decapsOracle, Bool.eq_not_self, ite_false]
  exact congrArg PMF.pure (Function.partialInv_left (Function.Embedding.refl Bool).injective _)

/-! ### A concrete advantage -/

/-- The CPA adversary that guesses "random" when the candidate key is not the encapsulation. -/
noncomputable def keyCheck : KEMAdversary Unit Bool Bool Unit where
  coins := PMF.pure ()
  guess _ e k _ := !decide (k = e)

theorem kemExp_keyCheck_false : kemExp idKEM keyCheck false = PMF.pure false := by
  simp [kemExp, keyCheck, challengeKey, KEMScheme.ofPKE, idPKE, PMF.pure_map]

theorem kemExp_keyCheck_true :
    kemExp idKEM keyCheck true =
      (uniformOfFintype (Bool × Bool)).map fun p => !decide (p.2 = p.1) := by
  simp only [kemExp, keyCheck, challengeKey, KEMScheme.ofPKE, idPKE, ite_true, PMF.pure_bind,
    PMF.pure_map, PMF.bind_bind, Function.Embedding.refl_apply]
  simp only [PMF.map, Function.comp_def]
  exact uniformOfFintype_bind_bind fun a b => PMF.pure (!decide (b = a))

theorem kemAdvantage_keyCheck : kemAdvantage idKEM keyCheck = 1 / 4 := by
  have h : winProb (kemExp idKEM keyCheck true) = 1 / 2 := by
    rw [kemExp_keyCheck_true, winProb_map_uniform]
    have hc : (univ.filter fun p : Bool × Bool => (!decide (p.2 = p.1)) = true).card = 2 := by
      decide
    rw [hc]
    simp [Fintype.card_prod]
    norm_num
  rw [kemAdvantage_eq, advantage, h, kemExp_keyCheck_false, winProb_pure]
  norm_num

example : advantage (kemExp idKEM keyCheck true) (kemExp idKEM keyCheck false) = 1 / 2 := by
  have := kemAdvantage_eq idKEM keyCheck
  rw [kemAdvantage_keyCheck] at this
  linarith

/-- As a CCA adversary that makes no queries, `keyCheck` has KEM CCA advantage `1/4`. -/
theorem kemCcaAdvantage_keyCheck : kemCcaAdvantage idKEM keyCheck.toCCA = 1 / 4 := by
  rw [kemCcaAdvantage_toCCA, kemAdvantage_keyCheck]

/-- Its reduction has public-key CCA advantage `1/4` against the identity scheme, and its
distinguishing advantage is twice that. -/
example : pubCcaAdvantage (idPKE Bool) (keyCheck.toCCA.toPubCCA (Function.Embedding.refl Bool)) =
    1 / 4 := by
  rw [← (kemCcaAdvantage_ofPKE _ _ _).1, kemCcaAdvantage_keyCheck]

example : advantage (kemCcaExp idKEM keyCheck.toCCA true) (kemCcaExp idKEM keyCheck.toCCA false) =
    1 / 2 := by
  rw [(kemCcaAdvantage_ofPKE _ _ _).2, ← (kemCcaAdvantage_ofPKE _ _ _).1, kemCcaAdvantage_keyCheck]
  norm_num

/-! ### A decapsulation query -/

/-- The CCA adversary that asks for the decapsulation of the other encapsulation `!e` and
guesses "random" when the answer is not `!k`. -/
noncomputable def flipQuery : KEMCCAAdversary Unit Bool Bool Unit where
  coins := PMF.pure ()
  guess _ e k _ := query (!e) fun a => pure (!decide (a = some (!k)))

example : flipQuery.QueryBounded 1 := fun _ _ _ _ _ => trivial

example : (flipQuery.toPubCCA (Function.Embedding.refl Bool)).QueryBounded 1 :=
  KEMCCAAdversary.toPubCCA_queryBounded _ fun _ _ _ _ _ => trivial

/-- Against `idKEM`, the query reveals the key: `flipQuery` has the CCA experiment of `keyCheck`. -/
theorem kemCcaExp_flipQuery (b : Bool) :
    kemCcaExp idKEM flipQuery b = kemCcaExp idKEM keyCheck.toCCA b := by
  simp only [kemCcaExp, flipQuery, KEMAdversary.toCCA, keyCheck, query, evalPMF_liftBind,
    evalPMF_pure, decapsOracle, Bool.eq_not_self, ite_false, PMF.pure_bind]
  congr 1; funext kp; congr 1; funext ke; congr 1; funext k
  rw [show idKEM.decaps kp.2 (!ke.2) = some (!ke.2) from
    Function.partialInv_left (Function.Embedding.refl Bool).injective _]
  cases k <;> cases ke.2 <;> rfl

example : kemCcaAdvantage idKEM flipQuery = 1 / 4 := by
  rw [kemCcaAdvantage, kemCcaGame, funext kemCcaExp_flipQuery, ← kemCcaGame, ← kemCcaAdvantage,
    kemCcaAdvantage_keyCheck]

end Cslib.Crypto.KEMFromPKECCATests
