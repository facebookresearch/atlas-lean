/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.WeakPRF
public import CSLibExt.Crypto.Framework.Presampling
public import CSLibExt.Crypto.SymmetricKey.PRFExperiments
public import Mathlib.Data.ZMod.Defs

/-!
# Tests for weak pseudorandom functions

* **The reduction on a small instance.** An adversary that makes two calls on `ZMod 5` and checks
  that both answers come from `x ↦ x + 1`: with the tape `(1, 3)` the reduction queries `1` and
  `3` and outputs the adversary's verdict on the answers; with a tape of one input it stops at the
  second call and outputs `false`.
* **A perfect weak PRF.** With keys that are whole functions, `F k x = k x`, the two worlds
  coincide: every adversary has weak PRF advantage `0`, and the family is a weak PRF relative to
  every class.
* **A broken weak PRF.** The constant keyed function `F k x = false`, on any finite nonempty set of
  inputs, against the adversary that outputs whether the answer to its first call is `false`: the
  real world outputs `true` surely, the random world with probability `1 / 2`, so the weak PRF
  advantage is `1 / 2` and the family is not a weak PRF relative to the class of that adversary.
  It is PRF-secure relative to the empty class of distinguishers, so `weakPRFSecure_of_prfSecure`
  needs its assumption relating the classes.
* **Output length zero.** With outputs in `{0,1}^0` every family is PRF-secure relative to every
  class, so no family is a weak PRF that is not a PRF: the conclusion of
  `exists_weakPRFSecure_and_not_prfSecure` fails without its hypothesis that the output length is
  positive infinitely often.
-/

@[expose] public section

namespace Cslib.Crypto.WeakPRFTests

open Cslib.Crypto.PRF Cslib.Crypto.Framework

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

/-! ### The reduction on a small instance -/

/-- Make two calls and output whether both answers are the successors of their inputs. -/
def twoCalls : Unit → OracleComp Unit (ZMod 5 × ZMod 5) Bool :=
  fun _ => .query () fun p => .query () fun p' => .done (decide (p.2 = p.1 + 1 ∧ p'.2 = p'.1 + 1))

example : (weakPRFReduction 2 twoCalls ((), ![1, 3])).queries (· + 1) = [1, 3] := by decide

example : (weakPRFReduction 2 twoCalls ((), ![1, 3])).run (· + 1) = true := by decide

/-- Against `x ↦ 2 x` the second answer, `2 * 3 = 1`, is not `3 + 1`. -/
example : (weakPRFReduction 2 twoCalls ((), ![1, 3])).run (· * 2) = false := by decide

/-- With a tape of one input the reduction stops at the second call, after one query. -/
example : (weakPRFReduction 1 twoCalls ((), ![1])).run (· + 1) = false ∧
    (weakPRFReduction 1 twoCalls ((), ![1])).queries (· + 1) = [1] := by decide

/-! ### A perfect weak PRF -/

section Perfect

variable {X Y S : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype S] [Nonempty S]

/-- With keys that are whole functions the two worlds coincide. -/
theorem weakPRFAdvantage_apply (D : S → OracleComp Unit (X × Y) Bool) :
    weakPRFAdvantage (fun (k : X → Y) x => k x) D = 0 :=
  advantage_self _

/-- So this family is a weak PRF relative to every class of adversary families. -/
example {X Y S : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (Admissible : ((n : ℕ) → S n → OracleComp Unit (X n × Y n) Bool) → Prop) :
    WeakPRFSecure (fun n (k : X n → Y n) x => k x) Admissible := fun D _ => by
  simpa only [weakPRFAdvantage_apply] using negligibleAdv_zero

end Perfect

/-! ### A broken weak PRF -/

section Broken

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Make one call and output whether its answer is `false`. -/
def firstAnswerFalse : Unit → OracleComp Unit (X × Bool) Bool :=
  fun _ => .query () fun p => .done (!p.2)

/-- The real world outputs `true` surely: every answer is `(x, false)`. -/
theorem weakPRFReal_const_firstAnswerFalse :
    weakPRFReal (fun (_ : Unit) (_ : X) => false) firstAnswerFalse = PMF.pure true := by
  simp only [weakPRFReal, firstAnswerFalse, FreeM.evalPMF_liftBind, FreeM.evalPMF_pure',
    PMF.bind_map]
  simp [Function.comp_def, PMF.bind_const]

/-- The random world outputs `true` with probability `1 / 2`: at a fresh uniform input `x`, the
value `f x` of a uniform function is a uniform bit. -/
theorem weakPRFRand_firstAnswerFalse [DecidableEq X] :
    weakPRFRand (firstAnswerFalse (X := X)) = (U Bool).map not := by
  simp only [weakPRFRand, firstAnswerFalse, FreeM.evalPMF_liftBind, FreeM.evalPMF_pure',
    PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  have h : ∀ x : X, ((U ((X → Bool) × Unit)).bind fun ω => PMF.pure (!ω.1 x)) =
      (U Bool).map not := by
    intro x
    change (U ((X → Bool) × Unit)).map (fun ω => (fun f : X → Bool => !f x) ω.1) = _
    refine (uniformOfFintype_map_fst (β := Unit) (fun f : X → Bool => !f x)).trans ?_
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique Unit Bool),
      ← uniformOfFintype_map_restrict (A := Bool) (⟨fun _ => x, fun _ _ _ => rfl⟩ : Unit ↪ X),
      PMF.map_comp, PMF.map_comp]
    rfl
  simp only [h, PMF.bind_const]

/-- The constant keyed function has weak PRF advantage `1 / 2` against the adversary. -/
theorem weakPRFAdvantage_const_firstAnswerFalse [DecidableEq X] :
    weakPRFAdvantage (fun (_ : Unit) (_ : X) => false) firstAnswerFalse = 1 / 2 := by
  rw [weakPRFAdvantage, weakPRFReal_const_firstAnswerFalse, weakPRFRand_firstAnswerFalse,
    advantage, winProb_map_uniform]
  have hc : (Finset.univ.filter fun b : Bool => (!b) = true).card = 1 := by decide
  rw [hc]
  simp only [winProb, PMF.pure_apply_self, ENNReal.toReal_one, Fintype.card_bool]
  norm_num

/-- The constant family is not a weak PRF relative to the class of the adversary family. -/
theorem not_weakPRFSecure_const {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, DecidableEq (X n)] :
    ¬ WeakPRFSecure (fun n (_ : Unit) (_ : X n) => false)
      (fun D => D = fun _ => firstAnswerFalse) := by
  intro h
  have := h _ rfl
  simp only [weakPRFAdvantage_const_firstAnswerFalse] at this
  exact not_negligibleAdv_const (by norm_num : (0 : ℝ) < 1 / 2) this

/-- It is PRF-secure relative to the empty class of distinguishers, so the conclusion of
`weakPRFSecure_of_prfSecure` fails without its assumption relating the classes. -/
example {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)] :
    (∀ q : ℕ → ℕ, PRFSecure (S := fun n => Unit × (Fin (q n) → X n))
      (fun n (_ : Unit) (_ : X n) => false) fun _ => False) ∧
    ¬ WeakPRFSecure (fun n (_ : Unit) (_ : X n) => false)
      (fun D => D = fun _ => firstAnswerFalse) :=
  ⟨fun _ _ h => h.elim, not_weakPRFSecure_const⟩

end Broken

/-! ### Output length zero -/

/-- With outputs in `{0,1}^0` every keyed function has PRF advantage `0`. -/
theorem prfAdvantage_of_outputLength_zero {K X S : Type*} [Fintype K] [Nonempty K] [Fintype X]
    [DecidableEq X] [Fintype S] [Nonempty S] (F : K → X → Fin 0 → Bool)
    (D : S → OracleComp X (Fin 0 → Bool) Bool) : prfAdvantage F D = 0 := by
  set g : S → Bool := fun s => (D s).run fun _ _ => false
  have hreal : prfReal F D = (U S).map g := by
    have : (fun ω : K × S => (D ω.2).run (F ω.1)) = fun ω => g ω.2 := by
      funext ω
      rw [Subsingleton.elim (F ω.1) (fun _ _ => false)]
    rw [prfReal, this, uniformOfFintype_map_prod]
    simp only [PMF.bind_const]
  have hrand : prfRand D = (U S).map g := by
    have : (fun ω : (X → Fin 0 → Bool) × S => (D ω.2).run ω.1) = fun ω => g ω.2 := by
      funext ω
      rw [Subsingleton.elim ω.1 (fun _ _ => false)]
    rw [prfRand, this, uniformOfFintype_map_prod]
    simp only [PMF.bind_const]
  rw [prfAdvantage, hreal, hrand, sub_self, abs_zero]

/-- So for output length `0` no family is a weak PRF that is not a PRF, whatever the classes. -/
example {K S : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)]
    [∀ n, Nonempty (S n)]
    (AdmPRF : (q : ℕ → ℕ) → ((n : ℕ) → S n × (Fin (q n) → Fin n → Bool) →
      OracleComp (Fin n → Bool) (Fin 0 → Bool) Bool) → Prop)
    (AdmWeak : ((n : ℕ) → S n → OracleComp Unit ((Fin n → Bool) × (Fin 0 → Bool)) Bool) →
      Prop) :
    ¬ ∃ G : (n : ℕ) → K n → (Fin n → Bool) → Fin 0 → Bool,
      WeakPRFSecure G AdmWeak ∧ ¬ ∀ q, PRFSecure G (AdmPRF q) := by
  rintro ⟨G, -, hG⟩
  refine hG fun q D _ => ?_
  simpa only [prfAdvantage_of_outputLength_zero] using negligibleAdv_zero

end Cslib.Crypto.WeakPRFTests
