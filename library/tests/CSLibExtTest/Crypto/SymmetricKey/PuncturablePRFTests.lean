/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.PuncturablePRF

namespace Cslib.Crypto.PRF

open Cslib.Crypto.Framework (advantage winProb winProb_map_uniform not_negligibleAdv_const)

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

private def table (k : Bool × Bool) (x : Bool) : Bool := if x then k.2 else k.1

private def puncture (k : Bool × Bool) (x : Bool) : Bool := table k (!x)

private def evaluate (kept : Bool) (_ : Bool) : Option Bool := some kept

-- The table with values (false, true) keeps true when punctured at false and
-- false when punctured at true. Evaluation at the puncture need not return none.
example : evaluate (puncture (false, true) false) true = some true ∧
    evaluate (puncture (false, true) true) false = some false ∧
    evaluate (puncture (false, true) false) false = some true := by decide

-- A client can instantiate correctness at either singleton, without a target-selection map.
example {AdmPRF : ((n : ℕ) → Unit → OracleComp Bool Bool Bool) → Prop}
    {Adm : (ℕ → Bool → (Σ _ : Bool, Bool → Bool → Bool)) → Prop}
    (h : IsPuncturablePRF (fun _ => table) (fun _ => puncture) (fun _ => evaluate) AdmPRF Adm) :
    PRFSecure (fun _ => table) AdmPRF ∧
      (∀ xStar x, x ≠ xStar →
        evaluate (puncture (false, true) xStar) x = some (table (false, true) x)) :=
  ⟨h.prfSecure, fun _ _ hx => h.eval_puncture (n := 0) (false, true) hx⟩

private def punctureOnlyFalse (k : Bool × Bool) (_ : Bool) : Bool := k.2

-- Always retaining the value at true is correct for puncturing false, but not true.
example (k : Bool × Bool) : evaluate (punctureOnlyFalse k false) true = some (table k true) := rfl

example : evaluate (punctureOnlyFalse (false, true) true) false ≠ some false := by decide

-- The bad true-puncture cannot be omitted, regardless of the two admissible classes.
example {AdmPRF : ((n : ℕ) → Unit → OracleComp Bool Bool Bool) → Prop}
    {Adm : (ℕ → Bool → (Σ _ : Bool, Bool → Bool → Bool)) → Prop} :
    ¬ IsPuncturablePRF (fun _ => table) (fun _ => punctureOnlyFalse) (fun _ => evaluate)
      AdmPRF Adm := by
  intro h
  have bad := h.eval_puncture (n := 0) (xStar := true) (x := false) (false, true) (by decide)
  cases bad

-- This family admits Boolean targets after parameter zero, but has no input at zero.
private def emptyAtZero : ℕ → Type
  | 0 => Empty
  | _ + 1 => Bool

private instance (n : ℕ) : Fintype (emptyAtZero n) := by
  cases n <;> dsimp [emptyAtZero] <;> infer_instance

private instance (n : ℕ) : DecidableEq (emptyAtZero n) := by
  cases n <;> dsimp [emptyAtZero] <;> infer_instance

example : Nonempty (emptyAtZero 1) := ⟨false⟩

-- Returning the entire truth table meets off-point correctness, but an empty domain at
-- even one parameter violates the point predicate, including with unrestricted adversaries.
example : ¬ IsPuncturablePRF (X := emptyAtZero) (K := fun n => emptyAtZero n → Bool)
    (fun _ k x => k x) (fun _ k _ => k) (fun _ k x => some (k x))
    (fun _ : ((n : ℕ) → Unit → OracleComp (emptyAtZero n) Bool Bool) => True)
    (fun _ : ((n : ℕ) → Unit → Σ _ : emptyAtZero n, (emptyAtZero n → Bool) → Bool → Bool) =>
      True) := by
  intro h
  obtain ⟨x⟩ := h.nonempty_input 0
  exact Empty.elim x

-- The coin picks the puncture and the pair the continuation accepts. For each coin, one
-- of four keys gives the desired real pair, and two of eight (key, random bit) pairs give
-- the desired ideal pair. The continuation deliberately uses the same coin as phase one.
private def pointTest (r : Bool) : Σ _ : Bool, Bool → Bool → Bool :=
  ⟨r, fun kept challenge => (kept == r) && (challenge == !r)⟩

example : winProb (punctureGame puncture (fun k x => PMF.pure (table k x)) pointTest) = 1 / 4 := by
  rw [punctureGame_pure, winProb_map_uniform]
  have h : (Finset.univ.filter fun p : Bool × (Bool × Bool) =>
    (pointTest p.1).2 (puncture p.2 (pointTest p.1).1) (table p.2 (pointTest p.1).1) = true).card =
      2 := by decide
  norm_num [h, Fintype.card_prod, Fintype.card_bool]

example : winProb (punctureGame puncture (fun _ _ => U Bool) pointTest) = 1 / 4 := by
  rw [← PMF.map_id (U Bool), punctureGame_map_uniform, winProb_map_uniform]
  have h : (Finset.univ.filter fun p : Bool × ((Bool × Bool) × Bool) =>
    (pointTest p.1).2 (puncture p.2.1 (pointTest p.1).1) p.2.2 = true).card = 4 := by decide
  norm_num [h, Fintype.card_prod, Fintype.card_bool]

-- The punctured key keeps precisely the entries off the set, but also leaks parity.
private def setPuncture (k : Bool × Bool) (s : Finset Bool) : Bool × (Bool → Option Bool) :=
  (Bool.xor k.1 k.2, fun x => if x ∈ s then none else some (table k x))

-- An empty puncture retains both values; a full puncture retains neither entry.
example (x : Bool) : (setPuncture (false, true) ∅).2 x = some x ∧
    (setPuncture (false, true) Finset.univ).2 x = none := by
  cases x <;> decide

-- The set-puncturability API requires evaluation at every input for an empty puncture.
example {AdmPRF : ((n : ℕ) → Unit → OracleComp Bool Bool Bool) → Prop}
    {Adm : (ℕ → Unit → Σ s : Finset Bool, (Bool × (Bool → Option Bool)) →
      (s → Bool) → Bool) → Prop}
    (h : IsSetPuncturablePRF (fun _ => table) (fun _ => setPuncture) (fun _ pk => pk.2)
      AdmPRF Adm) (k : Bool × Bool) (x : Bool) :
    (setPuncture k ∅).2 x = some (table k x) :=
  h.eval_puncture (n := 0) (t := ∅) k (Finset.notMem_empty x)

-- An empty set has just one possible challenge vector, for any key or random tape.
example (test : (Bool × (Bool → Option Bool)) → ((∅ : Finset Bool) → Bool) → Bool) :
    punctureGame (fun k (_ : Unit) => setPuncture k ∅)
      (fun k _ => PMF.pure (fun x : (∅ : Finset Bool) => table k x))
      (fun (_ : Unit) => ⟨(), test⟩) =
    punctureGame (fun k (_ : Unit) => setPuncture k ∅)
      (fun _ _ => (U (Bool → Bool)).map fun f (x : (∅ : Finset Bool)) => f x)
      (fun (_ : Unit) => ⟨(), test⟩) := by
  congr 1
  funext k t
  rw [← PMF.map_const (U (Bool → Bool)) (fun x : (∅ : Finset Bool) => table k x)]
  congr 1
  funext f x
  exact (Finset.notMem_empty x.val x.property).elim

private def setTest (_ : Unit) : Σ s : Finset Bool, (Bool × (Bool → Option Bool)) →
    (s → Bool) → Bool :=
  ⟨Finset.univ, fun pk v => pk.1 ==
    Bool.xor (v ⟨false, Finset.mem_univ _⟩) (v ⟨true, Finset.mem_univ _⟩)⟩

private noncomputable def setReal : PMF Bool :=
  punctureGame setPuncture (fun k s => PMF.pure (fun x : s => table k x)) setTest

private noncomputable def setIdeal : PMF Bool :=
  punctureGame setPuncture (fun _ s => (U (Bool → Bool)).map fun f (x : s) => f x) setTest

-- Each of the four keys agrees with the real parity. In the ideal world, for each
-- key, exactly two of the four possible challenge vectors have the given parity.
private theorem winProb_setReal : winProb setReal = 1 := by
  rw [setReal, punctureGame_pure, winProb_map_uniform]
  have h : (Finset.univ.filter fun p : Unit × (Bool × Bool) => (setTest p.1).2
    (setPuncture p.2 (setTest p.1).1) (fun x => table p.2 x) = true).card = 4 := by decide
  norm_num [h, Fintype.card_prod, Fintype.card_bool]

private theorem winProb_setIdeal : winProb setIdeal = 1 / 2 := by
  have hTable (s : Finset Bool) : (U (Bool → Bool)).map (fun f (x : s) => f x) =
      (U (Bool × Bool)).map (fun k (x : s) => table k x) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.boolArrowEquivProd Bool).symm,
      PMF.map_comp]
    rfl
  simp only [setIdeal, hTable, punctureGame_map_uniform, winProb_map_uniform]
  have h : (Finset.univ.filter fun p : Unit × ((Bool × Bool) × (Bool × Bool)) =>
    (setTest p.1).2 (setPuncture p.2.1 (setTest p.1).1) (fun x => table p.2.2 x) = true).card =
      8 := by decide
  norm_num [h, Fintype.card_prod, Fintype.card_bool]

private theorem toReal_true (g : PMF Bool) : (g true).toReal = winProb g := by
  have h := congrArg ENNReal.toReal (Framework.apply_true_add_apply_false g)
  rw [ENNReal.toReal_add (g.apply_ne_top _) (g.apply_ne_top _), ENNReal.toReal_one,
    Framework.toReal_apply_false] at h
  linarith

-- The parity test uses both values together. Its advantage stays positive at every parameter,
-- whereas the evaluator still returns the right value off the puncture set.
example : ¬ Framework.NegligibleAdv (fun _ => advantage setReal setIdeal) := by
  have hgap : advantage setReal setIdeal = 1 / 2 := by
    rw [Framework.advantage_eq_dist, Cslib.Probability.PMF.dist_eq, Fintype.sum_bool]
    norm_num [toReal_true, Framework.toReal_apply_false, winProb_setReal, winProb_setIdeal]
  rw [hgap]
  exact not_negligibleAdv_const (by norm_num)

end Cslib.Crypto.PRF
