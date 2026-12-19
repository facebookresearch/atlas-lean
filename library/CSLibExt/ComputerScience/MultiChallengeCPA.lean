/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games

/-!
# Multi-challenge left-or-right CPA security

`Cslib.Crypto.Framework.MultiCPAAdversary` provides adaptive ordinary and left-or-right
queries. `Cslib.Crypto.Framework.IsChallengeBounded` and
`Cslib.Crypto.Framework.MultiCPAAdversary.ChallengeBounded` count left-or-right queries
along every answer path. `Cslib.Crypto.Framework.multiCpaSimulate`,
`Cslib.Crypto.Framework.multiCpaExp` and `Cslib.Crypto.Framework.multiCpaGame` define the
common-bit experiments. `Cslib.Crypto.Framework.multiCpaPlant` plants the single challenge
after a given number of left-or-right queries, and `Cslib.Crypto.Framework.multiCpaReduction`
selects that index uniformly below `Q` (index zero when `Q = 0`).

## Main results

* `Cslib.Crypto.Framework.multiCpaAdvantage_le` bounds the multi-challenge guessing
  advantage by the challenge bound times the single-challenge reduction's advantage.

## References

* M. Bellare, A. Desai, E. Jokipii and P. Rogaway, *A Concrete Security Treatment of
  Symmetric Encryption*, FOCS 1997.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

/-- Adaptive access to ordinary encryption (`inl`) and left-or-right encryption (`inr`).
As in `CPAAdversary`, the message type represents messages of one fixed length. -/
structure MultiCPAAdversary (M C R : Type*) where
  coins : PMF R
  run : R → OracleComp (M ⊕ (M × M)) C Bool

/-- At most `Q` left-or-right queries on every answer path; ordinary queries are uncounted. -/
def IsChallengeBounded {M C α : Type*} :
    ℕ → OracleComp (M ⊕ (M × M)) C α → Prop
  | _, .pure _ => True
  | Q, .liftBind (.inl _) k => ∀ c, IsChallengeBounded Q (k c)
  | 0, .liftBind (.inr _) _ => False
  | Q + 1, .liftBind (.inr _) k => ∀ c, IsChallengeBounded Q (k c)
termination_by structural _ c => c

/-- The challenge bound holds for every choice of adversary coins. -/
def MultiCPAAdversary.ChallengeBounded {M C R : Type*} (Q : ℕ)
    (A : MultiCPAAdversary M C R) : Prop :=
  ∀ r, IsChallengeBounded Q (A.run r)

/-- Replace left-or-right queries by ordinary encryption queries with one common bit. -/
def multiCpaSimulate {M C : Type*} (b : Bool) :
    OracleComp (M ⊕ (M × M)) C Bool → OracleComp M C Bool
  | .pure g => .pure g
  | .liftBind (.inl m) k => .liftBind m fun c => multiCpaSimulate b (k c)
  | .liftBind (.inr ms) k => .liftBind (pick ms b) fun c => multiCpaSimulate b (k c)

/-- The fixed-bit experiment samples one key and fresh randomness for every encryption. -/
noncomputable def multiCpaExp {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : MultiCPAAdversary M C R) (b : Bool) : PMF Bool :=
  S.gen.bind fun k => A.coins.bind fun r =>
    FreeM.evalPMF (S.enc k) (multiCpaSimulate b (A.run r))

/-- The multi-challenge guessing game, with a single fair challenge bit. -/
noncomputable def multiCpaGame {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : MultiCPAAdversary M C R) : PMF Bool :=
  bitGame (multiCpaExp S A)

/-- Plant the single challenge after `j` left-or-right queries. Earlier pairs use the right
message and later pairs use the left. If the index is never reached, submit `(dummy, dummy)`
and preserve the adversary's guess independently of the unused challenge ciphertext. -/
def multiCpaPlant {M C : Type*} (dummy : M) :
    ℕ → OracleComp (M ⊕ (M × M)) C Bool →
      OracleComp M C ((M × M) × (C → OracleComp M C Bool))
  | _, .pure g => .pure ((dummy, dummy), fun _ => .pure g)
  | j, .liftBind (.inl m) k => .liftBind m fun c => multiCpaPlant dummy j (k c)
  | 0, .liftBind (.inr ms) k => .pure (ms, fun c => multiCpaSimulate false (k c))
  | j + 1, .liftBind (.inr ms) k =>
      .liftBind ms.2 fun c => multiCpaPlant dummy j (k c)
termination_by structural _ c => c

/-- A single-challenge CPA adversary selecting its challenge index uniformly and independently
of the original coins. For `Q = 0`, it uses index zero and an unused dummy challenge. -/
noncomputable def multiCpaReduction {M C R : Type*} (A : MultiCPAAdversary M C R)
    (Q : ℕ) (dummy : M) : CPAAdversary M C (R × ℕ) where
  coins := A.coins.bind fun r => match Q with
    | 0 => PMF.pure (r, 0)
    | n + 1 => (Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1))).map
        fun j => (r, j.val)
  run := fun rj => multiCpaPlant dummy rj.2 (A.run rj.1)

private def hybridSimulate {M C : Type*} :
    ℕ → OracleComp (M ⊕ (M × M)) C Bool → OracleComp M C Bool
  | _, .pure g => .pure g
  | j, .liftBind (.inl m) k => .liftBind m fun c => hybridSimulate j (k c)
  | 0, .liftBind (.inr ms) k => .liftBind ms.1 fun c => hybridSimulate 0 (k c)
  | j + 1, .liftBind (.inr ms) k => .liftBind ms.2 fun c => hybridSimulate j (k c)
termination_by structural _ c => c

private theorem hybridSimulate_zero {M C : Type*}
    (c : OracleComp (M ⊕ (M × M)) C Bool) :
    hybridSimulate 0 c = multiCpaSimulate false c := by
  induction c with
  | pure g => rfl
  | liftBind q k ih =>
    cases q <;> simp only [hybridSimulate, multiCpaSimulate, pick_false]
    all_goals congr 1; funext x; exact ih x

private theorem hybridSimulate_bounded {M C : Type*}
    (c : OracleComp (M ⊕ (M × M)) C Bool) (Q : ℕ) (hc : IsChallengeBounded Q c) :
    hybridSimulate Q c = multiCpaSimulate true c := by
  induction c generalizing Q with
  | pure g => rfl
  | liftBind q k ih =>
    cases q with
    | inl m =>
      simp only [hybridSimulate, multiCpaSimulate]
      congr 1
      funext x
      exact ih x Q (hc x)
    | inr ms =>
      cases Q with
      | zero => exact hc.elim
      | succ Q =>
        simp only [hybridSimulate, multiCpaSimulate, pick_true]
        congr 1
        funext x
        exact ih x Q (hc x)

private theorem evalPMF_plant {M C : Type*} (O : M → PMF C) (dummy : M)
    (c : OracleComp (M ⊕ (M × M)) C Bool) (j : ℕ) (b : Bool) :
    (FreeM.evalPMF O (multiCpaPlant dummy j c)).bind (fun out =>
      (O (pick out.1 b)).bind fun x => FreeM.evalPMF O (out.2 x)) =
    FreeM.evalPMF O (hybridSimulate (j + if b then 1 else 0) c) := by
  induction c generalizing j with
  | pure g =>
    simp [multiCpaPlant, hybridSimulate, PMF.bind_const]
  | liftBind q k ih =>
    cases q with
    | inl m =>
      simp only [multiCpaPlant, hybridSimulate, FreeM.evalPMF_liftBind, PMF.bind_bind]
      congr 1
      funext x
      exact ih x j
    | inr ms =>
      cases j with
      | zero =>
        cases b <;>
          simp only [multiCpaPlant, FreeM.evalPMF_pure', PMF.pure_bind, pick_false,
            pick_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hybridSimulate,
            FreeM.evalPMF_liftBind, hybridSimulate_zero, multiCpaSimulate]
      | succ j =>
        have hj : j + 1 + (if b then 1 else 0) = (j + if b then 1 else 0) + 1 := by omega
        simp only [multiCpaPlant, FreeM.evalPMF_liftBind, PMF.bind_bind, hj, hybridSimulate]
        congr 1
        funext x
        exact ih x j

private noncomputable def hybridExp {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : MultiCPAAdversary M C R) (j : ℕ) : PMF Bool :=
  S.gen.bind fun k => A.coins.bind fun r =>
    FreeM.evalPMF (S.enc k) (hybridSimulate j (A.run r))

private theorem cpaExp_reduction {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : MultiCPAAdversary M C R) (n : ℕ) (dummy : M) (b : Bool) :
    cpaExp S (multiCpaReduction A (n + 1) dummy) b =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1))).bind fun j =>
        hybridExp S A (j.val + if b then 1 else 0) := by
  simp only [cpaExp, multiCpaReduction, PMF.bind_bind, PMF.bind_map]
  conv_lhs =>
    arg 2
    ext k
    rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  congr 1
  funext j
  simp only [hybridExp]
  congr 1
  funext k
  congr 1
  funext r
  exact evalPMF_plant (S.enc k) dummy (A.run r) j.val b

private theorem hybridExp_zero {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : MultiCPAAdversary M C R) : hybridExp S A 0 = multiCpaExp S A false := by
  simp only [hybridExp, multiCpaExp, hybridSimulate_zero]

private theorem hybridExp_bounded {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : MultiCPAAdversary M C R) (Q : ℕ) (hQ : A.ChallengeBounded Q) :
    hybridExp S A Q = multiCpaExp S A true := by
  simp only [hybridExp, multiCpaExp, hybridSimulate_bounded _ Q (hQ _)]

/-- **Query-count bound on the multi-challenge left-or-right CPA advantage, as a statement.** For an
adversary making at most `Q` adaptive left-or-right queries, its guessing advantage is at most
`Q` times the CPA guessing advantage of `multiCpaReduction`. Thus any single-challenge security
bound applying to this reduction gives the corresponding multi-challenge bound.

The reduction uses only its encryption oracle and its one challenge, with no access to the key.
Both advantages use `|Pr[correct guess] - 1/2|`. The bound includes `Q = 0`; `dummy` supplies a
message for an unused equal-message challenge when the selected index is not reached.
Only oracle queries are modelled, with no running-time claim.

Bellare et al. (Theorem 4) state this for adversaries whose only oracle is the left-or-right
oracle, with every query counted toward `Q`, and `Q ≥ 1`.

Sources: M. Bellare, A. Desai, E. Jokipii and P. Rogaway, *A Concrete Security Treatment of
Symmetric Encryption*, FOCS 1997; D. Boneh and V. Shoup, *A Graduate Course in Applied
Cryptography*, version 0.6, 2023. -/
theorem multiCpaAdvantage_le {M K C R : Type*} (S : SymmEncScheme M K C)
    (A : MultiCPAAdversary M C R) (Q : ℕ) (dummy : M)
    (hQ : A.ChallengeBounded Q) :
    guessAdvantage (multiCpaGame S A) ≤ (Q : ℝ) * cpaAdvantage S (multiCpaReduction A Q dummy) := by
  cases Q with
  | zero =>
    have h : multiCpaExp S A true = multiCpaExp S A false :=
      (hybridExp_bounded S A 0 hQ).symm.trans (hybridExp_zero S A)
    simp only [multiCpaGame, guessAdvantage_bitGame, h, advantage_self, zero_div,
      Nat.cast_zero, zero_mul, le_refl]
  | succ n =>
    have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    have h := advantage_hybrid_uniform (hybridExp S A) (n := n + 1)
    rw [hybridExp_zero, hybridExp_bounded S A (n + 1) hQ] at h
    have hred : advantage (cpaExp S (multiCpaReduction A (n + 1) dummy) true)
        (cpaExp S (multiCpaReduction A (n + 1) dummy) false) =
        advantage (multiCpaExp S A true) (multiCpaExp S A false) / (n + 1 : ℕ) := by
      rw [cpaExp_reduction S A n dummy true, cpaExp_reduction S A n dummy false]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [advantage_comm, h, advantage_comm (multiCpaExp S A false) (multiCpaExp S A true)]
    rw [multiCpaGame, guessAdvantage_bitGame, cpaAdvantage_eq, hred]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp [hn]

end Cslib.Crypto.Framework
