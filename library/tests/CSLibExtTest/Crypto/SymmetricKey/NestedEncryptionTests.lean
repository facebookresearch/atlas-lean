/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.NestedEncryption

/-!
# Tests for nested encryption

* Nesting the one-bit one-time pad: three layers encrypt `m` to `m ⊕ k₁ ⊕ k₂ ⊕ k₃`, and the
  nested pad decrypts correctly; one layer of any cipher is the cipher itself.
* `reveal ks d` hides exactly the `d`-th key.
* The pad gives advantage `0` to every zero-query adversary and preserves every predicate on
  challenge pairs that holds of all pairs, so the theorem gives advantage `0` to every nested
  adversary against every nesting of the pad, and semantic security with error `0` with all keys
  but one revealed: the hypotheses of the theorem can hold.
* The counterexample `swapPad`: the reduction built from `swapAttacker`, which hides the outer key,
  has advantage `1`, so it submits a pair of unequal lengths; an adversary that hides the inner key
  instead has advantage `0`, because the reduction then submits the adversary's own pair.
-/

namespace Cslib.Crypto.SymmetricKeyTests.NestedEncryption

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.SemanticSecurity
open Cslib.Crypto.SymmetricKey.NestedEncryption
open CSLibExt.Privacy.Fingerprinting (pmfIID)

/-! ## Draws from a point mass -/

private theorem pmfIID_pure {α : Type*} (a : α) :
    ∀ t : ℕ, pmfIID (PMF.pure a) t = PMF.pure fun _ => a
  | 0 => congrArg PMF.pure (funext fun j => j.elim0)
  | t + 1 => by
    rw [pmfIID, PMF.pure_bind, pmfIID_pure a t, PMF.pure_map]
    congr 1
    funext j
    induction j using Fin.cases <;> rfl

/-! ## Nesting the one-time pad -/

-- The one-bit one-time pad.
private noncomputable def pad : SymmEncScheme Bool Bool Bool where
  gen := fairCoin
  enc k m := PMF.pure (xor m k)
  dec k c := some (xor c k)

private theorem pad_enc (k m : Bool) :
    pad.enc k m = (PMF.pure ()).map fun _ : Unit => xor m k := by
  rw [PMF.pure_map]
  rfl

private theorem pad_correct : pad.Correct := by
  intro k _ m c hc
  simp only [pad, PMF.mem_support_pure_iff] at hc
  subst hc
  simp [pad]

-- Three layers of the pad encrypt `m` to `m ⊕ k₁ ⊕ k₂ ⊕ k₃`.
example (ks : Fin 3 → Bool) (m : Bool) :
    (nested pad 3).enc ks m = PMF.pure (xor (xor (xor m (ks 0)) (ks 1)) (ks 2)) := by
  rw [nested_enc_eq_map pad (PMF.pure ()) (fun k m _ => xor m k) pad_enc, pmfIID_pure,
    PMF.pure_map]
  simp [layers, List.finRange_succ]

-- The nested pad decrypts its ciphertexts.
example : (nested pad 3).Correct := correct_nested pad_correct 3

-- One layer of any cipher is the cipher itself.
example {M K : Type*} (S : SymmEncScheme M K M) (ks : Fin 1 → K) (m : M) :
    (nested S 1).enc ks m = S.enc (ks 0) m := by
  change (S.enc (ks 0) m).bind PMF.pure = _
  exact PMF.bind_pure _

-- `reveal ks 1` hides the key of index `1` and only it.
example (ks : Fin 3 → Bool) : reveal ks 1 = ![some (ks 0), none, some (ks 2)] := by
  funext j
  fin_cases j <;> rfl

-- The pad gives advantage `0` to every zero-query adversary.
private theorem advantage_pad {R : Type} (B : CPAAdversary Bool Bool R) (hB : B.QueryBounded 0) :
    advantage (cpaExp pad B false) (cpaExp pad B true) = 0 := by
  have h := cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero
    pad B (fun _ _ => True) hB (fun _ _ _ _ => trivial) fun m₀ m₁ _ => by
      change (fairCoin.map fun k => xor m₀ k) = fairCoin.map fun k => xor m₁ k
      rw [fairCoin_map_xor, fairCoin_map_xor]
  rw [cpaAdvantage_eq] at h
  rw [advantage_comm]
  linarith [advantage_nonneg (cpaExp pad B true) (cpaExp pad B false)]

private theorem pad_preserves (Adm : Bool → Bool → Prop) (hAdm : ∀ m₀ m₁, Adm m₀ m₁) :
    PreservesAdmissible pad Adm := fun _ _ _ _ _ c₀ _ c₁ _ => hAdm c₀ c₁

-- Every nested adversary against every nesting of the pad, whichever key it leaves hidden, has
-- advantage `0`.
example {t : ℕ} {R : Type} (A : NestedAdversary Bool Bool R t) :
    advantage (nestedExp pad A false) (nestedExp pad A true) = 0 := by
  have h := nestedEncryption_secure.{0, 0, 0, 0}.2.1 pad (PMF.pure ()) (fun k m _ => xor m k)
    pad_enc (fun _ _ => True) (pad_preserves _ fun _ _ => trivial) 0
    (fun B hB _ => (advantage_pad B hB).le) A fun _ _ => trivial
  exact le_antisymm h (advantage_nonneg _ _)

-- With all keys but one revealed, every nesting of the pad is semantically secure with error `0`.
example (t : ℕ) (d : Fin t) {R : Type} (coins : PMF R) :
    SemanticallySecure (revealedPKE pad t d) (fun _ => 0) coins Unit Bool 0 :=
  nestedEncryption_secure.{0, 0, 0, 0}.2.2.1 pad (PMF.pure ()) (fun k m _ => xor m k) pad_enc
    (fun _ => 0) (pad_preserves _ fun _ _ => rfl) 0 (fun B hB _ => (advantage_pad B hB).le) t d
    coins Unit Bool

/-! ## The counterexample -/

private theorem swapPad_enc (k : Bool) (m : Bool × Bool) :
    swapPad.enc k m = (PMF.pure ()).map fun _ : Unit => (xor m.2 k, m.1) := by
  rw [PMF.pure_map]
  rfl

-- The reduction built from `swapAttacker` has advantage `1` against `swapPad` ...
private theorem advantage_swapReduction :
    advantage (cpaExp swapPad
        (swapAttacker.toSSAdversary swapPad.gen (PMF.pure ()) fun k m _ => (xor m.2 k, m.1)) false)
      (cpaExp swapPad
        (swapAttacker.toSSAdversary swapPad.gen (PMF.pure ()) fun k m _ => (xor m.2 k, m.1)) true) =
      1 := by
  rw [← advantage_nestedExp_eq swapPad (PMF.pure ()) _ swapPad_enc]
  exact advantage_nestedExp_swapAttacker

-- ... so it submits a pair of unequal lengths, which the one-time game does not admit.
example : ¬ SubmitsAdmissible (fun m₀ m₁ => swapLen m₀ = swapLen m₁)
    (swapAttacker.toSSAdversary swapPad.gen (PMF.pure ()) fun k m _ => (xor m.2 k, m.1)) := by
  intro h
  have := advantage_swapPad_eq_zero _ (toSSAdversary_queryBounded _ _ _ _) h
  rw [advantage_swapReduction] at this
  norm_num at this

-- An adversary against the two-layer nesting of `swapPad` that always hides the inner key and
-- submits pairs of equal length has advantage `0`: its reduction submits its own pair.
example {R : Type} (A : NestedAdversary (Bool × Bool) Bool R 2) (hd : ∀ r, (A.choose r).2 = 0)
    (hA : A.Admissible fun m₀ m₁ => swapLen m₀ = swapLen m₁) :
    advantage (nestedExp swapPad A false) (nestedExp swapPad A true) = 0 := by
  rw [advantage_nestedExp_eq swapPad (PMF.pure ()) _ swapPad_enc]
  refine advantage_swapPad_eq_zero _ (toSSAdversary_queryBounded _ _ _ _) ?_
  intro σ hσ out hout
  rw [toSSAdversary_run] at hout
  cases hout
  simp only [hd]
  simp only [NestedAdversary.toSSAdversary, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hσ
  obtain ⟨r, hr, -, -, -, -, rfl⟩ := hσ
  exact hA r hr

end Cslib.Crypto.SymmetricKeyTests.NestedEncryption
