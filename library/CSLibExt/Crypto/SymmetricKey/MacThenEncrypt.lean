/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Monadic
public import CSLibExt.Crypto.Framework.PlaintextIntegrity

/-!
# Plaintext integrity of MAC-then-encrypt

For a MAC on `n`-bit messages and a correct symmetric cipher on message-tag pairs, existential
unforgeability gives plaintext integrity. As in `Framework.plaintextIntegrity`, efficient families
are parameters. The MAC game admits direct efficient forgers and efficient ciphertext forgers
run with the local cipher operations. The reduction uses the monadic MAC game so it can sample
each encryption after seeing the tag, even for randomized tagging and encryption.

The game identity derived here works for any MAC, cipher and ciphertext forger, with decidable
message equality and a fallback message. A bound of `q` encryption queries gives bounds of
`q + 1` on both tagging queries and private draws.
-/

@[expose] public section

namespace Cslib.Crypto.MacThenEncrypt

open Cslib.Crypto.Framework

section Concrete

variable {X K L T C R : Type}

/-- Combine a MAC `M` and a symmetric cipher `E` on framed message-tag pairs. Draw independent
keys, tag the message and encrypt the pair. Failed parsing is included in `E.dec` returning
`none`; a parsed pair yields its message only if its tag verifies. -/
noncomputable def scheme (M : MACScheme X L T) (E : SymmEncScheme (X × T) K C) :
    SymmEncScheme X (L × K) C where
  gen := M.gen.bind fun l => E.gen.map (l, ·)
  enc key m := (M.tag key.1 m).bind fun t => E.enc key.2 (m, t)
  dec key c := (E.dec key.2 c).bind fun p => if M.verify key.1 p.1 p.2 then some p.1 else none

/-- Private draws for the reduction with cipher `E` and adversary coins of law `coins`: a joint
independent draw of key and coins, or a fresh encryption of a supplied pair under a supplied key. -/
noncomputable abbrev samples (E : SymmEncScheme (X × T) K C) (coins : PMF R) : SampleFam where
  ι := Unit ⊕ (K × X × T)
  B := Sum.rec (motive := fun _ => Type) (fun _ => K × R) (fun _ => C)
  dist
    | .inl _ => E.gen.bind fun k => coins.map (k, ·)
    | .inr p => E.enc p.1 p.2

/-- With cipher `E`, private coins of law `coins`, key `k` and fallback message `d`, answer each
query of `a` by tagging and then encrypting. Return the decrypted pair, or deliberately return a
queried pair on failure so the MAC game rejects it, even if `a` made no queries. -/
noncomputable def run (E : SymmEncScheme (X × T) K C) (coins : PMF R) (k : K) (d : X)
    (a : OracleComp X C C) : (WithSample (samples E coins) (OracleSig X T)).FreeM (X × T) :=
  let answer : X → (WithSample (samples E coins) (OracleSig X T)).FreeM C := fun m =>
    queryThen m fun t => sampleThen (.inr (k, m, t)) fun c => .pure c
  PFunctor.FreeM.bind (simulate (P := OracleSig X C) answer (embed a)) fun c =>
    match E.dec k c with
    | some p => .pure p
    | none => queryThen d fun t => .pure (d, t)

/-- The monadic MAC forger for a cipher `E`, fallback message `d` and ciphertext forger `A`.
It samples its own encryption key and `A`'s coins independently before running `A` once. -/
noncomputable def reduction (E : SymmEncScheme (X × T) K C) (d : X) (A : CtxtForger X C R) :
    MMACForger (samples E A.coins) X T where
  forge := sampleThen (.inl ()) fun kr => run E A.coins kr.1 d (A.forge kr.2)

/-- If the ciphertext forger `A` has query bound `q`, its reduction for any cipher `E` and
fallback message `d` makes at most `q + 1` tagging queries and `q + 1` private draws, counting
the joint initial draw once. -/
theorem reduction_bounded (E : SymmEncScheme (X × T) K C) (d : X) {A : CtxtForger X C R}
    {q : ℕ} (hA : A.QueryBounded q) :
    (reduction E d A).OracleBounded (q + 1) ∧ (reduction E d A).SampleBounded (q + 1) := by
  have aux (k : K) (a : OracleComp X C C) (ha : FreeM.IsQueryBounded q a) :
      OracleBounded (q + 1) (run E A.coins k d a) ∧ SampleBounded q (run E A.coins k d a) := by
    clear hA
    induction a generalizing q with
    | pure c =>
      simp only [run, embed, simulate, PFunctor.FreeM.bind]
      cases E.dec k c with
      | some p => exact ⟨trivial, (FreeM.costBoundedWith_pure' _ _).mpr trivial⟩
      | none =>
        exact ⟨fun _ => (FreeM.costBoundedWith_pure' _ _).mpr trivial,
          (FreeM.costBoundedWith_liftBind_of_free rfl q).mpr fun _ =>
            (FreeM.costBoundedWith_pure' _ _).mpr trivial⟩
    | liftBind m next ih =>
      cases q with
      | zero => exact ha.elim
      | succ q =>
        constructor
        · exact fun _ => oracleBoundedWith_sampleThen fun c => (ih c (ha c)).1
        · exact (FreeM.costBoundedWith_liftBind_of_free rfl (q + 1)).mpr fun _ =>
            sampleBoundedWith_sampleThen fun c => (ih c (ha c)).2
  exact ⟨oracleBoundedWith_sampleThen fun kr => (aux kr.1 _ (hA kr.2)).1,
    sampleBoundedWith_sampleThen fun kr => (aux kr.1 _ (hA kr.2)).2⟩

/-- For decidable message equality, MAC `M`, cipher `E`, coins of law `coins`, keys `l` and `k`,
fallback `d`, computation `a` and any prior list `seen` of queries, the two acceptance tests
have the same distribution when both count `seen` against freshness. -/
private theorem run_game [inst : DecidableEq X] (M : MACScheme X L T)
    (E : SymmEncScheme (X × T) K C) (coins : PMF R) (l : L) (k : K) (d : X)
    (a : OracleComp X C C) (seen : List X) :
    (mEvalLog (samples E coins) (M.tag l) (run E coins k d a)).map (fun p =>
      M.verify l p.1.1 p.1.2 && decide (p.1.1 ∉ seen ++ p.2.map Prod.fst)) =
    (OracleComp.evalLog ((scheme M E).enc (l, k)) a).map (fun p =>
      match (scheme M E).dec (l, k) p.1 with
      | none => false
      | some m => decide (m ∉ seen ++ p.2.map Prod.fst)) := by
  induction a generalizing seen with
  | pure c =>
    simp only [run, embed, simulate, PFunctor.FreeM.bind, OracleComp.evalLog_pure, PMF.pure_map,
      scheme]
    cases h : E.dec k c with
    | none =>
      simp only [mEvalLog_queryThen, mEvalLog, PMF.map_bind, PMF.pure_map]
      simp [PMF.bind_const]
    | some p => cases hv : M.verify l p.1 p.2 <;> simp [mEvalLog, PMF.pure_map, hv]
  | liftBind m next ih =>
    change (mEvalLog (samples E coins) (M.tag l) (queryThen m fun t =>
      sampleThen (.inr (k, m, t)) fun c => run E coins k d (next c))).map _ = _
    simp only [mEvalLog_queryThen, mEvalLog_sampleThen, OracleComp.evalLog_liftBind,
      scheme, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_bind, List.map_cons]
    congr 1
    funext t
    congr 1
    funext c
    simpa only [scheme, List.append_assoc, List.cons_append, List.nil_append] using
      ih c (seen ++ [m])

/-- For any MAC `M` on messages with decidable equality, cipher `E` on framed pairs, fallback
message `d` and ciphertext forger `A`, the plaintext-integrity game equals the ordinary
fresh-message MAC game of the reduction, as distributions on Booleans. -/
theorem ptxtGame_eq_mMacGame [inst : DecidableEq X] (M : MACScheme X L T)
    (E : SymmEncScheme (X × T) K C) (d : X) (A : CtxtForger X C R) :
    ptxtGame (scheme M E) A = mMacGame M (reduction E d A) := by
  simp only [ptxtGame, scheme, mMacGame, reduction, mEvalLog_sampleThen, samples,
    PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
  congr 1
  funext l
  congr 1
  funext k
  congr 1
  funext r
  exact (run_game M E A.coins l k d (A.forge r) []).symm

end Concrete

section Families

variable {K L T C : ℕ → Type}

/-- The MAC forger families admitted for `n`-bit messages and tags in `T n` when the local
cipher is `E`. The class contains the direct implementations specified by `Native` and the
implementations obtained by running any ciphertext forger admitted by `Efficient` with `E` and
the tagging oracle. This is the least class containing both, defined without reference to a
MAC key, verification algorithm or success probability. -/
inductive AdmissibleForger (E : (n : ℕ) → SymmEncScheme ((Fin n → Bool) × T n) (K n) (C n))
    (Efficient : (R : ℕ → Type) → ((n : ℕ) → CtxtForger (Fin n → Bool) (C n) (R n)) → Prop)
    (Native : (S : ℕ → SampleFam.{0}) → ((n : ℕ) → MMACForger (S n) (Fin n → Bool) (T n)) → Prop) :
    (S : ℕ → SampleFam.{0}) → ((n : ℕ) → MMACForger (S n) (Fin n → Bool) (T n)) → Prop where
  | direct {S B} (hB : Native S B) : AdmissibleForger E Efficient Native S B
  | withCipher {R A} (hA : Efficient R A) :
      AdmissibleForger E Efficient Native (fun n => samples (E n) (A n).coins)
        (fun n => reduction (E n) (fun _ => false) (A n))

/-- **MAC-then-encrypt has plaintext integrity.** Let `E` be a correct symmetric cipher family
on message-tag pairs. If the MAC family `M` on `n`-bit messages is existentially unforgeable
against every `AdmissibleForger E Efficient Native` family, every family admitted by `Efficient`,
over any family of coin types, has negligible probability of returning a ciphertext that
decrypts to a message it never asked to encrypt.

As in `plaintextIntegrity`, efficiency is a parameter. For the computational interpretation,
`Efficient` and `Native` specify uniform probabilistic polynomial-time families. The MAC forger
can use the cipher algorithms locally: it generates its own key, encrypts once per query and
decrypts once at the end. This is an explicit computation model, not a deduction of polynomial
running time from correctness or a query bound. The all-zero message is the fallback even for
`n = 0`. `_hE` records correctness as in the statement; the game identity does not need it,
since a failed decryption cannot win.

Source: ATLAS, *MAC-then-encrypt has plaintext integrity* (statement and proof sketch). The page
credits [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (version 0.6,
2023)][boneh2023graduate] (not read; unverified) and M. Bellare and C. Namprempre,
*Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition
Paradigm*, Advances in Cryptology (ASIACRYPT 2000), LNCS 1976, 2000 (not read; unverified). -/
theorem plaintextIntegrity_of_unforgeable
    (M : (n : ℕ) → MACScheme (Fin n → Bool) (L n) (T n))
    (E : (n : ℕ) → SymmEncScheme ((Fin n → Bool) × T n) (K n) (C n))
    (_hE : ∀ n, (E n).Correct)
    (Efficient : (R : ℕ → Type) → ((n : ℕ) → CtxtForger (Fin n → Bool) (C n) (R n)) → Prop)
    (Native : (S : ℕ → SampleFam.{0}) → ((n : ℕ) → MMACForger (S n) (Fin n → Bool) (T n)) → Prop)
    (hM : ∀ S : ℕ → SampleFam.{0}, AsymptoticallySecure
      (fun n (B : MMACForger (S n) (Fin n → Bool) (T n)) => mMacAdvantage (M n) B)
      (AdmissibleForger E Efficient Native S)) :
    (plaintextIntegrity Efficient).1 (fun n => scheme (M n) (E n)) := by
  apply ((plaintextIntegrity Efficient).2 _).mpr
  intro R A hA
  simpa only [mMacAdvantage, ← ptxtGame_eq_mMacGame] using hM _ _ (.withCipher hA)

end Families

end Cslib.Crypto.MacThenEncrypt
