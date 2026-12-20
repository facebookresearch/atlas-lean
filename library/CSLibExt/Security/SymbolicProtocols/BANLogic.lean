/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.SymbolicProtocols.BAN
public import Mathlib.Order.SetNotation

/-!
# The BAN logic of authentication, with freshness through secret combinations

`Postulates privateKeyOf d` says that a set `d` of BAN formulas
(`Cslib.Security.SymbolicProtocols.BAN.Formula`) is closed under replacement by an equivalent
formula (`Formula.SynEquiv`) and under the BAN postulates listed in its docstring. Besides the
rules of `Cslib.Security.SymbolicProtocols.BAN.Derives`, they include the right projections of
the conjunction rules for beliefs, which `Derives` obtains by replacement with the commuted
conjunction, and they pass freshness of a formula to every secret combination that has it as
payload or as secret.

A `Logic privateKeyOf` bundles a derivability operator, which sends each set of hypotheses to the
least postulate-closed set containing it, with protocol analysis: analysis succeeds when every
requested final belief is derivable from the initial beliefs and the observations of idealized
messages received so far (`AnalysisContext`, `IdealizedMessages`).

`banLogic` constructs it. The formulas derivable from `Γ` form the intersection of all
postulate-closed sets containing `Γ`; this intersection contains `Γ`, is postulate-closed by
`Postulates.sInter`, and lies inside every postulate-closed set containing `Γ`.

## Main definitions and results

* `Postulates`, `AnalysisContext`, `IdealizedMessages`, `Logic`: the specification.
* `Postulates.sInter`: an intersection of postulate-closed sets is postulate-closed.
* `banLogic`: the least postulate-closed derivability, with its protocol analysis.
-/

@[expose] public section

namespace Cslib.Security.SymbolicProtocols.BANWanted

universe u v w t

open Cslib.Security.SymbolicProtocols.BAN (Formula)

/-- A set `d` of BAN formulas is closed under the BAN postulates when it is closed under
`Formula.SynEquiv` and under the following rules, where `privateKeyOf k` is the private key
matching the public key `k` and an originator is the principal recorded in a ciphertext.

* Message meaning: if `p` believes that `k` is a good key shared with `q` and sees `x` encrypted
  under `k`, or believes that `k` is `q`'s public key and sees `x` encrypted under
  `privateKeyOf k`, in both cases by an originator other than `p`, or believes that `y` is a
  secret shared with `q` and sees `x` combined with `y`, then `p` believes that `q` once said
  `x`.
* Nonce verification: if `p` believes that `x` is fresh and that `q` once said `x`, and `x` is
  cleartext, then `p` believes that `q` believes `x`.
* Jurisdiction: if `p` believes that `q` controls `x` and that `q` believes `x`, then `p`
  believes `x`.
* Observation: `p` sees both conjuncts of a conjunction it sees and the payload `x` of a secret
  combination of `x` with `y` it sees. It sees `x` when it sees `x` encrypted, by an originator
  other than `p`, under a key it believes is a good key shared between it and some principal,
  under `k` when it believes `k` is its own public key, or under `privateKeyOf k` when it
  believes `k` is someone's public key.
* Freshness: if `p` believes that `x` is fresh, it believes that both conjunctions of `x` with
  any `y` are fresh, that `x` encrypted under any key by any originator is fresh, and that both
  secret combinations of `x` with any `y`, with `x` as the payload and as the secret, are fresh.
* Belief conjunction: if `p` believes `x` and believes `y`, it believes their conjunction; if
  `p` believes a conjunction, or believes that `q` believes or once said a conjunction, then the
  same holds for each conjunct. -/
structure Postulates {Principal : Type u} {Key : Type v} {Atom : Type w}
    (privateKeyOf : Key → Key) (d : Set (Formula Principal Key Atom)) : Prop where
  congr : ∀ (x y : Formula Principal Key Atom), x.SynEquiv y → x ∈ d → y ∈ d
  messageMeaningSharedKey : ∀ (p q r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.goodSharedKey q p k)) ∈ d → (.sees p (.encryptFrom x k r)) ∈ d → r ≠ p →
    (.believes p (.onceSaid q x)) ∈ d
  messageMeaningPublicKey : ∀ (p q r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.publicKey q k)) ∈ d →
    (.sees p (.encryptFrom x (privateKeyOf k) r)) ∈ d → r ≠ p →
    (.believes p (.onceSaid q x)) ∈ d
  messageMeaningSharedSecret : ∀ (p q : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.sharedSecret q p y)) ∈ d → (.sees p (.combineWithSecret x y)) ∈ d →
    (.believes p (.onceSaid q x)) ∈ d
  nonceVerification : ∀ (p q : Principal) (x : Formula Principal Key Atom),
    (.believes p (.fresh x)) ∈ d → (.believes p (.onceSaid q x)) ∈ d → x.IsCleartext →
    (.believes p (.believes q x)) ∈ d
  jurisdiction : ∀ (p q : Principal) (x : Formula Principal Key Atom),
    (.believes p (.controls q x)) ∈ d → (.believes p (.believes q x)) ∈ d → (.believes p x) ∈ d
  seesConj : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.sees p (.conj x y)) ∈ d → (.sees p x) ∈ d ∧ (.sees p y) ∈ d
  seesCombined : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.sees p (.combineWithSecret x y)) ∈ d → (.sees p x) ∈ d
  seesSharedKey : ∀ (p q r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.goodSharedKey q p k)) ∈ d → (.sees p (.encryptFrom x k r)) ∈ d → r ≠ p →
    (.sees p x) ∈ d
  seesOwnPublicKey : ∀ (p r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.publicKey p k)) ∈ d → (.sees p (.encryptFrom x k r)) ∈ d → r ≠ p →
    (.sees p x) ∈ d
  seesInverseKey : ∀ (p q r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.publicKey q k)) ∈ d →
    (.sees p (.encryptFrom x (privateKeyOf k) r)) ∈ d → r ≠ p → (.sees p x) ∈ d
  freshConj : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.fresh x)) ∈ d →
    (.believes p (.fresh (.conj x y))) ∈ d ∧ (.believes p (.fresh (.conj y x))) ∈ d
  freshEncryptFrom : ∀ (p r : Principal) (x : Formula Principal Key Atom) (k : Key),
    (.believes p (.fresh x)) ∈ d → (.believes p (.fresh (.encryptFrom x k r))) ∈ d
  freshCombined : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.fresh x)) ∈ d →
    (.believes p (.fresh (.combineWithSecret x y))) ∈ d ∧
      (.believes p (.fresh (.combineWithSecret y x))) ∈ d
  believesConj : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.believes p x) ∈ d → (.believes p y) ∈ d → (.believes p (.conj x y)) ∈ d
  believesConjParts : ∀ (p : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.conj x y)) ∈ d → (.believes p x) ∈ d ∧ (.believes p y) ∈ d
  believesBelievesConjParts : ∀ (p q : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.believes q (.conj x y))) ∈ d →
    (.believes p (.believes q x)) ∈ d ∧ (.believes p (.believes q y)) ∈ d
  believesOnceSaidConjParts : ∀ (p q : Principal) (x y : Formula Principal Key Atom),
    (.believes p (.onceSaid q (.conj x y))) ∈ d →
    (.believes p (.onceSaid q x)) ∈ d ∧ (.believes p (.onceSaid q y)) ∈ d

/-- Initial beliefs and observations of idealized messages received so far. -/
def AnalysisContext {Principal : Type u} {Key : Type v} {Atom : Type w}
    (initial : Set (Principal × Formula Principal Key Atom))
    (received : List (Principal × Formula Principal Key Atom)) : Set (Formula Principal Key Atom) :=
  {f | (∃ p x, (p, x) ∈ initial ∧ f = .believes p x) ∨
    ∃ p x, (p, x) ∈ received ∧ f = .sees p x}

/-- Idealization is an input to analysis, assigning a formula to each received message. -/
def IdealizedMessages {Principal : Type u} {Key : Type v} {Atom : Type w} {Message : Type t}
    (idealize : Message → Formula Principal Key Atom) (received : List (Principal × Message)) :
    List (Principal × Formula Principal Key Atom) :=
  received.map fun m => (m.1, idealize m.2)

/-- BAN derivability is the least postulate-closed extension of its hypotheses. Analysis succeeds
exactly when every requested final belief follows from the initial beliefs and observations. -/
structure Logic {Principal : Type u} {Key : Type v} {Atom : Type w} (privateKeyOf : Key → Key) where
  /-- `derives Γ` is the set of formulas derivable from the hypotheses `Γ`. -/
  derives : Set (Formula Principal Key Atom) → Set (Formula Principal Key Atom)
  hypotheses : ∀ Γ, Γ ⊆ derives Γ
  postulates : ∀ Γ, Postulates privateKeyOf (derives Γ)
  least : ∀ Γ Δ, Γ ⊆ Δ → Postulates privateKeyOf Δ → derives Γ ⊆ Δ
  /-- `analyses initial received goals` says that analysis from the initial beliefs `initial` and
  the observations `received` of idealized messages reaches the final beliefs `goals`. -/
  analyses : Set (Principal × Formula Principal Key Atom) →
    List (Principal × Formula Principal Key Atom) →
    Set (Principal × Formula Principal Key Atom) → Prop
  analyses_iff : ∀ initial received goals,
    analyses initial received goals ↔
      ∀ (p : Principal) (x : Formula Principal Key Atom), (p, x) ∈ goals →
        (.believes p x) ∈ derives (AnalysisContext initial received)

variable {Principal : Type u} {Key : Type v} {Atom : Type w}

/-- **Intersections of sets closed under the BAN postulates.** Let principals, keys and atomic
statements range over arbitrary types, fix a map sending each public key to its matching private
key, and let $S$ be a family of sets of BAN formulas, each closed under the BAN postulates for that
map, replacement by an equivalent formula included. Then their intersection $\bigcap S$ is closed
under these postulates too; when $S$ is empty, $\bigcap S$ is the set of all formulas.

Source: derived here. -/
theorem Postulates.sInter {privateKeyOf : Key → Key} {S : Set (Set (Formula Principal Key Atom))}
    (hS : ∀ d ∈ S, Postulates privateKeyOf d) : Postulates privateKeyOf (⋂₀ S) where
  congr x y hxy hx := Set.mem_sInter.2 fun d hd =>
    (hS d hd).congr x y hxy (Set.mem_sInter.1 hx d hd)
  messageMeaningSharedKey p q r x k hk hx hr := Set.mem_sInter.2 fun d hd =>
    (hS d hd).messageMeaningSharedKey p q r x k (Set.mem_sInter.1 hk d hd)
      (Set.mem_sInter.1 hx d hd) hr
  messageMeaningPublicKey p q r x k hk hx hr := Set.mem_sInter.2 fun d hd =>
    (hS d hd).messageMeaningPublicKey p q r x k (Set.mem_sInter.1 hk d hd)
      (Set.mem_sInter.1 hx d hd) hr
  messageMeaningSharedSecret p q x y hy hx := Set.mem_sInter.2 fun d hd =>
    (hS d hd).messageMeaningSharedSecret p q x y (Set.mem_sInter.1 hy d hd)
      (Set.mem_sInter.1 hx d hd)
  nonceVerification p q x hf hs hc := Set.mem_sInter.2 fun d hd =>
    (hS d hd).nonceVerification p q x (Set.mem_sInter.1 hf d hd) (Set.mem_sInter.1 hs d hd) hc
  jurisdiction p q x hc hb := Set.mem_sInter.2 fun d hd =>
    (hS d hd).jurisdiction p q x (Set.mem_sInter.1 hc d hd) (Set.mem_sInter.1 hb d hd)
  seesConj p x y h :=
    ⟨Set.mem_sInter.2 fun d hd => ((hS d hd).seesConj p x y (Set.mem_sInter.1 h d hd)).1,
      Set.mem_sInter.2 fun d hd => ((hS d hd).seesConj p x y (Set.mem_sInter.1 h d hd)).2⟩
  seesCombined p x y h := Set.mem_sInter.2 fun d hd =>
    (hS d hd).seesCombined p x y (Set.mem_sInter.1 h d hd)
  seesSharedKey p q r x k hk hx hr := Set.mem_sInter.2 fun d hd =>
    (hS d hd).seesSharedKey p q r x k (Set.mem_sInter.1 hk d hd) (Set.mem_sInter.1 hx d hd) hr
  seesOwnPublicKey p r x k hk hx hr := Set.mem_sInter.2 fun d hd =>
    (hS d hd).seesOwnPublicKey p r x k (Set.mem_sInter.1 hk d hd) (Set.mem_sInter.1 hx d hd) hr
  seesInverseKey p q r x k hk hx hr := Set.mem_sInter.2 fun d hd =>
    (hS d hd).seesInverseKey p q r x k (Set.mem_sInter.1 hk d hd) (Set.mem_sInter.1 hx d hd) hr
  freshConj p x y h :=
    ⟨Set.mem_sInter.2 fun d hd => ((hS d hd).freshConj p x y (Set.mem_sInter.1 h d hd)).1,
      Set.mem_sInter.2 fun d hd => ((hS d hd).freshConj p x y (Set.mem_sInter.1 h d hd)).2⟩
  freshEncryptFrom p r x k h := Set.mem_sInter.2 fun d hd =>
    (hS d hd).freshEncryptFrom p r x k (Set.mem_sInter.1 h d hd)
  freshCombined p x y h :=
    ⟨Set.mem_sInter.2 fun d hd => ((hS d hd).freshCombined p x y (Set.mem_sInter.1 h d hd)).1,
      Set.mem_sInter.2 fun d hd => ((hS d hd).freshCombined p x y (Set.mem_sInter.1 h d hd)).2⟩
  believesConj p x y hx hy := Set.mem_sInter.2 fun d hd =>
    (hS d hd).believesConj p x y (Set.mem_sInter.1 hx d hd) (Set.mem_sInter.1 hy d hd)
  believesConjParts p x y h :=
    ⟨Set.mem_sInter.2 fun d hd => ((hS d hd).believesConjParts p x y (Set.mem_sInter.1 h d hd)).1,
      Set.mem_sInter.2 fun d hd =>
        ((hS d hd).believesConjParts p x y (Set.mem_sInter.1 h d hd)).2⟩
  believesBelievesConjParts p q x y h :=
    ⟨Set.mem_sInter.2 fun d hd =>
        ((hS d hd).believesBelievesConjParts p q x y (Set.mem_sInter.1 h d hd)).1,
      Set.mem_sInter.2 fun d hd =>
        ((hS d hd).believesBelievesConjParts p q x y (Set.mem_sInter.1 h d hd)).2⟩
  believesOnceSaidConjParts p q x y h :=
    ⟨Set.mem_sInter.2 fun d hd =>
        ((hS d hd).believesOnceSaidConjParts p q x y (Set.mem_sInter.1 h d hd)).1,
      Set.mem_sInter.2 fun d hd =>
        ((hS d hd).believesOnceSaidConjParts p q x y (Set.mem_sInter.1 h d hd)).2⟩

/-- **BAN analysis with freshness from either input of a secret combination.**
Construct the many-sorted logic `Logic` on `Formula`, up to `Formula.SynEquiv`, with the
message-meaning rules for shared keys, public keys and secrets, cleartext nonce verification,
jurisdiction, component observation and decryption, and forward freshness rules.
Ciphertexts carry an originator; encrypted message meaning and decryption require that originator
to differ from the observer. Secret combinations are already idealized observations. The supplied
`privateKeyOf` identifies matching private keys. `Logic.hypotheses`, `Logic.postulates` and
`Logic.least` specify derivation from assumptions by these postulates. `Logic.analyses_iff`, with
`IdealizedMessages`, specifies protocol analysis from initial beliefs and idealized observations
to the principals' final beliefs.

Source: M. Burrows, M. Abadi and R. Needham, "A logic of authentication", ACM Transactions on
Computer Systems 8(1):18–36 (1990), §§2.1–2.2 and 2.4–2.5,
https://doi.org/10.1145/77648.77649. The non-self-origin convention is applied to both encrypted
message-meaning rules and all decryption rules; the nonce side condition excludes encryption at
every depth. Conjunction rules and ciphertext freshness are also explicit in the authors' SRC
Research Report 39, revised February 22, 1990, "Logical postulates", pp. 7–8. -/
def banLogic (Principal : Type u) (Key : Type v) (Atom : Type w) (privateKeyOf : Key → Key) :
    Logic (Principal := Principal) (Atom := Atom) privateKeyOf where
  -- The formulas derivable from `Γ`: those in every postulate-closed set containing `Γ`.
  derives Γ := ⋂₀ {d | Γ ⊆ d ∧ Postulates privateKeyOf d}
  hypotheses _ _ hf := Set.mem_sInter.2 fun _ hd => hd.1 hf
  postulates _ := Postulates.sInter fun _ hd => hd.2
  least _ Δ hΓΔ hΔ _ hf := Set.mem_sInter.1 hf Δ ⟨hΓΔ, hΔ⟩
  analyses initial received goals :=
    ∀ (p : Principal) (x : Formula Principal Key Atom), (p, x) ∈ goals →
      (.believes p x) ∈ ⋂₀ {d | AnalysisContext initial received ⊆ d ∧ Postulates privateKeyOf d}
  analyses_iff _ _ _ := Iff.rfl

end Cslib.Security.SymbolicProtocols.BANWanted
