/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Crypto.Protocols.DolevYao.Deduction

/-!
# Dolev–Yao terms and inference systems

Rule variables and variables in the knowledge set may have different types. In particular, the
seven standard rules need only two schematic variables, even when the messages have none.
Using `Msg` for the term syntax lets both ground and open terms share the same subterm operation.
-/

@[expose] public section

universe u v w

namespace Cslib.Crypto.Protocols.DolevYao

/-- Terms over names `N` and variables `X`. Atoms tagged `inl` are names and those tagged `inr`
are variables. The other constructors are pairing, symmetric and asymmetric encryption, and
public key formation. `Msg.subterms` collects the subterms, including the term itself, using
decidable equality on the atoms (classical if necessary).

Source: [V. Cortier and S. Kremer, *Formal models and techniques for analyzing security protocols:
a tutorial* (§3.1, Definition 3.1)][cortier2014formal] (not read; unverified). -/
abbrev Term (N : Type u) (X : Type v) := Msg (N ⊕ X)

variable {N : Type u} {X : Type v} {Y : Type w}

/-- Simultaneously replace the variables of a term by terms over the same names, fixing names. -/
def Term.subst (σ : X → Term N Y) : Term N X → Term N Y
  | .atom (.inl n) => .atom (.inl n)
  | .atom (.inr x) => σ x
  | .pair a b => .pair (Term.subst σ a) (Term.subst σ b)
  | .senc a b => .senc (Term.subst σ a) (Term.subst σ b)
  | .aenc a b => .aenc (Term.subst σ a) (Term.subst σ b)
  | .pk a => .pk (Term.subst σ a)

/-- An inference rule over names `N` and variables `X` has a finite list of premises and a
conclusion. An inference system is a set of such rules.

Source: [V. Cortier and S. Kremer, *Formal models and techniques for analyzing security protocols:
a tutorial* (§3.2, Definition 3.3)][cortier2014formal] (not read; unverified). -/
structure Rule (N : Type u) (X : Type v) where
  premises : List (Term N X)
  conclusion : Term N X

/-- The Dolev–Yao system over names `N`, with `false` and `true` as the variables `x` and `y`.
It forms pairs and both kinds of ciphertext, projects either component of a pair, and decrypts
with the symmetric key or the private key corresponding to the encrypting public key. There is
no rule forming a public key.

Source: [V. Cortier and S. Kremer, *Formal models and techniques for analyzing security protocols:
a tutorial* (§3.2, Figure 3.1)][cortier2014formal] (not read; unverified). -/
def standardRules (N : Type u) : Set (Rule N Bool) :=
  let x : Term N Bool := .atom (.inr false)
  let y : Term N Bool := .atom (.inr true)
  {⟨[x, y], .pair x y⟩, ⟨[x, y], .senc x y⟩, ⟨[x, y], .aenc x y⟩,
   ⟨[.pair x y], x⟩, ⟨[.pair x y], y⟩, ⟨[.senc x y, y], x⟩, ⟨[.aenc x (.pk y), y], x⟩}

/-- A proof tree for a term from `S` in the rule set `I`. Its index is its root label. Leaves
must belong to `S`, so a rule node has at least one child. One substitution instantiates the
conclusion and all premises, with a child for each premise occurrence.

Source: [V. Cortier and S. Kremer, *Formal models and techniques for analyzing security protocols:
a tutorial* (§3.2, Definition 3.4)][cortier2014formal] (not read; unverified). -/
inductive ProofTree (I : Set (Rule N X)) (S : Set (Term N Y)) : Term N Y → Type (max u v w) where
  | leaf {t : Term N Y} (ht : t ∈ S) : ProofTree I S t
  | node (r : Rule N X) (hr : r ∈ I) (σ : X → Term N Y) (hne : r.premises ≠ [])
      (children : ∀ i : Fin r.premises.length, ProofTree I S ((r.premises.get i).subst σ)) :
      ProofTree I S (r.conclusion.subst σ)

/-- A term `t` is deducible from an arbitrary set `S` by the rules of `I` if a proof tree
with root `t` and leaves in `S` exists.

Source: [V. Cortier and S. Kremer, *Formal models and techniques for analyzing security protocols:
a tutorial* (§3.2, Definition 3.4)][cortier2014formal] (not read; unverified). -/
def DeducibleIn (I : Set (Rule N X)) (S : Set (Term N Y)) (t : Term N Y) : Prop :=
  Nonempty (ProofTree I S t)

/-- The intruder deduction problem for `I`: given a finite set of terms `S` and a target `t`,
is `t` deducible from `S` by `I`?

Source: [V. Cortier and S. Kremer, *Formal models and techniques for analyzing security protocols:
a tutorial* (§3.3, Definition 3.5)][cortier2014formal] (not read; unverified). -/
def intruderDeduction (I : Set (Rule N X)) (S : Finset (Term N Y)) (t : Term N Y) : Prop :=
  DeducibleIn I ↑S t

/-- For any knowledge set and target over names `N` and variables `Y`, proof trees for the
seven standard rules give precisely `Deducible` on messages with atoms in `N ⊕ Y`. -/
theorem deducibleIn_standardRules_iff (S : Set (Term N Y)) (t : Term N Y) :
    DeducibleIn (standardRules N) S t ↔ Deducible S t := by
  constructor
  · rintro ⟨d⟩
    induction d with
    | leaf ht => exact .mem ht
    | node r hr σ _ _ ih =>
      simp only [standardRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .pair (ih 0) (ih 1)
      · exact .senc (ih 0) (ih 1)
      · exact .aenc (ih 0) (ih 1)
      · exact .fst (ih 0)
      · exact .snd (ih 0)
      · exact .sdec (ih 0) (ih 1)
      · exact .adec (ih 0) (ih 1)
  · intro d
    let x : Term N Bool := .atom (.inr false)
    let y : Term N Bool := .atom (.inr true)
    let σ (m n : Term N Y) (b : Bool) := if b then n else m
    have step (m n : Term N Y) (p : Term N Bool) (ps : List (Term N Bool)) (c : Term N Bool)
        (hr : ⟨p :: ps, c⟩ ∈ standardRules N)
        (hp : ∀ q ∈ p :: ps, DeducibleIn (standardRules N) S (q.subst (σ m n))) :
        DeducibleIn (standardRules N) S (c.subst (σ m n)) :=
      ⟨.node ⟨p :: ps, c⟩ hr (σ m n) (by simp) fun i => (hp _ (List.get_mem _ i)).some⟩
    induction d
    case mem h => exact ⟨.leaf h⟩
    case' pair m n _ _ _ _ => apply step m n x [y] (.pair x y)
    case' senc m n _ _ _ _ => apply step m n x [y] (.senc x y)
    case' aenc m n _ _ _ _ => apply step m n x [y] (.aenc x y)
    case' fst m n _ _ => apply step m n (.pair x y) [] x
    case' snd m n _ _ => apply step m n (.pair x y) [] y
    case' sdec m n _ _ _ _ => apply step m n (.senc x y) [y] x
    case' adec m n _ _ _ _ => apply step m n (.aenc x (.pk y)) [y] x
    all_goals solve | simp [standardRules, x, y] | simp [x, y, Term.subst, σ, *]

end Cslib.Crypto.Protocols.DolevYao
