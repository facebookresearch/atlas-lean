/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.AddSub

/-!
# Morrill’s two bracketed sequent calculi

A zone has a commutative stoup and an ordered sequence. Each bracket encloses a new zone, with
its own stoup. Left rules act in a zone at arbitrary bracket depth, not across an intervening
bracket. The 2015 and 2018 systems share the logical rules and the two rules that move formulas
between the stoup and the sequence. They differ in right promotion and island contraction.

Source: M. Kanovich, S. Kuznetsov and A. Scedrov, *The multiplicative-additive Lambek calculus
with subexponential and bracket modalities*, J. Logic, Language and Information 30 (2021) 31–88,
doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, §3, pp. 9–11.
-/

@[expose] public section

namespace Cslib.MorrillBrackets

/-- Formulas: atoms, the unit `1`, the product `prod A B` (`A · B`), the divisions `over C B`
(`C / B`) and `under A C` (`A \ C`), the additives `join` (`∨`) and `meet` (`∧`), the bracket
modalities `diamond` (`⟨⟩`) and `boxInv` (`[]⁻¹`), and the subexponential `bang` (`!`). -/
inductive Formula (Atom : Type*) where
  | atom (a : Atom)
  | unit
  | prod (A B : Formula Atom)
  | over (C B : Formula Atom)
  | under (A C : Formula Atom)
  | join (A B : Formula Atom)
  | meet (A B : Formula Atom)
  | diamond (A : Formula Atom)
  | boxInv (A : Formula Atom)
  | bang (A : Formula Atom)
  deriving DecidableEq

/-- A term of the ordered sequence is a formula or a bracketed zone. The stoup is a multiset,
so its order does not matter but the multiplicity of each formula is retained. -/
inductive Tree (Atom : Type*) where
  | form (A : Formula Atom)
  | bracket (stoup : Multiset (Formula Atom)) (seq : List (Tree Atom))

/-- A zone (the source's meta-formula): a stoup and an ordered sequence of tree terms, either
possibly empty. It is a whole antecedent or the contents of one bracket. -/
structure Zone (Atom : Type*) where
  stoup : Multiset (Formula Atom)
  seq : List (Tree Atom)

variable {Atom : Type*}

/-- Surround a whole zone by brackets and retain its stoup inside the brackets. -/
def Zone.wrap (z : Zone Atom) : Tree Atom := .bracket z.stoup z.seq

/-- A one-hole context, locating a whole zone: either `hole`, or `surround K ζ Δ₁ Δ₂`, the frame
`ζ; Δ₁, [–], Δ₂` placed in the hole of the context `K`. -/
inductive Context (Atom : Type*) where
  | hole
  | surround (outer : Context Atom) (stoup : Multiset (Formula Atom))
      (left right : List (Tree Atom))

/-- Fill the hole with the zone `z`: `hole.fill z = z` and
`(surround K ζ Δ₁ Δ₂).fill z = K.fill ⟨ζ, Δ₁ ++ z.wrap :: Δ₂⟩`. -/
def Context.fill : Context Atom → Zone Atom → Zone Atom
  | .hole, z => z
  | .surround outer stoup left right, z => outer.fill ⟨stoup, left ++ z.wrap :: right⟩

/-- The two calculi: `older` is the 2015 calculus `!^2015_b MALC* b(st)` and `newer` the 2018
calculus `!^2018_b MALC* b(st)`; they differ only in right promotion and contraction. -/
inductive Edition where
  /-- The 2015 calculus `!^2015_b MALC* b(st)`. -/
  | older
  /-- The 2018 calculus `!^2018_b MALC* b(st)`. -/
  | newer
  deriving DecidableEq

/-- Cut-free derivability of `z ⇒ A` in the 2015 (`older`) or 2018 (`newer`) calculus.

A zone `ζ; Γ` has stoup `ζ` and sequence `Γ`, `[ζ; Γ]` is a bracket around it, and `K(ζ; Γ)` is
`K.fill ⟨ζ, Γ⟩`, the zone in the hole of a context `K` at any bracket depth. The axiom has an
empty stoup. The left rules, `!L`, `!P` and both contractions act on one zone `K(ζ; Γ)` at any
bracket depth, never across a bracket, and the binary multiplicative rules add the stoups of their
premises. Both editions share every rule except the two promotions and the two contractions.
The 2015 calculus adds promotion from `ζ; ⇒ B` to `ζ; ⇒ !B` (empty sequence) and contraction
from `K(ζ₁ + ζ₂; Γ₁, [ζ₂; Γ₂], Γ₃) ⇒ B` to `K(ζ₁ + ζ₂; Γ₁, Γ₂, Γ₃) ⇒ B` for nonempty `ζ₂`. The
2018 calculus adds promotion from `!A ⇒ B` to `!A ⇒ !B` (empty stoup) and contraction from
`K(ζ, A; Γ₁, [A; Γ₂], Γ₃) ⇒ B` to `K(ζ, A; Γ₁, [[Γ₂]], Γ₃) ⇒ B`. There is no cut rule. -/
inductive Derivable : Edition → Zone Atom → Formula Atom → Prop where
  /-- Axiom: `A ⇒ A` with an empty stoup. -/
  | ax {e} (A) : Derivable e ⟨0, [.form A]⟩ A
  /-- `/L`: from `ζ; Γ ⇒ A` and `K(ξ; Δ₁, B, Δ₂) ⇒ C` infer `K(ζ + ξ; Δ₁, B / A, Γ, Δ₂) ⇒ C`. -/
  | overL {e K s t Γ l r A B C} : Derivable e ⟨s, Γ⟩ A →
      Derivable e (Context.fill K ⟨t, l ++ .form B :: r⟩) C →
      Derivable e (K.fill ⟨s + t, l ++ .form (.over B A) :: Γ ++ r⟩) C
  /-- `/R`: from `ζ; Γ, A ⇒ B` infer `ζ; Γ ⇒ B / A`. -/
  | overR {e s Γ A B} : Derivable e ⟨s, Γ ++ [.form A]⟩ B → Derivable e ⟨s, Γ⟩ (.over B A)
  /-- `\L`: from `ζ; Γ ⇒ A` and `K(ξ; Δ₁, B, Δ₂) ⇒ C` infer `K(ζ + ξ; Δ₁, Γ, A \ B, Δ₂) ⇒ C`. -/
  | underL {e K s t Γ l r A B C} : Derivable e ⟨s, Γ⟩ A →
      Derivable e (Context.fill K ⟨t, l ++ .form B :: r⟩) C →
      Derivable e (K.fill ⟨s + t, l ++ Γ ++ .form (.under A B) :: r⟩) C
  /-- `\R`: from `ζ; A, Γ ⇒ B` infer `ζ; Γ ⇒ A \ B`. -/
  | underR {e s Γ A B} : Derivable e ⟨s, .form A :: Γ⟩ B → Derivable e ⟨s, Γ⟩ (.under A B)
  /-- `·L`: from `K(ζ; Δ₁, A, B, Δ₂) ⇒ C` infer `K(ζ; Δ₁, A · B, Δ₂) ⇒ C`. -/
  | prodL {e K s l r A B C} : Derivable e (Context.fill K ⟨s, l ++ .form A :: .form B :: r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form (.prod A B) :: r⟩) C
  /-- `·R`: from `ζ; Γ ⇒ A` and `ξ; Δ ⇒ B` infer `ζ + ξ; Γ, Δ ⇒ A · B`. -/
  | prodR {e s t Γ Δ A B} : Derivable e ⟨s, Γ⟩ A → Derivable e ⟨t, Δ⟩ B →
      Derivable e ⟨s + t, Γ ++ Δ⟩ (.prod A B)
  /-- `1L`: from `K(ζ; Δ₁, Δ₂) ⇒ C` infer `K(ζ; Δ₁, 1, Δ₂) ⇒ C`. -/
  | unitL {e K s l r C} : Derivable e (Context.fill K ⟨s, l ++ r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form .unit :: r⟩) C
  /-- `1R`: `⇒ 1` with an empty stoup and an empty sequence. -/
  | unitR {e} : Derivable e ⟨0, []⟩ .unit
  /-- `∨L`: from `K(ζ; Δ₁, A, Δ₂) ⇒ C` and `K(ζ; Δ₁, B, Δ₂) ⇒ C` infer `K(ζ; Δ₁, A ∨ B, Δ₂) ⇒ C`. -/
  | joinL {e K s l r A B C} : Derivable e (Context.fill K ⟨s, l ++ .form A :: r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form B :: r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form (.join A B) :: r⟩) C
  /-- `∨R₁`: from `z ⇒ A` infer `z ⇒ A ∨ B`. -/
  | joinR₁ {e z A B} : Derivable e z A → Derivable e z (.join A B)
  /-- `∨R₂`: from `z ⇒ B` infer `z ⇒ A ∨ B`. -/
  | joinR₂ {e z A B} : Derivable e z B → Derivable e z (.join A B)
  /-- `∧L₁`: from `K(ζ; Δ₁, A, Δ₂) ⇒ C` infer `K(ζ; Δ₁, A ∧ B, Δ₂) ⇒ C`. -/
  | meetL₁ {e K s l r A B C} : Derivable e (Context.fill K ⟨s, l ++ .form A :: r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form (.meet A B) :: r⟩) C
  /-- `∧L₂`: from `K(ζ; Δ₁, B, Δ₂) ⇒ C` infer `K(ζ; Δ₁, A ∧ B, Δ₂) ⇒ C`. -/
  | meetL₂ {e K s l r A B C} : Derivable e (Context.fill K ⟨s, l ++ .form B :: r⟩) C →
      Derivable e (K.fill ⟨s, l ++ .form (.meet A B) :: r⟩) C
  /-- `∧R`: from `z ⇒ A` and `z ⇒ B` infer `z ⇒ A ∧ B`. -/
  | meetR {e z A B} : Derivable e z A → Derivable e z B → Derivable e z (.meet A B)
  /-- `[]⁻¹L`: from `K(ζ; Δ₁, A, Δ₂) ⇒ B` infer `K(ζ; Δ₁, [[]⁻¹A], Δ₂) ⇒ B`; the new bracket has an
    empty stoup. -/
  | boxL {e K s l r A B} : Derivable e (Context.fill K ⟨s, l ++ .form A :: r⟩) B →
      Derivable e (K.fill ⟨s, l ++ .bracket 0 [.form (.boxInv A)] :: r⟩) B
  /-- `[]⁻¹R`: from `[z] ⇒ A`, with an empty outer stoup, infer `z ⇒ []⁻¹A`. -/
  | boxR {e z A} : Derivable e ⟨0, [Zone.wrap z]⟩ A → Derivable e z (.boxInv A)
  /-- `⟨⟩L`: from `K(ζ; Δ₁, [A], Δ₂) ⇒ B` infer `K(ζ; Δ₁, ⟨⟩A, Δ₂) ⇒ B`; the bracket has an empty
    stoup. -/
  | diamondL {e K s l r A B} : Derivable e (Context.fill K ⟨s, l ++ .bracket 0 [.form A] :: r⟩) B →
      Derivable e (K.fill ⟨s, l ++ .form (.diamond A) :: r⟩) B
  /-- `⟨⟩R`: from `z ⇒ A` infer `[z] ⇒ ⟨⟩A`, with an empty outer stoup. -/
  | diamondR {e z A} : Derivable e z A → Derivable e ⟨0, [Zone.wrap z]⟩ (.diamond A)
  /-- `!L`: from `K(ζ, A; Δ₁, Δ₂) ⇒ B` infer `K(ζ; Δ₁, !A, Δ₂) ⇒ B`. -/
  | bangL {e K s l r A B} : Derivable e (Context.fill K ⟨A ::ₘ s, l ++ r⟩) B →
      Derivable e (K.fill ⟨s, l ++ .form (.bang A) :: r⟩) B
  /-- `!P`: from `K(ζ; Δ₁, A, Δ₂) ⇒ B` infer `K(ζ, A; Δ₁, Δ₂) ⇒ B`. -/
  | perm {e K s l r A B} : Derivable e (Context.fill K ⟨s, l ++ .form A :: r⟩) B →
      Derivable e (K.fill ⟨A ::ₘ s, l ++ r⟩) B
  /-- 2015 `!R`: from `ζ; ⇒ B`, with an empty sequence, infer `ζ; ⇒ !B`. -/
  | promoteOlder {s B} : Derivable .older ⟨s, []⟩ B → Derivable .older ⟨s, []⟩ (.bang B)
  /-- 2018 `!R`: from `!A ⇒ B`, with an empty stoup, infer `!A ⇒ !B`. -/
  | promoteNewer {A B} : Derivable .newer ⟨0, [.form (.bang A)]⟩ B →
      Derivable .newer ⟨0, [.form (.bang A)]⟩ (.bang B)
  /-- 2015 `!C`: for nonempty `ξ`, from `K(ζ + ξ; Δ₁, [ξ; Γ], Δ₂) ⇒ B` infer
    `K(ζ + ξ; Δ₁, Γ, Δ₂) ⇒ B`. -/
  | contractOlder {K s t l Γ r B} : t ≠ 0 →
      Derivable .older (Context.fill K ⟨s + t, l ++ .bracket t Γ :: r⟩) B →
      Derivable .older (K.fill ⟨s + t, l ++ Γ ++ r⟩) B
  /-- 2018 `!C`: from `K(ζ, A; Δ₁, [A; Γ], Δ₂) ⇒ B` infer `K(ζ, A; Δ₁, [[Γ]], Δ₂) ⇒ B`; the two new
    brackets have empty stoups. -/
  | contractNewer {K s A l Γ r B} :
      Derivable .newer (Context.fill K ⟨A ::ₘ s, l ++ .bracket {A} Γ :: r⟩) B →
      Derivable .newer (K.fill ⟨A ::ₘ s, l ++ .bracket 0 [.bracket 0 Γ] :: r⟩) B

end Cslib.MorrillBrackets
