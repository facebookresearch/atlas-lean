/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Basic

/-!
# Lambek calculi extended by Buszkowski rules

Derivability in the Lambek calculus with a finite set of Buszkowski rules, and in its
right-division fragment, are given by the cut-free derivation relation: the full calculus uses
all its rules, and the fragment restricts to right-division sequents derived without the two
left-division rules.
-/

@[expose] public section

namespace MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesWanted

inductive Formula : Type where
  | prim (k : ℕ) : Formula
  | over (B A : Formula) : Formula
  | under (A B : Formula) : Formula
  deriving DecidableEq

inductive BuszkowskiRule : Type where
  | b1 (p q r : ℕ) : BuszkowskiRule
  | b2 (p q r : ℕ) : BuszkowskiRule
  deriving DecidableEq

def OverOnly : Formula → Prop
  | .prim _ => True
  | .over B A => OverOnly B ∧ OverOnly A
  | .under _ _ => False

inductive Derivation (Rs : Finset BuszkowskiRule) (allowUnder : Bool) :
    List Formula → Formula → Prop where
  | ax (A : Formula) : Derivation Rs allowUnder [A] A
  | leftOver {Γ Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      Derivation Rs allowUnder Γ A → Derivation Rs allowUnder (Δ₁ ++ B :: Δ₂) C →
      Derivation Rs allowUnder (Δ₁ ++ .over B A :: Γ ++ Δ₂) C
  | rightOver {Γ : List Formula} {A B : Formula} :
      Derivation Rs allowUnder (Γ ++ [A]) B → Derivation Rs allowUnder Γ (.over B A)
  | leftUnder {Γ Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      allowUnder = true →
      Derivation Rs allowUnder Γ A → Derivation Rs allowUnder (Δ₁ ++ B :: Δ₂) C →
      Derivation Rs allowUnder (Δ₁ ++ Γ ++ .under A B :: Δ₂) C
  | rightUnder {Γ : List Formula} {A B : Formula} :
      allowUnder = true →
      Derivation Rs allowUnder (A :: Γ) B → Derivation Rs allowUnder Γ (.under A B)
  | b1 {Γ₁ Γ₂ : List Formula} {p q r : ℕ} :
      BuszkowskiRule.b1 p q r ∈ Rs →
      Derivation Rs allowUnder Γ₁ (.prim p) → Derivation Rs allowUnder Γ₂ (.prim q) →
      Derivation Rs allowUnder (Γ₁ ++ Γ₂) (.prim r)
  | b2 {Γ : List Formula} {p q r : ℕ} :
      BuszkowskiRule.b2 p q r ∈ Rs →
      Derivation Rs allowUnder (Γ ++ [.prim q]) (.prim p) →
      Derivation Rs allowUnder Γ (.prim r)

/-- The pair $P = (P_1, P_2)$ of derivability relations of the Lambek calculus $L^* + R$ and
of its right-division fragment $L^*_/ + R$, for a finite set $R$ (the argument `Rs`) of
Buszkowski rules. Formulas are built from primitive types $p_k$, $k \in \mathbb{N}$
(`prim k`), with right division $B/A$ (`over B A`) and left division $A\backslash B$
(`under A B`); an antecedent is a finite, possibly empty sequence of formulas. For every
antecedent $\Gamma$ and formula $A$, $P_1(\Gamma, A)$ holds exactly when the sequent
$\Gamma \to A$ is derivable from the identity axioms $D \to D$ (for every formula $D$), the
four division rules and the rules in $R$: $(/\to)$: from $\Gamma \to A$ and
$\Delta_1, B, \Delta_2 \to C$ derive $\Delta_1, B/A, \Gamma, \Delta_2 \to C$; $(\to/)$: from
$\Gamma, A \to B$ derive $\Gamma \to B/A$; $(\backslash\to)$: from $\Gamma \to A$ and
$\Delta_1, B, \Delta_2 \to C$ derive $\Delta_1, \Gamma, A\backslash B, \Delta_2 \to C$;
$(\to\backslash)$: from $A, \Gamma \to B$ derive $\Gamma \to A\backslash B$. $P_2(\Gamma, A)$
holds exactly when $A$ and every formula of $\Gamma$ use only right division $/$ and
$\Gamma \to A$ is derivable without the two $\backslash$ rules. There is no primitive cut
rule. Each Buszkowski rule fixes primitive types $p, q, r$, with premises $\Gamma_1 \to p$,
$\Gamma_2 \to q$ and conclusion $\Gamma_1, \Gamma_2 \to r$ ($B_1$), or premise
$\Gamma, q \to p$ and conclusion $\Gamma \to r$ ($B_2$), over possibly empty antecedents.

Source: M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus
with a relevant modality", Formal Grammar 2015/2016, LNCS 9804 (2016), pp. 240–256,
doi:10.1007/978-3-662-53042-9_14; arXiv:1601.06303v4, §1, pp. 1–2 and §3, pp. 5 and 10,
https://arxiv.org/abs/1601.06303v4. -/
public def lambekCalculusWithBuszkowskiRules (Rs : Finset BuszkowskiRule) :
    { P : (List Formula → Formula → Prop) × (List Formula → Formula → Prop) //
      (∀ Γ A, P.1 Γ A ↔ Derivation Rs true Γ A) ∧
      (∀ Γ A, P.2 Γ A ↔
        (OverOnly A ∧ (∀ B ∈ Γ, OverOnly B) ∧ Derivation Rs false Γ A)) } :=
  ⟨(Derivation Rs true,
      fun Γ A => OverOnly A ∧ (∀ B ∈ Γ, OverOnly B) ∧ Derivation Rs false Γ A),
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

namespace Derivation

variable {Rs : Finset BuszkowskiRule} {Ξ Δ₁ Δ₂ : List Formula} {A C : Formula}

-- Locate the designated occurrence, not merely some formula equal to it.
private theorem splitCutContext {Γ Δ : List Formula} (h : Γ ++ Δ = Δ₁ ++ A :: Δ₂) :
    (∃ T, Γ = Δ₁ ++ A :: T ∧ Δ₂ = T ++ Δ) ∨ (∃ T, Δ₁ = Γ ++ T ∧ Δ = T ++ A :: Δ₂) := by
  rcases List.append_eq_append_iff.mp h with h' | ⟨T, hΓ, hT⟩
  · exact .inr h'
  rcases List.cons_eq_append_iff.mp hT with ⟨rfl, rfl⟩ | ⟨T', rfl, rfl⟩
  · exact .inr ⟨[], by simpa using hΓ.symm, rfl⟩
  · exact .inl ⟨T', hΓ, rfl⟩

-- Invert either right introduction by pushing it through the left rules. Buszkowski rules
-- conclude only primitive types, so no extra inversion cases are needed for divisions.
private theorem invertDivision (d : Derivation Rs true Ξ A) :
    match A with
    | .prim _ => True
    | .over Y X => Derivation Rs true (Ξ ++ [X]) Y
    | .under X Y => Derivation Rs true (X :: Ξ) Y := by
  induction d with
  | ax A =>
    cases A with
    | prim => trivial
    | over => exact leftOver (Δ₁ := []) (Δ₂ := []) (Γ := [_]) (.ax _) (.ax _)
    | under => exact leftUnder (Δ₁ := []) (Δ₂ := []) (Γ := [_]) rfl (.ax _) (.ax _)
  | @leftOver Γ L R X Y C d₁ _ _ ih =>
    cases C with
    | prim => trivial
    | over _ Z =>
      simpa using leftOver (Δ₁ := L) (Δ₂ := R ++ [Z]) d₁ (by simpa using ih)
    | under Z _ => exact leftOver (Δ₁ := Z :: L) (Δ₂ := R) d₁ ih
  | @leftUnder Γ L R X Y C h d₁ _ _ ih =>
    cases C with
    | prim => trivial
    | over _ Z =>
      simpa using leftUnder (Δ₁ := L) (Δ₂ := R ++ [Z]) h d₁ (by simpa using ih)
    | under Z _ => exact leftUnder (Δ₁ := Z :: L) (Δ₂ := R) h d₁ ih
  | rightOver d _ | rightUnder _ d _ => exact d
  | b1 | b2 => trivial

-- Commute the cut through the right derivation, leaving only the two cases in which the
-- distinguished occurrence is the division introduced by the last left rule.
private theorem cutOfPrincipal (d : Derivation Rs true Ξ A)
    (over : ∀ {X Y Γ L R B}, A = .over Y X → Derivation Rs true Γ X →
      Derivation Rs true (L ++ Y :: R) B → Derivation Rs true (L ++ (Ξ ++ Γ) ++ R) B)
    (under : ∀ {X Y Γ L R B}, A = .under X Y → Derivation Rs true Γ X →
      Derivation Rs true (L ++ Y :: R) B → Derivation Rs true (L ++ (Γ ++ Ξ) ++ R) B)
    (e : Derivation Rs true (Δ₁ ++ A :: Δ₂) C) : Derivation Rs true (Δ₁ ++ Ξ ++ Δ₂) C := by
  generalize h : Δ₁ ++ A :: Δ₂ = Δ at e
  induction e generalizing Δ₁ Δ₂ with
  | ax B =>
    rcases List.append_eq_singleton_iff.mp h with ⟨rfl, he⟩ | ⟨_, he⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      simpa using d
    · cases he
  | @leftOver Γ L R X Y B d₁ d₂ ih₁ ih₂ =>
    rw [List.append_assoc, List.cons_append] at h
    rcases splitCutContext h.symm with ⟨T, rfl, rfl⟩ | ⟨T, rfl, ht⟩
    · have main := @ih₂ Δ₁ (T ++ Y :: R) (by simp)
      simpa using leftOver (Δ₁ := Δ₁ ++ Ξ ++ T) (Δ₂ := R) (B := Y) (C := B) d₁
        (by simpa using main)
    rcases List.cons_eq_append_iff.mp ht with ⟨rfl, he⟩ | ⟨S, rfl, hs⟩
    · obtain ⟨ha, rfl⟩ := List.cons.inj he
      simpa using over ha d₁ d₂
    rcases splitCutContext hs with ⟨T, rfl, rfl⟩ | ⟨T, rfl, rfl⟩
    · simpa using leftOver (Δ₁ := L) (Δ₂ := R) (@ih₁ S T rfl) d₂
    · have main := @ih₂ (L ++ Y :: T) Δ₂ (by simp)
      simpa using leftOver (Δ₁ := L) (Δ₂ := T ++ Ξ ++ Δ₂) (B := Y) (C := B) d₁
        (by simpa using main)
  | @leftUnder Γ L R X Y B hu d₁ d₂ ih₁ ih₂ =>
    rcases splitCutContext h.symm with ⟨T, ht, rfl⟩ | ⟨T, rfl, ht⟩
    · rcases splitCutContext ht with ⟨S, rfl, rfl⟩ | ⟨S, rfl, rfl⟩
      · have main := @ih₂ Δ₁ (S ++ Y :: R) (by simp)
        simpa using leftUnder (Δ₁ := Δ₁ ++ Ξ ++ S) (Δ₂ := R) (B := Y) (C := B) hu d₁
          (by simpa using main)
      · simpa using leftUnder (Δ₁ := L) (Δ₂ := R) hu (@ih₁ S T rfl) d₂
    rcases List.cons_eq_append_iff.mp ht with ⟨rfl, he⟩ | ⟨S, rfl, rfl⟩
    · obtain ⟨ha, rfl⟩ := List.cons.inj he
      simpa using under ha d₁ d₂
    · have main := @ih₂ (L ++ Y :: S) Δ₂ (by simp)
      simpa using leftUnder (Δ₁ := L) (Δ₂ := S ++ Ξ ++ Δ₂) (B := Y) (C := B) hu d₁
        (by simpa using main)
  | @rightOver Γ X Y _ ih =>
    subst Γ
    exact rightOver (by simpa using @ih Δ₁ (Δ₂ ++ [X]) (by simp))
  | @rightUnder Γ X Y hu _ ih =>
    subst Γ
    exact rightUnder hu (@ih (X :: Δ₁) Δ₂ rfl)
  | b1 hr d₁ d₂ ih₁ ih₂ =>
    rcases splitCutContext h.symm with ⟨T, rfl, rfl⟩ | ⟨T, rfl, rfl⟩
    · simpa using b1 hr (@ih₁ Δ₁ T rfl) d₂
    · simpa using b1 hr d₁ (@ih₂ T Δ₂ rfl)
  | @b2 Γ p q r hr _ ih =>
    subst Γ
    exact b2 hr (by simpa using @ih Δ₁ (Δ₂ ++ [.prim q]) (by simp))

/-- Cut is admissible in the two-division Lambek calculus `L*` extended by any finite set of
Buszkowski rules.
Given derivations of `Ξ → A` and `Δ₁, A, Δ₂ → C`, replacing this occurrence of `A` by `Ξ` gives
another derivable sequent. The ordered contexts `Ξ`, `Δ₁` and `Δ₂` may all be empty.

Source: [M. Kanovich, S. Kuznetsov and A. Scedrov, *Undecidability of the Lambek calculus with a
relevant modality* (§3, Theorem 2, pp. 5–6)][kanovich2016lambek] (not read; unverified). -/
theorem cut (d : Derivation Rs true Ξ A) (e : Derivation Rs true (Δ₁ ++ A :: Δ₂) C) :
    Derivation Rs true (Δ₁ ++ Ξ ++ Δ₂) C := by
  induction A generalizing Ξ Δ₁ Δ₂ C with
  | prim => exact cutOfPrincipal d (by nofun) (by nofun) e
  | over Y X ihY ihX =>
    refine cutOfPrincipal d ?_ (by nofun) e
    intro U V Γ L R B h d₁ d₂
    cases h
    have arg := ihX (Δ₁ := Ξ) (Δ₂ := []) d₁ (invertDivision d)
    exact ihY (Δ₁ := L) (Δ₂ := R) (by simpa using arg) d₂
  | under X Y ihX ihY =>
    refine cutOfPrincipal d (by nofun) ?_ e
    intro U V Γ L R B h d₁ d₂
    cases h
    have arg := ihX (Δ₁ := []) (Δ₂ := Ξ) d₁ (invertDivision d)
    exact ihY (Δ₁ := L) (Δ₂ := R) arg d₂

end Derivation

end MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesWanted
