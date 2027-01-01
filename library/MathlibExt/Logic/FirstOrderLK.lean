/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Syntax

/-!
# First-order LK

A proof tree records each inference separately. Its two indices are ordered lists, with the
principal formula at the front on the left and at the end on the right. The Boolean parameter
controls whether cut is available throughout the tree.
-/

@[expose] public section

open FirstOrder

namespace MathlibExt.Logic.FirstOrderLK

universe u v

/-- Formula expressions over a ranked language. Terms use the left copy of `ℕ` for free
symbols and the right copy for bound symbols. Predicates have no special equality case.
Functions and predicates of arity zero take empty argument families.

Source: S. R. Buss, “An Introduction to Proof Theory,” in Handbook of Proof Theory,
ed. S. R. Buss, Elsevier (1998), Chapter I, §§1.2.1–1.2.3 and 2.3.2–2.3.3, with the variable
convention on pp. 31–32. https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf
(not read; unverified). -/
inductive Formula (L : Language.{u, v}) where
  | atom {n : ℕ} (p : L.Relations n) (ts : Fin n → L.Term (ℕ ⊕ ℕ))
  | neg (A : Formula L)
  | conj (A B : Formula L)
  | disj (A B : Formula L)
  | impl (A B : Formula L)
  | all (x : ℕ) (A : Formula L)
  | ex (x : ℕ) (A : Formula L)

variable {L : Language.{u, v}}

/-- Symbols with an occurrence outside any binder for that symbol. A quantifier binds only
the right tag of its name. -/
def Formula.vars : Formula L → Finset (ℕ ⊕ ℕ)
  | .atom _ ts => Finset.univ.biUnion fun i ↦ (ts i).varFinset
  | .neg A => A.vars
  | .conj A B | .disj A B | .impl A B => A.vars ∪ B.vars
  | .all x A | .ex x A => A.vars.erase (.inr x)

/-- Every occurrence of a bound-variable symbol is in the scope of a binder for it. -/
def Formula.WellFormed (A : Formula L) : Prop := ∀ x, Sum.inr x ∉ A.vars

/-- Replace unbound occurrences of the bound symbol `x` by a term containing only free symbols.
A binder of the same name shields its whole body. -/
def Formula.instantiate (x : ℕ) (t : L.Term ℕ) : Formula L → Formula L
  | .atom p ts => .atom p fun i ↦
      (ts i).subst fun z ↦ if z = .inr x then t.relabel Sum.inl else .var z
  | .neg A => .neg (A.instantiate x t)
  | .conj A B => .conj (A.instantiate x t) (B.instantiate x t)
  | .disj A B => .disj (A.instantiate x t) (B.instantiate x t)
  | .impl A B => .impl (A.instantiate x t) (B.instantiate x t)
  | .all y A => .all y (if y = x then A else A.instantiate x t)
  | .ex y A => .ex y (if y = x then A else A.instantiate x t)

/-- The free symbol `b` occurs nowhere on either side of the sequent. -/
def Fresh (b : ℕ) (Γ Δ : List (Formula L)) : Prop :=
  ∀ A ∈ Γ ++ Δ, Sum.inl b ∉ A.vars

/-- Finite LK trees rooted at the indicated sequent. Leaves are singleton atomic identities.
Exchange swaps adjacent formulas. Cut shares both contexts and requires `allowCut = true`.
The eigenvariable of universal right or existential left must be fresh in the full conclusion.

Source: S. R. Buss, “An Introduction to Proof Theory,” in Handbook of Proof Theory,
ed. S. R. Buss, Elsevier (1998), Chapter I, §§1.2.1–1.2.3 and 2.3.2–2.3.3, with the variable
convention on pp. 31–32. https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf
(not read; unverified). -/
inductive Deriv (allowCut : Bool) : List (Formula L) → List (Formula L) → Type (max u v) where
  | ax {n} {p : L.Relations n} {ts} : (Formula.atom p ts).WellFormed →
      Deriv allowCut [.atom p ts] [.atom p ts]
  | exchL {Γ Δ rest A B} : Deriv allowCut (Γ ++ A :: B :: rest) Δ →
      Deriv allowCut (Γ ++ B :: A :: rest) Δ
  | exchR {Γ Δ rest A B} : Deriv allowCut Γ (Δ ++ A :: B :: rest) →
      Deriv allowCut Γ (Δ ++ B :: A :: rest)
  | contrL {Γ Δ A} : Deriv allowCut (A :: A :: Γ) Δ → Deriv allowCut (A :: Γ) Δ
  | contrR {Γ Δ A} : Deriv allowCut Γ (Δ ++ [A, A]) → Deriv allowCut Γ (Δ ++ [A])
  | weakL {Γ Δ} {A : Formula L} : A.WellFormed → Deriv allowCut Γ Δ → Deriv allowCut (A :: Γ) Δ
  | weakR {Γ Δ} {A : Formula L} : A.WellFormed → Deriv allowCut Γ Δ → Deriv allowCut Γ (Δ ++ [A])
  | cut {Γ Δ A} : allowCut = true → Deriv allowCut Γ (Δ ++ [A]) →
      Deriv allowCut (A :: Γ) Δ → Deriv allowCut Γ Δ
  | negL {Γ Δ A} : Deriv allowCut Γ (Δ ++ [A]) → Deriv allowCut (.neg A :: Γ) Δ
  | negR {Γ Δ A} : Deriv allowCut (A :: Γ) Δ → Deriv allowCut Γ (Δ ++ [.neg A])
  | conjL {Γ Δ A B} : Deriv allowCut (A :: B :: Γ) Δ → Deriv allowCut (.conj A B :: Γ) Δ
  | conjR {Γ Δ A B} : Deriv allowCut Γ (Δ ++ [A]) → Deriv allowCut Γ (Δ ++ [B]) →
      Deriv allowCut Γ (Δ ++ [.conj A B])
  | disjL {Γ Δ A B} : Deriv allowCut (A :: Γ) Δ → Deriv allowCut (B :: Γ) Δ →
      Deriv allowCut (.disj A B :: Γ) Δ
  | disjR {Γ Δ A B} : Deriv allowCut Γ (Δ ++ [A, B]) → Deriv allowCut Γ (Δ ++ [.disj A B])
  | implL {Γ Δ A B} : Deriv allowCut Γ (Δ ++ [A]) → Deriv allowCut (B :: Γ) Δ →
      Deriv allowCut (.impl A B :: Γ) Δ
  | implR {Γ Δ A B} : Deriv allowCut (A :: Γ) (Δ ++ [B]) → Deriv allowCut Γ (Δ ++ [.impl A B])
  | allL {Γ Δ x A t} : (Formula.all x A).WellFormed →
      Deriv allowCut (A.instantiate x t :: Γ) Δ → Deriv allowCut (.all x A :: Γ) Δ
  | allR {Γ Δ x A b} : (Formula.all x A).WellFormed → Fresh b Γ (Δ ++ [.all x A]) →
      Deriv allowCut Γ (Δ ++ [A.instantiate x (.var b)]) → Deriv allowCut Γ (Δ ++ [.all x A])
  | exL {Γ Δ x A b} : (Formula.ex x A).WellFormed → Fresh b (.ex x A :: Γ) Δ →
      Deriv allowCut (A.instantiate x (.var b) :: Γ) Δ → Deriv allowCut (.ex x A :: Γ) Δ
  | exR {Γ Δ x A t} : (Formula.ex x A).WellFormed →
      Deriv allowCut Γ (Δ ++ [A.instantiate x t]) → Deriv allowCut Γ (Δ ++ [.ex x A])

/-- There is an LK proof of this sequent, with cut permitted. -/
def Derives (Γ Δ : List (Formula L)) : Prop := Nonempty (Deriv true Γ Δ)

/-- There is an LK proof of this sequent with no cut node. -/
def CutFree (Γ Δ : List (Formula L)) : Prop := Nonempty (Deriv false Γ Δ)

variable {Γ Δ : List (Formula L)}

/-- Both sides of every derivable sequent consist entirely of well-formed formulas. -/
theorem Deriv.wellFormed {c} (d : Deriv c Γ Δ) : ∀ A ∈ Γ ++ Δ, A.WellFormed := by
  induction d <;>
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true,
      Formula.WellFormed, Formula.vars, Finset.mem_union, not_or, forall_and] at * <;>
    grind only

/-- Every cut-free proof witnesses derivability in the system allowing cut. -/
theorem CutFree.derives (h : CutFree Γ Δ) : Derives Γ Δ := by
  obtain ⟨d⟩ := h
  suffices Deriv true Γ Δ from ⟨this⟩
  induction d with
  | ax h => exact .ax h
  | exchL _ d => exact .exchL d
  | exchR _ d => exact .exchR d
  | contrL _ d => exact .contrL d
  | contrR _ d => exact .contrR d
  | weakL h _ d => exact .weakL h d
  | weakR h _ d => exact .weakR h d
  | cut h => contradiction
  | negL _ d => exact .negL d
  | negR _ d => exact .negR d
  | conjL _ d => exact .conjL d
  | conjR _ _ d e => exact .conjR d e
  | disjL _ _ d e => exact .disjL d e
  | disjR _ d => exact .disjR d
  | implL _ _ d e => exact .implL d e
  | implR _ d => exact .implR d
  | allL h _ d => exact .allL h d
  | allR h f _ d => exact .allR h f d
  | exL h f _ d => exact .exL h f d
  | exR h _ d => exact .exR h d

end MathlibExt.Logic.FirstOrderLK
