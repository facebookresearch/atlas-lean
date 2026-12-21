/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.PiLex

/-!
# Lexicographic path ordering

This module defines the lexicographic path ordering (LPO) on first-order terms induced by a
precedence on the function symbols, as the least relation closed under its defining clauses, and
supplies `lexicographicPathOrdering`. It also proves the variable condition: if
$s \succ_{\mathrm{lpo}} t$, then every variable of $t$ occurs in $s$
(`lexicographicPathOrdering_varFinset_subset`). The proof uses only the defining clauses, by
induction on $s$ and then on $t$.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf, §4.5, p. 119 (the defining
clauses); §3.1, pp. 45–48 (variables and terms).
-/

@[expose] public section

namespace MathlibExt.Logic.LexicographicPathOrderingWanted

open FirstOrder FirstOrder.Language

universe u v u'

/-- `LpoData L α` consists of a binary relation `R` on terms and a proof that `R s t`
holds exactly in the following cases. Either `t` is a variable occurring in `s` and
`t ≠ s`, or `s = f(u)` and `t = g(v)` are function applications and at least one of
these holds: (a) some `uᵢ` equals `t` or satisfies `R uᵢ t`; (b) `f` is above `g` in the
precedence and `R s vⱼ` for every `j`; (c) the heads are equal, `R s vⱼ` for every `j`,
and there is an index `k` with `uᵢ = vᵢ` for all `i < k` and `R uₖ vₖ`.
`L` is the finite signature, `α` the countably infinite variable set, and the precedence
is the strict order of a `PartialOrder` on the function symbols `Σ n, L.Functions n`.
`DecidableEq α` is needed for `Term.varFinset`. -/
structure LpoData (L : Language.{u, v}) (α : Type u') [DecidableEq α] [Countable α]
    [Infinite α] [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    [PartialOrder (Σ n, L.Functions n)] where
  /-- The lexicographic path ordering relation on terms. -/
  lpo : L.Term α → L.Term α → Prop
  /-- The defining clauses: `lpo s t` holds iff either `t` is a variable occurring in `s`
  and `t ≠ s`, or `s = f (sᵢ)` and `t = g (tⱼ)` with (a) some `sᵢ` equal to `t` or above it,
  (b) `f ≻ g` and `s` above every `tⱼ`, or (c) `f = g`, `s` above every `tⱼ`, and the
  argument lists related lexicographically. -/
  spec : ∀ s t, lpo s t ↔
    (∃ x : α, t = .var x ∧ x ∈ s.varFinset ∧ t ≠ s) ∨
    (∃ (m n : ℕ) (f : L.Functions m) (sargs : Fin m → L.Term α)
       (g : L.Functions n) (targs : Fin n → L.Term α),
      s = .func f sargs ∧ t = .func g targs ∧
      ((∃ i, sargs i = t ∨ lpo (sargs i) t) ∨
       ((⟨n, g⟩ : Σ n, L.Functions n) < ⟨m, f⟩ ∧ ∀ j, lpo s (targs j)) ∨
       (∃ h : m = n, (h ▸ f) = g ∧ (∀ j, lpo s (targs j)) ∧
         Pi.Lex (· < ·) (fun {_} => lpo) sargs
           (fun i => targs ⟨i.val, h ▸ i.isLt⟩))))

/-- **Lexicographic path ordering.** The relation `≻ₗₚₒ` on terms over a finite signature
with a precedence (a strict partial order) on its function symbols and countably infinite
variables, characterized by its defining clauses: `s ≻ₗₚₒ t` iff `t` is a variable
occurring in `s` with `t ≠ s`, or `s = f (s₁, …, sₘ)` and `t = g (t₁, …, tₙ)` with (a)
`sᵢ ≽ₗₚₒ t` for some `i`, (b) `f ≻ g` and `s ≻ₗₚₒ tⱼ` for all `j`, or (c) `f = g`,
`s ≻ₗₚₒ tⱼ` for all `j`, and the argument lists related by the lexicographic combination
of `≻ₗₚₒ`. Here `≽ₗₚₒ` is equality or strict LPO. Source: U. Waldmann, *Automated
Reasoning*, winter semester 2019/20,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf, §4.5, p. 119. -/
@[nolint unusedArguments]
public def lexicographicPathOrdering (L : Language.{u, v}) (α : Type u')
    [DecidableEq α] [Countable α] [Infinite α] [Finite (Σ n, L.Functions n)]
    [Finite (Σ n, L.Relations n)] [PartialOrder (Σ n, L.Functions n)] : LpoData L α := by
  -- The clauses of `LpoData.spec`, for an arbitrary relation `R` in place of `lpo`.
  let F : (L.Term α → L.Term α → Prop) → L.Term α → L.Term α → Prop := fun R s t =>
    (∃ x : α, t = .var x ∧ x ∈ s.varFinset ∧ t ≠ s) ∨
    (∃ (m n : ℕ) (f : L.Functions m) (sargs : Fin m → L.Term α)
       (g : L.Functions n) (targs : Fin n → L.Term α),
      s = .func f sargs ∧ t = .func g targs ∧
      ((∃ i, sargs i = t ∨ R (sargs i) t) ∨
       ((⟨n, g⟩ : Σ n, L.Functions n) < ⟨m, f⟩ ∧ ∀ j, R s (targs j)) ∨
       (∃ h : m = n, (h ▸ f) = g ∧ (∀ j, R s (targs j)) ∧
         Pi.Lex (· < ·) (fun {_} => R) sargs
           (fun i => targs ⟨i.val, h ▸ i.isLt⟩))))
  have mono : ∀ {R R' : L.Term α → L.Term α → Prop}, (∀ a b, R a b → R' a b) →
      ∀ a b, F R a b → F R' a b := by
    intro R R' hR a b hab
    rcases hab with hab | ⟨m, n, f, sargs, g, targs, ha, hb, hab⟩
    · exact Or.inl hab
    · refine Or.inr ⟨m, n, f, sargs, g, targs, ha, hb, ?_⟩
      rcases hab with ⟨i, hi | hi⟩ | ⟨hfg, hall⟩ | ⟨h, hfg, hall, k, hk, hlt⟩
      · exact Or.inl ⟨i, Or.inl hi⟩
      · exact Or.inl ⟨i, Or.inr (hR _ _ hi)⟩
      · exact Or.inr (Or.inl ⟨hfg, fun j => hR _ _ (hall j)⟩)
      · exact Or.inr (Or.inr ⟨h, hfg, fun j => hR _ _ (hall j), Exists.intro k ⟨hk, hR _ _ hlt⟩⟩)
  -- The least relation closed under the clauses.
  let lpo : L.Term α → L.Term α → Prop := fun s t => ∀ R, (∀ a b, F R a b → R a b) → R s t
  have back : ∀ a b, F lpo a b → lpo a b := fun a b hab R hR =>
    hR a b (mono (fun _ _ h => h R hR) a b hab)
  exact ⟨lpo, fun s t => ⟨fun h => h (F lpo) (fun a b hab => mono back a b hab), back s t⟩⟩

/-- **Variable condition for the lexicographic path ordering.** Let $\succ_{\mathrm{lpo}}$ be the
lexicographic path ordering on the terms over a finite signature with countably infinite variables,
induced by a precedence $\succ$, a strict partial order on the function symbols. For all terms $s$
and $t$, if $s \succ_{\mathrm{lpo}} t$, then every variable of $t$ occurs in $s$:
$\mathrm{var}(s) \supseteq \mathrm{var}(t)$, where $\mathrm{var}(u)$ is the set of variables of a
term $u$.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf, §4.5, Lemma 4.28, p. 119 (not read;
unverified). -/
theorem lexicographicPathOrdering_varFinset_subset {L : Language.{u, v}} {α : Type u'}
    [DecidableEq α] [Countable α] [Infinite α] [Finite (Σ n, L.Functions n)]
    [Finite (Σ n, L.Relations n)] [PartialOrder (Σ n, L.Functions n)] {s t : L.Term α}
    (h : (lexicographicPathOrdering L α).lpo s t) : t.varFinset ⊆ s.varFinset := by
  induction s generalizing t with
  | var x =>
    -- No term is below a variable.
    rcases ((lexicographicPathOrdering L α).spec _ _).1 h with
      ⟨y, rfl, hy, hne⟩ | ⟨m, n, f, sargs, g, targs, hs, -, -⟩
    · simp only [Term.varFinset, Finset.mem_singleton] at hy
      exact absurd (hy ▸ rfl) hne
    · cases hs
  | func f sargs ihs =>
    induction t with
    | var y =>
      rcases ((lexicographicPathOrdering L α).spec _ _).1 h with
        ⟨z, hz, hzs, -⟩ | ⟨m, n, f', sargs', g, targs, -, ht, -⟩
      · cases hz
        simpa using hzs
      · cases ht
    | func g targs iht =>
      rcases ((lexicographicPathOrdering L α).spec _ _).1 h with
        ⟨z, hz, -, -⟩ | ⟨m, n, f', sargs', g', targs', hs, ht, hcl⟩
      · cases hz
      cases hs
      cases ht
      -- Every variable of a term occurs in each application that has the term as an argument.
      have hsub : ∀ i, (sargs i).varFinset ⊆ (Term.func f sargs).varFinset := fun i x hx => by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hx⟩
      -- When `s` is above every argument of `t`, the variables of `t` occur in `s`.
      have hargs : (∀ j, (lexicographicPathOrdering L α).lpo (Term.func f sargs) (targs j)) →
          (Term.func g targs).varFinset ⊆ (Term.func f sargs).varFinset := fun hall x hx => by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
        obtain ⟨j, hj⟩ := hx
        exact iht j (hall j) hj
      rcases hcl with ⟨i, hi | hi⟩ | ⟨-, hall⟩ | ⟨-, -, hall, -⟩
      · exact hi ▸ hsub i
      · exact (ihs i hi).trans (hsub i)
      · exact hargs hall
      · exact hargs hall

end MathlibExt.Logic.LexicographicPathOrderingWanted
