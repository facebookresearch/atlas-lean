/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Henkin quantifiers
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.HenkinQuantifiers

/-!
# Henkin quantifiers express finiteness

A Henkin (branching) quantifier is a prefix of universal and existential variables ordered only
partially: each existential variable depends on a chosen set of universal ones. The prefixes `H n`
and `E n`, the formulas of first-order logic extended by a set of such quantifiers and their
semantics are those of `CSLibExt.Logics.FirstOrder.HenkinQuantifiers`.

This module writes down the sentences over the empty vocabulary with the single quantifier `H 2`
that say that the universe is infinite, respectively finite. The wanted theorem states the
dependency semantics of `H n` and `E n` and that the second sentence expresses finiteness of the
universe, which no first-order sentence expresses.

In a formula with `n` bound variables in scope these are numbered `0, …, n - 1`. Applying a prefix
with `a` universal and `b` existential variables to a formula with `n + a + b` variables in scope
binds the variables `n, …, n + a - 1` universally and the next `b` variables existentially.

## References

* K. Zdanowski, *One Henkin quantifier in the empty vocabulary suffices for undecidability*,
  Fundamenta Informaticae 164(4):375–386, 2019, doi:10.3233/FI-2019-1774; arXiv:1612.07154v1,
  Section 2.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Logic.HenkinQuantifiersWanted

open FirstOrder FirstOrder.Language Cslib.Logic.Henkin

universe u v w z

/-- **The infinity sentence of $L_\emptyset(\mathsf{H}_2)$.** The sentence
$$
\exists t\; \mathsf{H}_2\, x_1 y_1 x_2 y_2\,
\bigl((x_1 = x_2 \leftrightarrow y_1 = y_2) \wedge \neg\, y_1 = t\bigr)
$$
of the empty vocabulary with the single Henkin quantifier $\mathsf{H}_2$, where $y_1$ depends
only on $x_1$ and $y_2$ only on $x_2$. Inside the quantifier the variables in scope are
`0 = t`, `1 = x₁`, `2 = x₂` (universal), `3 = y₁`, `4 = y₂` (existential). It says that there
is an injective function $f$ on the universe ($f_1 = f_2 = f$) and an element $t$ outside its
range, i.e. that the universe is infinite. -/
def infinitySentence : Sentence Language.empty {⟨2, 2, Prefix.H 2⟩} :=
  .imp
    (.all <| .imp
      (.branch (n := 1) (Prefix.H 2) (Set.mem_singleton _)
        (.ordinary <|
          ((Term.bdEqual (&1) (&2)).iff (Term.bdEqual (&3) (&4))) ⊓ ∼(Term.bdEqual (&3) (&0))))
      .falsum)
    .falsum

/-- **The finiteness sentence of $L_\emptyset(\mathsf{H}_2)$.** The negation
$$
\neg\, \exists t\; \mathsf{H}_2\, x_1 y_1 x_2 y_2\,
\bigl((x_1 = x_2 \leftrightarrow y_1 = y_2) \wedge \neg\, y_1 = t\bigr)
$$
of `infinitySentence`. -/
def finitenessSentence : Sentence Language.empty {⟨2, 2, Prefix.H 2⟩} :=
  .imp infinitySentence .falsum

/-- **Henkin quantifiers express finiteness.** A *Henkin quantifier* $Q = (A, E, D)$ has
disjoint finite sets $A$, $E$ of universal and existential variables and a dependency relation
$D \subseteq A \times E$ (`Cslib.Logic.Henkin.Prefix`), and
$M \models Q\,\varphi(\bar{x}, \bar{y})$ iff there are functions $f_1, \dots, f_k$ on $M$ with
$M \models \forall \bar{x}\, \varphi(\bar{x}, f_1(\bar{x}_1), \dots, f_k(\bar{x}_k))$, where
$\bar{x}_i$ lists the universal variables on which $y_i$ depends
(`Cslib.Logic.Henkin.Formula.Realize`). Then:

1. for the quantifier $\mathsf{H}_n$, in which $y_i$ depends only on $x_i$,
   $M \models \mathsf{H}_n\,\varphi$ iff there are $f_1, \dots, f_n : M \to M$ with
   $M \models \forall \bar{x}\, \varphi(\bar{x}, f_1(x_1), \dots, f_n(x_n))$;
2. for the quantifier $\mathsf{E}_n$, in which each $y_i$ depends only on $x_1$ and each $z_i$
   only on $x_2$, $M \models \mathsf{E}_n\,\varphi$ iff there are
   $g_1, \dots, g_n, h_1, \dots, h_n : M \to M$ with
   $M \models \forall x_1 x_2\, \varphi(x_1, x_2, g_1(x_1), \dots, g_n(x_1), h_1(x_2), \dots,
   h_n(x_2))$;
3. adding the single Henkin quantifier $\mathsf{H}_2$ to first-order logic expresses finiteness
   of the universe: the sentence
   $\neg \exists t\, \mathsf{H}_2 x_1 y_1 x_2 y_2 ((x_1 = x_2 \leftrightarrow y_1 = y_2) \wedge
   y_1 \ne t)$ of $L_\emptyset(\mathsf{H}_2)$ (`finitenessSentence`) holds in a nonempty
   universe $M$ iff $M$ is finite;
4. first-order logic cannot express finiteness: for no vocabulary $\sigma$ is there a
   first-order $\sigma$-sentence true in exactly the finite nonempty $\sigma$-structures.

Source: K. Zdanowski, *One Henkin quantifier in the empty vocabulary suffices for
undecidability*, Fundamenta Informaticae 164(4):375–386, 2019, doi:10.3233/FI-2019-1774;
arXiv:1612.07154v1, Section 2. -/
public theorem_wanted henkinQuantifiersExpressFiniteness :
    (∀ {σ : Language.{u, v}} {allowed : Set Quantifier} {α : Type w} (n : ℕ)
        (hQ : (⟨n, n, Prefix.H n⟩ : Quantifier) ∈ allowed) {k : ℕ}
        (φ : Formula σ allowed α (k + n + n)) {M : Type z} [σ.Structure M] (free : α → M)
        (v : Fin k → M),
        (Formula.branch (Prefix.H n) hQ φ).Realize free v ↔
          ∃ f : Fin n → M → M, ∀ x : Fin n → M,
            φ.Realize free (Fin.append (Fin.append v x) fun i => f i (x i))) ∧
      (∀ {σ : Language.{u, v}} {allowed : Set Quantifier} {α : Type w} (n : ℕ)
        (hQ : (⟨2, n + n, Prefix.E n⟩ : Quantifier) ∈ allowed) {k : ℕ}
        (φ : Formula σ allowed α (k + 2 + (n + n))) {M : Type z} [σ.Structure M] (free : α → M)
        (v : Fin k → M),
        (Formula.branch (Prefix.E n) hQ φ).Realize free v ↔
          ∃ g h : Fin n → M → M, ∀ x₁ x₂ : M,
            φ.Realize free (Fin.append (Fin.append v ![x₁, x₂])
              (Fin.append (fun i => g i x₁) fun i => h i x₂))) ∧
      (∀ (M : Type z) [Nonempty M] [Language.empty.Structure M],
        finitenessSentence.Realize (Empty.elim : Empty → M) Fin.elim0 ↔ Finite M) ∧
      ∀ (σ : Language.{u, v}) (ψ : σ.Sentence),
        ¬ ∀ (M : Type (max u v)) [Nonempty M] [σ.Structure M], (M ⊨ ψ ↔ Finite M)

end MathlibExt.Logic.HenkinQuantifiersWanted
