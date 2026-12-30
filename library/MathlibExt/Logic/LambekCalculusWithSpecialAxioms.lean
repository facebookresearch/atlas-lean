/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.LambekCalculusWithBuszkowskiRules

/-!
# The Lambek calculus with special non-logical axioms under Lambek's restriction

Derivability in the product-free Lambek calculus with Lambek's restriction to nonempty
antecedents, extended by Buszkowski's rules for a set of special non-logical axioms, and in its
right-division fragment. Types, special non-logical axioms and the predicate of using right
division alone are those of `MathlibExt.Logic.LambekCalculusWithBuszkowskiRules`.

## References

* [M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction,
  cut-elimination, and substitution in the presence of exponential
  modalities*][kanovich2019reconciling]
-/

@[expose] public section

namespace MathlibExt.Logic.LambekCalculusWithSpecialAxioms

open MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesWanted

/-- **The Lambek calculus with special non-logical axioms, under Lambek's restriction.** Types
are built from primitive types $p_k$, $k \in \mathbb{N}$ (`prim k`), by right division $B / A$
(`over B A`) and left division $A \backslash B$ (`under A B`); there is no product. A sequent
$\Gamma \to A$ has a finite sequence $\Gamma$ of types as antecedent and a type $A$ as
succedent; commas concatenate sequences. A special non-logical axiom is a sequent
$p_i, p_j \to p_k$ (`BuszkowskiRule.b1 i j k`) or $p_i / p_j \to p_k$
(`BuszkowskiRule.b2 i j k`). For a set $\mathcal A$ of special non-logical axioms (the argument
`𝒜`), `Derivable 𝒜 true Γ A` holds exactly when $\Gamma \to A$ is derivable in
$\mathbf{L} + \mathcal A$ from the axioms $A \to A$, one for each type $A$, by the following
rules, where $\Delta_1$ and $\Delta_2$ may be empty:

* $(\to \backslash)$: from $A, \Gamma \to B$ infer $\Gamma \to A \backslash B$, for a nonempty
  $\Gamma$;
* $(\to /)$: from $\Gamma, A \to B$ infer $\Gamma \to B / A$, for a nonempty $\Gamma$;
* $(\backslash \to)$: from $\Gamma \to A$ and $\Delta_1, B, \Delta_2 \to C$ infer
  $\Delta_1, \Gamma, A \backslash B, \Delta_2 \to C$;
* $(/ \to)$: from $\Gamma \to A$ and $\Delta_1, B, \Delta_2 \to C$ infer
  $\Delta_1, B / A, \Gamma, \Delta_2 \to C$;
* $(\mathrm{red}_1)$, for each axiom $p_i, p_j \to p_k$ in $\mathcal A$: from
  $\Gamma_1 \to p_i$ and $\Gamma_2 \to p_j$ infer $\Gamma_1, \Gamma_2 \to p_k$;
* $(\mathrm{red}_2)$, for each axiom $p_i / p_j \to p_k$ in $\mathcal A$: from
  $\Gamma, p_j \to p_i$ infer $\Gamma \to p_k$, for a nonempty $\Gamma$.

The nonemptiness conditions on $(\to \backslash)$, $(\to /)$ and $(\mathrm{red}_2)$ impose
Lambek's restriction to nonempty antecedents. Cut is not a rule. `Derivable 𝒜 false Γ A` holds
exactly when $\Gamma \to A$ is derivable in the right-division fragment
$\mathbf{L}_{/} + \mathcal A$, which has only the types built from primitive types by $/$, the
axioms $A \to A$ for these types, and all the rules above except $(\to \backslash)$ and
$(\backslash \to)$.

Source: [M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction,
cut-elimination, and substitution in the presence of exponential modalities* (§1.1, p. 2;
§1.3, p. 3; §8, pp. 16–17)][kanovich2019reconciling], published in J. Logic Comput. 30(1)
(2020), 239–256 (not read; unverified). -/
inductive Derivable (𝒜 : Set BuszkowskiRule) (allowUnder : Bool) :
    List Formula → Formula → Prop where
  /-- The axiom $A \to A$; in the right-division fragment only for types built by $/$ alone. -/
  | ax (A : Formula) : (allowUnder = false → OverOnly A) → Derivable 𝒜 allowUnder [A] A
  /-- The rule $(/ \to)$. -/
  | overL {Γ Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      Derivable 𝒜 allowUnder Γ A → Derivable 𝒜 allowUnder (Δ₁ ++ B :: Δ₂) C →
      Derivable 𝒜 allowUnder (Δ₁ ++ .over B A :: Γ ++ Δ₂) C
  /-- The rule $(\to /)$, for a nonempty antecedent $\Gamma$. -/
  | overR {Γ : List Formula} {A B : Formula} :
      Γ ≠ [] → Derivable 𝒜 allowUnder (Γ ++ [A]) B → Derivable 𝒜 allowUnder Γ (.over B A)
  /-- The rule $(\backslash \to)$, absent from the right-division fragment. -/
  | underL {Γ Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      allowUnder = true →
      Derivable 𝒜 allowUnder Γ A → Derivable 𝒜 allowUnder (Δ₁ ++ B :: Δ₂) C →
      Derivable 𝒜 allowUnder (Δ₁ ++ Γ ++ .under A B :: Δ₂) C
  /-- The rule $(\to \backslash)$, for a nonempty antecedent $\Gamma$, absent from the
  right-division fragment. -/
  | underR {Γ : List Formula} {A B : Formula} :
      allowUnder = true → Γ ≠ [] →
      Derivable 𝒜 allowUnder (A :: Γ) B → Derivable 𝒜 allowUnder Γ (.under A B)
  /-- Buszkowski's rule $(\mathrm{red}_1)$ for an axiom $p_i, p_j \to p_k$ of $\mathcal A$. -/
  | red₁ {Γ₁ Γ₂ : List Formula} {i j k : ℕ} :
      BuszkowskiRule.b1 i j k ∈ 𝒜 →
      Derivable 𝒜 allowUnder Γ₁ (.prim i) → Derivable 𝒜 allowUnder Γ₂ (.prim j) →
      Derivable 𝒜 allowUnder (Γ₁ ++ Γ₂) (.prim k)
  /-- Buszkowski's rule $(\mathrm{red}_2)$ for an axiom $p_i / p_j \to p_k$ of $\mathcal A$,
  for a nonempty antecedent $\Gamma$. -/
  | red₂ {Γ : List Formula} {i j k : ℕ} :
      BuszkowskiRule.b2 i j k ∈ 𝒜 → Γ ≠ [] →
      Derivable 𝒜 allowUnder (Γ ++ [.prim j]) (.prim i) → Derivable 𝒜 allowUnder Γ (.prim k)

end MathlibExt.Logic.LambekCalculusWithSpecialAxioms
