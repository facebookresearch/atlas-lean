/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFree.Probabilistic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Cslib.MaxProductCKYWanted

open Cslib.Language

/-- The max-product CKY chart for a nonempty input and a normalized finite
PCFG in Chomsky normal form without empty productions. Indices are inclusive
and one-based: `x ⟨i - 1, _⟩` is the terminal at position `i`.

Singleton spans have the existing lexical `leafWeight`. Longer spans take
the maximum of `q (X → Y Z) * π i s Y * π (s + 1) j Z` over binary bodies
of `X` and `i ≤ s < j`, with an empty maximum equal to zero. The child
measures `s - i` and `j - (s + 1)` are strictly less than `j - i`, so the
chart is determined in increasing span length. Only scores are specified;
equal products need no tie-breaking or backpointers.

Source: Michael Collins, *Probabilistic Context-Free Grammars*, §§1.1,
3.2 and 3.4.1–3.4.2, equation (1) and Figure 6:
https://www.cs.columbia.edu/~mcollins/courses/nlp2011/notes/pcfgs.pdf. -/
public def_wanted max_product_cky_score (T : Type*) [Fintype T]
    [DecidableEq T] (g : ContextFreeGrammar T) [Fintype g.NT]
    [DecidableEq g.NT] (hcnf : IsChomskyNormalForm g)
    (hnoempty : ∀ r ∈ g.rules, r.output ≠ [])
    (q : ContextFreeRule T g.NT → ℝ) (hq : IsNormalized T g q)
    (n : ℕ) (hn : 0 < n) (x : Fin n → T) :
    {π : ℕ → ℕ → g.NT → ℝ //
      (∀ (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (X : g.NT),
        π i i X = leafWeight T g q X [x ⟨i - 1, by omega⟩]) ∧
      (∀ (i j : ℕ), 1 ≤ i → i < j → j ≤ n → ∀ X : g.NT,
        let candidates := (binRules T g X) ×ˢ (Finset.Ico i j)
        π i j X = if h : candidates.Nonempty then
          candidates.sup' h (fun p =>
            q ⟨X, [Symbol.nonterminal p.1.1, Symbol.nonterminal p.1.2]⟩ *
              π i p.2 p.1.1 * π (p.2 + 1) j p.1.2)
        else 0)}

end Cslib.MaxProductCKYWanted
