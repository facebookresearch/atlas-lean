# Basic Derives

B⁺ derivability (§2.1) is the least set of formulas containing every instance of identity,
both conjunction projections, conjunction of consequents, both disjunction injections,
disjunction of antecedents, and distributivity, and closed under these five rules:

* Modus ponens: from `a` and `a → b`, infer `b`.
* Adjunction: from `a` and `b`, infer `a ∧ b`.
* Hypothetical syllogism: from `a → b` and `b → c`, infer `a → c`.
* Prefixing: from `a → b`, infer `(c → a) → (c → b)` for any `c`.
* Suffixing: from `a → b`, infer `(b → c) → (a → c)` for any `c`.
