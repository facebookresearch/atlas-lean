# Condition

The structural hypothesis assigned to a scheme. Write `z ∈ x · y` for `R x y z`, `N` for
the normal set, and take unions to extend products to sets. In the following conditions all
point variables are universally quantified:

* No extra condition (`True`) for identity, either conjunction projection, conjunction of
  consequents, either disjunction injection, disjunction of antecedents, or distributivity.
* Hypothetical syllogism: `x · y ⊆ x · (x · y)`.
* Prefixing: `(x · y) · z ⊆ x · (y · z)`.
* Suffixing: `(x · y) · z ⊆ y · (x · z)`.
* Pseudo-modus ponens: `x ∈ x · x`.
* Contraction: `x · y ⊆ (x · y) · y`.
* E elimination: `x ∈ x · N`.
* E meet: both the suffixing condition and `x ∈ x · N`.
* Assertion: `x · y ⊆ y · x`.
