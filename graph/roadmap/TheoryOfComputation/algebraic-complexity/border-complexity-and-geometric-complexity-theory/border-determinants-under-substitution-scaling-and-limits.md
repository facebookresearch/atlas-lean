# Border determinants under substitution, scaling and limits

Let $\sigma$ and $\tau$ be finite sets of variables and $n$ a natural number, with [border and exact determinants of a given size](border-and-exact-determinants-of-a-given-size.md) and affine substitutions as defined there.

1. If $p\in\mathbb C[X_v : v\in\sigma]$ has a size-$n$ border determinant, then every affine substitution of $p$ into variables indexed by $\tau$ has a size-$n$ border determinant, and so does $c\,p$ for every $c\in\mathbb C$.
2. If the polynomials $P_j\in\mathbb C[X_v : v\in\sigma]$, $j\in\mathbb N$, all have size-$n$ border determinants and converge to $p$ coefficient by coefficient, then $p$ has a size-$n$ border determinant.
3. A size-$n$ exact determinant is a size-$n$ border determinant.

## Depends on

- [Border and exact determinants of a given size](border-and-exact-determinants-of-a-given-size.md)

## Proof outline

An affine substitution maps the determinant of an $n\times n$ affine pencil to the determinant of another $n\times n$ affine pencil, and it acts linearly on the coefficients of polynomials of degree at most $n$, which contain all such determinants; so it preserves coefficientwise convergence. Multiplying the first row of each pencil by $c$ multiplies its determinant by $c$. For limits, the coefficient vectors of size-$n$ border determinants are the closure of the coefficient vectors of determinants of $n\times n$ pencils in the countable product $\mathbb C^{\text{monomials}}$, which is metrizable, so a limit of points of this closure lies in it and is the limit of a single sequence of determinants. An exact determinant is the limit of the constant sequence.

## Sources

- OpenAI, complete Lean proofs [`HasBorderDeterminant.affineSubstitution`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/Model.lean#L292-L305), [`HasBorderDeterminant.smul` and `HasBorderDeterminant.affineSubstitution_smul`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/Model.lean#L344-L361), [`HasBorderDeterminant.coefficientwise_limit`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/BorderClosure.lean#L11-L49) and [`HasExactDeterminant.hasBorderDeterminant`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Algebra/Determinantal/Model.lean#L143-L150), part of the proof of `smooth_initial_form_lower_bound`, which the repository's [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.json) names as the solution of its [challenge statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SmoothInitialForm.lean#L35-L53), permitting only the axioms `propext`, `Quot.sound` and `Classical.choice`.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
