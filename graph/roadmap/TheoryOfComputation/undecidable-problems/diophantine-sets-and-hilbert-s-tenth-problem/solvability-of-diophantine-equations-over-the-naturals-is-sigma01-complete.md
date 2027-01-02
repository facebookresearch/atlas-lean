# Solvability of Diophantine equations over the natural numbers is Σ⁰₁-complete

For an integer $k \ge 1$, a Diophantine equation in $k$ unknowns is an equation $D(x_1, \ldots, x_k) = 0$ where $D$ is a polynomial with integer coefficients. It is satisfiable over $\mathbb N$ when $D(n_1, \ldots, n_k) = 0$ for some $n_1, \ldots, n_k \in \mathbb N$. Describe each such $D$, over all $k \ge 1$, by $k$ and the finite list of its monomials with their coefficients, and code these descriptions by natural numbers through a standard computable coding.

A set $B \subseteq \mathbb N$ many-one reduces to a set $A \subseteq \mathbb N$ when some total computable function $f$ satisfies $x \in B \iff f(x) \in A$ for every $x \in \mathbb N$. A set $A$ is $\Sigma^0_1$-complete when $A$ is in the [arithmetical class $\Sigma_1$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) and every set in $\Sigma_1$ many-one reduces to $A$.

Then the set of codes of Diophantine equations satisfiable over $\mathbb N$ is $\Sigma^0_1$-complete.

## Depends on

- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Polynomials with an arbitrary variable set](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](dprm-theorem.md)
- [Σ₁ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", *Logical Methods in Computer Science* 16(4), Article 2, 2020, doi:10.23638/LMCS-16(4:2)2020, proof of Lemma 3.1, p. 2:11 (stated there without proof, as a consequence of the Davis–Putnam–Robinson–Matiyasevich theorem).
