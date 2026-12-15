# Soare's automorphism theorem for maximal sets

Any two maximal computably enumerable sets are automorphic: some automorphism of the lattice of c.e. sets under inclusion carries one onto the other.

**Theorem (Soare, 1974).** Let $\mathcal{E}$ be the lattice of c.e. subsets of $\mathbb{N}$ ordered by inclusion. If $M_1$ and $M_2$ are maximal sets (coinfinite c.e. sets all of whose c.e. supersets are finite variants of themselves or cofinite), then there is a lattice automorphism $\Phi$ of $\mathcal{E}$ with $\Phi(M_1) = M_2$.

## Expansion

It suffices to build an automorphism of $\mathcal{E}^*$, the quotient of $\mathcal{E}$ by finite differences, and lift it. Soare's automorphism machinery constructs, by a $\Delta^0_3$ (infinite-injury) argument, uniformly c.e. sequences $(\widehat{U}_n)$ and $(\widehat{V}_n)$ that copy the c.e. sets $W_n$ in the complement of $M_1$ to sets in the complement of $M_2$ and back, preserving inclusion and the $e$-state of elements; the extension theorem then shows that the map $W_n \mapsto \widehat{U}_n$ on the complement extends to an automorphism. Maximality of both sets gives that their complements have the same (trivial) lattice of c.e. supersets modulo finite.

Key unstated prerequisites needed before this node is ready for formalization:

- The lattice $\mathcal{E}$ and its quotient $\mathcal{E}^*$ modulo finite sets
- Maximal sets and their $e$-states
- Soare's extension theorem for automorphisms of $\mathcal{E}^*$

## Depends on

- [Simple set](../productive-creative-simple-and-immune-sets/simple.md)
- [Σ₁ is the class of recursively enumerable predicates](../arithmetical-hierarchy/sigma-one-eq-re.md)

## Proof depends on

- [Simple set](../productive-creative-simple-and-immune-sets/simple.md)
- [Σ₁ is the class of recursively enumerable predicates](../arithmetical-hierarchy/sigma-one-eq-re.md)

## Sources

- R. I. Soare, "Automorphisms of the lattice of recursively enumerable sets. Part I: Maximal sets", *Annals of Mathematics* (2) 100 (1974), 80–120, [https://doi.org/10.2307/1970842](https://doi.org/10.2307/1970842) (main theorem).
