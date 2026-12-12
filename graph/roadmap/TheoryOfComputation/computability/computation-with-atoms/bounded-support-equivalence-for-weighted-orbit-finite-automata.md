# Bounded-support equivalence for weighted orbit-finite automata reduces to the finite case

Let the atoms be the equality atoms $(\mathbb{N},=)$ or the ordered rational atoms $(\mathbb{Q},<)$, and let $K$ be a field. Let $\mathcal A_1$ and $\mathcal A_2$ be equivariant, non-guessing weighted orbit-finite automata over $K$ with the same orbit-finite input alphabet. Fix an integer $\ell\geq 1$ and a set $B$ of $\ell$ atoms. Restrict each automaton to the states and input letters supported by $B$, with the inherited initial, transition and final weights. These restrictions are finite weighted automata, and they are equivalent exactly when $\mathcal A_1$ and $\mathcal A_2$ have equal outputs on every word that admits a support of at most $\ell$ atoms.

Indeed, equivariance moves the support of any such word into $B$. The non-guessing condition makes the nonzero successors of a $B$-supported state under a $B$-supported letter a finite set invariant under automorphisms fixing $B$; for equality and ordered rational atoms, every member of that finite invariant set is itself supported by $B$. Thus all nonzero runs on the restricted alphabet remain in the finite set of $B$-supported states. The converse follows because every word over the restricted alphabet is supported by $B$.

## Depends on

- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)

## Proof depends on

- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)

## Sources

- Mikołaj Bojańczyk, Joanna Fijalkow, Bartek Klin and Joshua Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §5, Lemma 5.2 and its proof, pp. 21–22 of the article PDF.
