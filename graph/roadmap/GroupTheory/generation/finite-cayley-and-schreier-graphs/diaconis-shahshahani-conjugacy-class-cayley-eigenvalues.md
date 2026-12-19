# Eigenvalues of conjugacy-class Cayley graphs via irreducible characters

If $S \subseteq G \setminus \{1\}$ is a nonempty symmetric union of conjugacy classes of a finite group $G$, then the adjacency eigenvalues of $\mathrm{Cay}(G, S)$ are $\lambda_\rho = \frac{1}{\dim \rho} \sum_{s \in S} \chi_\rho(s)$ as $\rho$ ranges over irreducible complex representations, with multiplicity $(\dim \rho)^2$.

Let $G$ be a finite group and let $S \subseteq G \setminus \{1\}$ be a nonempty symmetric subset ($S = S^{-1}$) that is invariant under conjugation ($g S g^{-1} = S$ for all $g \in G$), i.e., a union of conjugacy classes of $G$. Let $\widehat{G}$ denote a complete set of pairwise non-isomorphic finite-dimensional irreducible complex representations of $G$, where each $\rho \in \widehat{G}$ has dimension $d_\rho = \dim_{\mathbb{C}} \rho \ge 1$ and character $\chi_\rho$.

Then the adjacency matrix $A$ of $\mathrm{Cay}(G, S)$ is real symmetric and diagonalizable, and its multiset of $|G|$ eigenvalues is obtained by taking, for each $\rho \in \widehat{G}$, the real scalar

$$\lambda_\rho = \frac{1}{d_\rho} \sum_{s \in S} \chi_\rho(s) = \sum_{C \subseteq S} \frac{|C|}{d_\rho} \chi_\rho(g_C)$$

with multiplicity $d_\rho^2$ (where the second sum runs over the conjugacy classes $C$ partitioning $S$ with arbitrary representatives $g_C \in C$, and total multiplicity of any value $\lambda$ is $\sum_{\rho \in \widehat{G} : \lambda_\rho = \lambda} d_\rho^2$). In particular, if $S = C$ is a single symmetric conjugacy class with representative $c \in C$, then $\lambda_\rho = |C|\,\chi_\rho(c)/d_\rho$.

## Depends on

- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/cayley-graphs-and-digraphs/directed-cayley-graph.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)

## Proof depends on

- [Cayley digraph](../../../GraphTheory/algebraic-graph-theory/part-01/cayley-graphs-and-digraphs/directed-cayley-graph.md)
- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)
- [Fourier transform of a class function at an irreducible representation](../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/fourier-eq-smul-one-of-is-class-function.md)
- [Sum of squares of the Wedderburn block sizes](../../../RepresentationTheory/finite-group-representations/characters-of-representations/wedderburn-sum-sq-eq-card.md)
- [Character of the regular representation](../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/sum-finrank-mul-character.md)

## Remarks

The theorem does not require $S$ to generate $G$; when $\langle S \rangle \subsetneq G$, the top eigenvalue $|S|$ occurs with multiplicity equal to the index $[G : \langle S \rangle]$. When $S$ consists of involutions, all character values $\chi_\rho(s)$ are integers and the spectrum is integral, as recorded at [Cayley graphs on normal sets of involutions are integral](../../../GraphTheory/algebraic-graph-theory/part-01/integral-cayley-graphs/has-integral-spectrum-adj-matrix-mul-cay.md).

## Sources

- L. Babai, *Spectra of Cayley graphs*, J. Combin. Theory Ser. B 27(2) (1979), 180–189, Section 3, [DOI: 10.1016/0095-8956(79)90079-0](https://doi.org/10.1016/0095-8956(79)90079-0).
- P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*, Z. Wahrsch. Verw. Gebiete 57(2) (1981), 159–179, Lemma 5, [DOI: 10.1007/bf00535487](https://doi.org/10.1007/bf00535487).
- T. Ceccherini-Silberstein, F. Scarabotti, and F. Tolli, *Harmonic Analysis on Finite Groups*, Cambridge University Press (2008), Section 3.12, [DOI: 10.1017/cbo9780511619823](https://doi.org/10.1017/cbo9780511619823).
