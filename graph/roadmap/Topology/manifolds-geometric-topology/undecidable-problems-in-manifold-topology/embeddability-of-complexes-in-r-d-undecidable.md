# Embeddability of d- and (d−1)-dimensional complexes in d-space is undecidable for d at least five

For every $d \ge 5$ there is no algorithm that decides whether a given finite simplicial complex of dimension at most $d - 1$ admits a piecewise-linear embedding in $\mathbb{R}^d$; hence the same holds for complexes of dimension at most $d$.

For integers $k \le d$, the problem $\mathrm{EMBED}_{k \to d}$ takes as input a finite simplicial complex $K$ of dimension at most $k$ and asks whether there is a piecewise-linear (PL) embedding of $|K|$ into $\mathbb{R}^d$.

**Theorem (Matoušek–Tancer–Wagner).** For every $d \ge 5$, the problem $\mathrm{EMBED}_{(d-1) \to d}$, and hence also $\mathrm{EMBED}_{d \to d}$, is algorithmically undecidable.

Conventions: the dimension $d$ is fixed and the complex is the input. In contrast, $\mathrm{EMBED}_{k \to 2}$ for $k = 1, 2$ and $\mathrm{EMBED}_{k \to 2k}$ for $k \ge 3$ are solvable in polynomial time, and the same paper shows that $\mathrm{EMBED}_{k \to d}$ is NP-hard for $d \ge 4$ and $d \ge k \ge (2d - 2)/3$. As a consequence of the theorem, for every computable function $f$ there are $(d-1)$-dimensional complexes with $n$ simplices that PL-embed in $\mathbb{R}^d$ but have no linearly embeddable subdivision with at most $f(n)$ simplices.

## Depends on


- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Piecewise-linear embedding into Euclidean space](pl-embedding-in-euclidean-space.md)

## Proof depends on


- [The n-sphere is algorithmically unrecognizable for n at least five](sphere-recognition-is-undecidable.md)
- [Skeleton of a finite simplicial complex](simplicial-complex-skeleton.md)
- [Paths avoiding a top simplex can be rerouted through the skeleton](skeleton-minus-simplex-boundary-connected.md)
- [The codimension-one skeleton of a PL sphere embeds in Euclidean space](pl-sphere-skeleton-embeds.md)
- [Simply connected space](../../algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Simply Connected Space sphere of three le finrank](../../algebraic-topology/simply-connected-spaces/simply-connected-space-sphere-of-three-l.md)
- [Simple connectivity is invariant under homotopy equivalence](../../algebraic-topology/homotopy-theory/simply-connected-spaces/simple-connectivity-under-homotopy-equivalence.md)

## Expansion

The reduction needs the promise-family form of Novikov’s theorem, not just undecidability of sphere recognition. For fixed $d\ge 5$, Theorem 3.1 gives a sequence of finite complexes $\Sigma_i$ computable from $i\in\mathbb{N}$. Every $\Sigma_i$ is a homology $d$-sphere and is either a PL $d$-sphere or has nontrivial fundamental group. No algorithm given $\Sigma_i$ can always distinguish these cases. This exact form, whose proof is cited to Nabutovsky’s appendix, is a separate prerequisite.

Taking the $(d-1)$-skeleton $K_i$ of $\Sigma_i$ is a computable operation on the finite face list. Lemma 3.3(i) gives a PL embedding of $K_i$ in $\mathbb{R}^d$ in the PL-sphere case. The converse in Lemma 3.3(ii) remains a separate step: a PL embedding of the skeleton of a homology $d$-sphere forces the sphere’s realization to be homeomorphic to $S^d$.

For the converse, Lemma 3.2 needs the Lefschetz-duality step cited there to Munkres, Theorem 70.2. It identifies the degree-zero cohomology of the complement of the closed simplex $|\sigma|$ in $|\Sigma|$ with the degree-$d$ relative homology of the pair $(|\Sigma|,|\sigma|)$ over $\mathbb{Z}/2\mathbb{Z}$. The exact sequence of the pair then gives path connectivity of that complement. The linked rerouting claim takes paths in this complement and moves them into the skeleton by routing through $\partial|\tau|\setminus|\sigma|$ for each other $d$-simplex $\tau$. Weak PL Schoenflies gives two complementary components of the embedded simplex boundary in $S^d$, with closures homeomorphic to closed $d$-balls. Connectivity puts the rest of the skeleton on one side, permitting a filling on the other. The fillings must assemble into a topological embedding into $S^d$, and Alexander duality is used to show that this embedding is surjective.

With both directions, an embeddability algorithm would distinguish Novikov’s two cases, since a complex with nontrivial fundamental group cannot be homeomorphic to $S^d$. An algorithm for inputs of dimension at most $d$ would also decide the problem on inputs of dimension at most $d-1$.

## Sources

- Jiří Matoušek, Martin Tancer and Uli Wagner, *Hardness of embedding simplicial complexes in $\mathbb{R}^d$*, J. Eur. Math. Soc. (JEMS) 13 (2011), no. 2, 259–295, https://doi.org/10.4171/JEMS/252, read in the copy arXiv:0807.0336v2: the statement is Theorem 1.1 there, the consequence on subdivisions is the corollary after it, and the proof is in Section 3 ("Undecidability: Proof of Theorem 1.1"), combining Novikov's theorem as quoted there (Theorem 3.1) with Lemma 3.3, which relates embeddings of the skeleton to sphere recognition, and Lemma 3.2.
- Alexander Nabutovsky, *Einstein structures: existence versus uniqueness*, Geom. Funct. Anal. 5 (1995), no. 1, 76–91, https://doi.org/10.1007/BF01928216, whose appendix gives the detailed proof of Novikov's theorem cited by Matoušek, Tancer and Wagner; cited beside the copies read above.
