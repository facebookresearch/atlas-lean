# Multiple HNN extensions of free groups with Dehn function n² log n and undecidable conjugacy problem

There are finitely presented multiple HNN extensions of free groups with Dehn function $n^2 \log n$ and undecidable conjugacy problem; $n^2 \log n$ is the smallest such Dehn function, in the sense that a Dehn function $d(n)$ with $d(n)/(n^2 \log n) \to 0$ constructively forces decidable conjugacy.

A multiple HNN extension of a free group $F$ is a group $\langle F, t_1, \dots, t_k \mid t_i^{-1} u t_i = \phi_i(u)\ (u \in U_i,\ 1 \le i \le k) \rangle$ for finitely generated subgroups $U_i, V_i$ of $F$ and isomorphisms $\phi_i\colon U_i \to V_i$. Then (Theorem 1.1 of the source):

1. there exist finitely presented multiple HNN extensions of free groups with Dehn function $n^2 \log n$, and some of them have undecidable conjugacy problem;
2. conversely, if $d(n)$ is the Dehn function of a multiple HNN extension of a free group and the constructive limit of $d(n) / (n^2 \log n)$ as $n \to \infty$ is $0$ (the usual limit, with $N$ depending recursively on $\varepsilon$; Definition 2.1 and Remark 1.2), then the group has decidable conjugacy problem.

These were the first groups with Dehn function $n^2 \log n$.

## Depends on


- [Group](../../../group-basics/group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [HNN extension of a group](../../../free-groups/free-products/hnn-extension.md)
- [Dehn function of a group presentation](../../../free-groups/automorphisms-of-free-groups/dehn-functions-of-automorphism-groups-of-free-gr/dehn-function.md)

## Proof depends on


- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Bipartite chord diagram](bipartite-chord-diagram.md)
- [Closeness of chords in a bipartite chord diagram](close-chords.md)
- [The group presentation of an S-machine](s-machine-group-presentation.md)

## Expansion

For the Dehn-function upper bound, the medians of maximal rule-letter and state-letter bands in reduced van Kampen diagrams must be shown to form bipartite chord diagrams. The argument then needs the weighted definition of dispersion, its quadratic bound (Lemma 5.3), and the deletion estimates, including the estimate for a close chord (Lemma 5.7). The deletion estimates enter the perimeter-and-dispersion area bound of Lemma 6.2. Combining that area bound with the quadratic dispersion bound gives the upper bound of order $n^2\log n$ in Lemma 6.3. The matching lower bound, up to Dehn-function equivalence, uses the computation trapezia and the minimality of the diagrams obtained by gluing copies side by side (Lemma 7.1).

For the construction and undecidability argument, the presentation must be identified as a multiple HNN extension of a free group, and the slowed machine $S\circ Z$ and its acceptance behavior must be specified. The construction needs a nonrecursive accepted language and a stop word that begins in $Q_1$, ends in $Q_N$, and contains exactly one $Q_1$-letter. The computation-to-conjugacy and conjugacy-to-computation implications identify acceptance of encoded inputs with conjugacy to the fixed stop word (Lemmas 3.15 and 4.2). A decision procedure for that conjugacy class would decide the accepted language.

For the converse, Section 2 uses the area lower bound for minimal annular diagrams (Lemma 2.3) and the recursive rate of convergence in the constructive-limit hypothesis. The proof of Theorem 2.5 cuts along a suitably short path and uses the stable-letter bands and pinch analysis to justify minimality of the resulting repeated disc diagram. This lets the Dehn bound control the search for a conjugator.

## Sources

- A. Yu. Olshanskii and M. V. Sapir, "Groups with small Dehn functions and bipartite chord diagrams", Geometric and Functional Analysis 16 (2006), no. 6, 1324–1376, https://doi.org/10.1007/s00039-006-0580-9; read in arXiv:math/0411174v3 (Theorem 1.1, Remark 1.2, Definition 2.1 and Lemma 3.15 of arXiv:math/0411174v3).
