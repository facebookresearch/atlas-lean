# The homeomorphism problem for closed manifolds of dimension at least four is undecidable

For every $n \ge 4$ there is no algorithm that decides, given two triangulated connected closed orientable $n$-manifolds, whether they are homeomorphic. This is Markov's theorem of 1958; it rests on the undecidability of the triviality problem for finitely presented groups.

Fix $n \ge 4$. The inputs are pairs $(K_1, K_2)$ of finite simplicial complexes whose realizations $|K_1|, |K_2|$ are connected closed orientable PL $n$-manifolds.

**Theorem (Markov).** For every $n \ge 4$ there is no algorithm that takes as input two connected closed orientable $n$-dimensional PL manifolds $K_1, K_2$, given by triangulations, and decides whether $|K_1|$ is homeomorphic to $|K_2|$.

Conventions: the theorem is about a fixed dimension, with both manifolds part of the input. The exposition read below states, as a consequence of geometrization, that the problem is solved for closed orientable manifolds of dimension at most $3$, and it gives detailed proofs that the same construction yields undecidability for PL homeomorphism, homotopy equivalence, and isomorphism of fundamental groups as well.

## Depends on

- [Algorithmic recognition problem for a manifold](recognition-problem-for-a-manifold.md)
- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Closed manifold, not required to be connected](../closed-topological-manifold.md)
- [R-orientation of a topological manifold](../../algebraic-topology/orientation-duality/homological-orientation.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Finite group presentation](finite-group-presentation.md)
- [Markov’s five-dimensional handle construction](markov-five-dimensional-handlebody.md)
- [The boundaries in Markov’s construction recover the presented group](markov-boundary-fundamental-group.md)
- [Markov’s boundary lemma in dimension four](markov-boundary-lemma-in-dimension-four.md)

## Expansion

The unrestricted triviality problem for finite group presentations is undecidable, as Poonen’s Corollary 6.3 deduces from the Adian–Rabin theorem. The linked presentation definition does not supply that undecidability result.

The linked handle construction describes the case $n=4$. For general $n\ge 4$, the reduction requires an effective construction of a PL $(n+1)$-manifold $W$ PL-embedded in $\mathbb R^{n+1}$: attach one 1-handle per generator, one 2-handle per relator along a circle reading that relator, and one further 2-handle per generator along a circle bounding a disk in the intermediate boundary. The last disks must be pairwise disjoint and their framings must extend across the disks. Verify that these null-homotopic attachments leave the presented group unchanged and that the boundary inclusion induces an isomorphism on fundamental groups. The linked fundamental-group result covers these conclusions for the five-dimensional construction.

The linked four-dimensional lemma gives the homeomorphism criterion in that dimension. The general PL criterion identifies $\partial W$ with $\#_l(S^2\times S^{n-2})$ exactly when the presented group is trivial. Its geometric steps are to show that the intermediate boundary is simply connected in the trivial-group case, promote the homotopy from the extra attaching circles to the circles dual to the 1-handles to an isotopy, cancel the corresponding handles, and use the ambient embedding to ensure that the remaining $l$ handles are untwisted. The converse uses the boundary fundamental group. These geometric steps are not separate linked results.

The reduction still needs an effective passage from the handle data to a finite triangulation of the connected closed orientable boundary, a computable triangulation of the comparison connected sum, and the argument that a decider on this pair would decide group triviality. The fixed-target strengthening also remains: Gordon’s Theorem 2.2 supplies an undecidable family with exactly 13 relators, and padding by redundant relators gives the assertion for every fixed $l\ge 13$. Using such a family in the effective construction makes $\#_l(S^2\times S^{n-2})$ a single unrecognizable manifold rather than a comparison manifold that varies with the input.

## Sources

- Bjorn Poonen, *Undecidable problems: a sampler*, in: Interpreting Gödel: Critical Essays (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, https://doi.org/10.1017/CBO9780511756306.015, read in the copy arXiv:1204.0299v2, where Section 7.1 ("The homeomorphism problem") states that for each $d \ge 4$ the homeomorphism problem for $d$-manifolds is undecidable, as proved by Markov.
- Alexander V. Chernavsky and Vladimir P. Leksine, *Unrecognizability of manifolds*, Ann. Pure Appl. Logic 141 (2006), no. 3, 325–335, https://doi.org/10.1016/j.apal.2005.12.011, a refereed account of Markov's theorem and its proof, cited beside the copies read here.
- Stefan Friedl, Tobias Hirsch and Marc Kegel, *The unsolvability of the homeomorphism problem*, expository note, read in the copy arXiv:2603.23630v1, whose numbering is used here: Theorem 1.1 states the result for PL homeomorphism and Theorem 1.2 covers homeomorphism and further equivalence relations, with Definition 2.2 and Lemma 2.6 in Section 2, the proof in Section 3 and Gordon's strengthening as Theorem 4.1 in Section 4; it attributes the theorem to Markov's 1958 work.
- Cameron McA. Gordon, *On the homeomorphism problem for 4-manifolds*, New Zealand J. Math. 52 (2022), 821–826, https://doi.org/10.53733/205, read in the author copy arXiv:2106.06006v1: Section 3, before Lemma 3.1, for the choice of attaching circles of the last two-handles.
- A. A. Markov, *The insolubility of the problem of homeomorphy* (in Russian), Dokl. Akad. Nauk SSSR 121 (1958), 218–220, the original announcement, cited beside the copies read above.
