# The binary Post correspondence problem for torsion-free hyperbolic groups is undecidable

No algorithm decides, for a torsion-free hyperbolic group $\Gamma$ and two homomorphisms $g, h$ from the free group of rank two to $\Gamma$, whether some element outside $\ker g \cap \ker h$ is equalized by $g$ and $h$.

The binary Post correspondence problem for torsion-free hyperbolic groups is undecidable (Theorem 3.3 of the source): there is no algorithm that, given an instance $(\{a, b\}, \Gamma, g, h)$ with $\Gamma$ a torsion-free hyperbolic group given by a finite presentation and $g, h\colon F(a, b) \to \Gamma$ homomorphisms, decides whether $\mathrm{Eq}(g, h) / (\ker g \cap \ker h)$ is trivial.

Neither of the maps $g, h$ used in the proof is injective. By contrast, the classical binary Post correspondence problem for free monoids is decidable, the binary problem for free groups is open (at the time of the source), and the source proves the problem decidable for virtually nilpotent groups.

## Depends on

- [Post correspondence problem for a group](post-correspondence-problem-for-a-group.md)
- [Word-hyperbolic groups](../../../../Geometry/geometric-group-theory/hyperbolic-groups/is-hyperbolic.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Novikov–Boone theorem (unsolvability of the word problem)](../../word-problem-for-groups/novikov-unsolvable.md)
- [A two-generated torsion-free hyperbolic group with trivial abelianisation exists](two-generated-torsion-free-hyperbolic-perfect-group.md)

## Expansion

Take a two-generated torsion-free hyperbolic group $H$ with trivial abelianization and a torsion-free finitely presented group $Q$ with undecidable word problem, which the source takes from Collins and Miller (groups of cohomological dimension 2); the Novikov–Boone theorem alone does not give torsion-freeness. The Belegradek–Osin version of the Rips construction gives a torsion-free hyperbolic group $\Gamma$ with a normal subgroup $N$, a quotient of $H$ (so two-generated with trivial abelianization), and $\Gamma / N \cong Q$; membership in $N$ is undecidable. For $y \in \Gamma \setminus \{1\}$ let $g(a) = 1$, $g(b) = y$, and let $h(a), h(b)$ generate $N$. If $y \notin N$ then $\langle y \rangle \cap N = 1$, since $Q$ is torsion-free, and the quotient is trivial; if $y \in N$ then $y h(b)^{-1} \in [N, N]$ gives a word $U$ in the commutator subgroup of $F(a, b)$ with $Ub$ a solution. So deciding the instances decides membership in $N$.

- Define a [hyperbolic group](../../../../Geometry/geometric-group-theory/hyperbolic-groups/is-hyperbolic.md) to be non-elementary if it is neither finite nor virtually cyclic (used without proof in Ciobanu, Levine and Logan, 2023, arXiv:2211.12158v2, Section 2, paragraph "The verbal PCP", and Section 6, paragraph "Hyperbolic groups").
- Prove that the group $G$ of [the seed-group lemma](two-generated-torsion-free-hyperbolic-perfect-group.md) is non-elementary (not covered in Ciobanu, Levine and Logan, 2023, arXiv:2211.12158v2, proof of Theorem 3.3).
- Prove that for every finitely presented group $Q$ and non-elementary hyperbolic group $H$ there exists a short exact sequence $1 \to N \to \Gamma \to Q \to 1$ such that $\Gamma$ is hyperbolic and $N$ is a homomorphic image of $H$ (used without proof in Ciobanu, Levine and Logan, 2023, arXiv:2211.12158v2, Theorem 3.1, citing Belegradek and Osin, Rips construction and Kazhdan property (T), 2008).
- Prove that for every torsion-free non-elementary hyperbolic group $H$ and torsion-free finitely presented group $Q$, the group $\Gamma$ of that construction can be taken torsion-free (used without proof in Ciobanu, Levine and Logan, 2023, arXiv:2211.12158v2, proof of Theorem 3.3, citing Belegradek and Osin, Rips construction and Kazhdan property (T), 2008, Theorem 1.1.d).
- Prove that there exists a torsion-free finitely presented group $Q$ with undecidable word problem (used without proof in Ciobanu, Levine and Logan, 2023, arXiv:2211.12158v2, proof of Theorem 3.3, citing Collins and Miller, The word problem in groups of cohomological dimension 2, 1999).

## Sources

- L. Ciobanu, A. Levine and A. D. Logan, "Post's correspondence problem for hyperbolic and virtually nilpotent groups", Bulletin of the London Mathematical Society 56 (2024), no. 1, 159–175, https://doi.org/10.1112/blms.12921; read in arXiv:2211.12158v2 (Theorem 3.3 and its proof in Section 3 of arXiv:2211.12158v2).
