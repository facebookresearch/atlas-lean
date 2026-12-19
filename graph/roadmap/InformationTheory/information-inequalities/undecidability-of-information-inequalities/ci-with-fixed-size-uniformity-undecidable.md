# Conditional independence with uniformity on 2, 3, 4 or 105 values is undecidable

No algorithm decides whether finitely many conditional independence statements can hold together with requirements that some of the variables be uniform on exactly $2$, $3$, $4$ or $105$ values.

Random variables are discrete (countably many values) with finite entropies, and entropies are in bits: a discrete random tuple with distribution $p$ has entropy $H = -\sum_x p(x) \log_2 p(x)$, which for a finitely supported $p$ is the [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md) of $p$. For jointly distributed such $X_1, \dots, X_n$ and $A \subseteq \{1, \dots, n\}$ write $X_A$ for the subtuple $(X_i)_{i \in A}$, and let

$$
I(X_A; X_B \mid X_C) = H(X_{A \cup C}) + H(X_{B \cup C}) - H(X_{A \cup B \cup C}) - H(X_C)
$$

be the conditional mutual information, with $H(X_\emptyset) = 0$; for finitely supported variables it is the [conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md), and $I(X_A; X_B \mid X_C) = 0$ says that $X_A$ and $X_B$ are [conditionally independent](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md) given $X_C$. The sets $A$, $B$, $C$ need not be disjoint. A variable is *uniform on exactly $a$ values* when its set of values of positive probability has $a$ elements, each of probability $1/a$.

**Theorem (Li).** It is undecidable, given $n$, sets $A_j, B_j, C_j \subseteq \{1, \dots, n\}$ for $j = 1, \dots, m$, and pairs $(i_t, a_t)$ with $i_t \in \{1, \dots, n\}$ and $a_t \in \{2, 3, 4, 105\}$ for $t = 1, \dots, s$, whether there are jointly distributed discrete random variables $X_1, \dots, X_n$ with finite entropies such that $I(X_{A_j}; X_{B_j} \mid X_{C_j}) = 0$ for all $j$ and $X_{i_t}$ is uniform on exactly $a_t$ values for all $t$.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Equal uniform support sizes can be tested by two triples](uniform-support-size-equality.md)

## Expansion

The source observes, at the start of the proof of Theorem 2 (Section V-A), that the proof of Theorem 1 (Section IV) uses only conditional independence constraints, functional dependences written as $I(X; X \mid Z) = 0$, and uniformity on exactly $a$ values for $a \in \{2, 3, 4, 105\}$; Theorem 1's reduction therefore gives this statement. The reduction starts from the undecidability of the periodic tiling problem for Wang tiles, whether a finite tile set tiles the plane periodically, equivalently some torus, credited by the source to Gurevich and Koryakov.

The construction of Section IV: uniformity is the condition that some triple containing the variable is pairwise independent with each member a function of the other two (Zhang and Yeung, equation (1)); two pairs of variables whose characteristic bipartite graphs are disjoint cycles, independent of each other, give a collection of tori (predicates CYCS and TORI, Section IV-A); colors are encoded by Boolean switch vectors through the predicates FLIP, SW and COL, which use uniformity on $2$, $3$ and $4$ values (Section IV-B, equation (3)); constraints on the colors of the vertices of an edge or face use the predicates of equations (4), (5) and (6), which use uniformity on $2$, $3$ and $105$ values (Section IV-C); these give oriented tori (equation (7)). Only the faces of types 11 and 22 serve as the grid, and faces of types 12 and 21 are ignored (Section IV-D); the final predicate requires each face of types 11 and 22 to carry a tile of the given set, read from the colors of its four vertices, and assigns no tile to the other faces (Section IV-E). For the two directions (Section IV-E), lift a component of sides $2b$ and $2c$ to a common square period $2l$, where $l = \operatorname{lcm}(b, c)$, before using the checkerboard map. Conversely, first replace any common period of the tiling by a multiple $a \ge 2$, and then use the two oppositely signed copies on $(\mathbb{Z}/2a)^2$. The multiple is needed for period one: a cycle in a simple bipartite graph cannot have length two. The same construction proves [affine entropic undecidability](affine-entropic-constraints-are-undecidable.md).

A good expansion links pages for the undecidability of the periodic tiling problem (Gurevich and Koryakov), for the colored-torus encoding of tile sets, and for the two directions of the reduction.

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), no. 12, 7685–7701, https://doi.org/10.1109/TIT.2022.3190800 (not read; unverified); arXiv:2104.05634v4, https://arxiv.org/abs/2104.05634v4: Section V-A, first paragraph of the proof of Theorem 2, p. 13, together with Theorem 1 and its proof in Section IV, pp. 5–12, and the notation of Section II, p. 3.
- Y. S. Gurevich and I. O. Koryakov, "Remarks on Berger's paper on the domino problem", Siberian Mathematical Journal 13 (1972), no. 2, 319–321, https://doi.org/10.1007/BF00971620 (not read; unverified): the undecidability of the periodic tiling problem, as cited in the introduction and Section IV-E of the first source.
