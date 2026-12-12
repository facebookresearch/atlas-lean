# Kakade–Kearns–Langford–Ortiz: correlated equilibria of graphical games as local Markov networks

A correlated equilibrium of a graphical game with positive neighbourhood marginals is payoff equivalent to a product of potentials on closed neighbourhoods; for tree graphical games all correlated equilibria, up to payoff equivalence, are described by a linear program over neighbourhood marginals, so a welfare-optimal one is computable in polynomial time.

**Theorem (Kakade, Kearns, Langford and Ortiz, 2003).** Let $(G, M)$ be a graphical game on players $1, \dots, n$: $G$ is an undirected graph, $N(i)$ denotes the closed neighbourhood of $i$ (player $i$ and its neighbours), each player has a finite action set, and player $i$'s payoff $M_i(\vec a^{\,i}) \in [0, 1]$ depends only on the joint action $\vec a^{\,i}$ of $N(i)$; the game is represented by the tables $M_i$, of total size $O(n 2^d)$ for binary actions and largest neighbourhood size $d$. Two distributions $P, Q$ over joint actions are *payoff equivalent* if every player has the same expected payoff under both, and *locally neighbourhood equivalent* if their marginals on every $N(i)$ coincide. A *local Markov network with graph $G$* is a distribution of the form

$$
Q(\vec a) = \frac{1}{Z} \prod_{i=1}^{n} \psi_i(\vec a^{\,i}), \qquad \psi_i \ge 0, \quad Z = \sum_{\vec a} \prod_{i} \psi_i(\vec a^{\,i}) > 0,
$$

with one potential per closed neighbourhood $N(i)$ (potentials may vanish). This is a Markov network on the graph $G'$ in which every $N(i)$ is made a clique, not in general on $G$ itself. Then:

1. (Lemma 3, positive case.) For every graph $G$ and every distribution $P$ over joint actions such that some strictly positive distribution has the same marginals on every $N(i)$ as $P$ (for instance, $P$ itself strictly positive), the maximum-entropy distribution $Q$ with the same neighbourhood marginals is a local Markov network with graph $G$ and positive potentials, and it is locally neighbourhood equivalent to $P$. (Positivity of every neighbourhood marginal alone does not provide such a positive joint distribution on a general graph; the positive feasible extension is what places the entropy maximizer in the interior.)
2. (Theorem 4, positive case.) Consequently, for every correlated equilibrium $P$ of $(G, M)$ whose neighbourhood marginals are those of some strictly positive distribution there is a correlated equilibrium $Q$ that is payoff equivalent to $P$ and is a local Markov network with graph $G$, described by $n$ potential tables of total size linear in the size of the game.
3. (Lemma 6, Theorems 7 and 8.) Suppose $G = (V, E)$ is a tree. Consider the linear program with a variable $P_i(\vec a^{\,i})$ for every player and every joint action of $N(i)$, the correlated-equilibrium constraints of each player written with these local marginals, nonnegativity and normalization of each $P_i$, and agreement of $P_i$ and $P_j$ on the joint actions of $N(i) \cap N(j)$. Every feasible solution is the family of neighbourhood marginals of the distribution $Q(\vec a) = \prod_{i \in V} P_i(\vec a^{\,i}) / \prod_{\{i,j\} \in E} P_i(\vec a^{\,ij})$, where $\vec a^{\,ij}$ is the joint action of $\{i, j\}$ and a factor with a zero denominator is read as $0$ (its numerator then vanishes too). This $Q$ is a correlated equilibrium and a local Markov network with graph $G$, and it is the unique distribution with these neighbourhood marginals that is Markov with respect to the junction tree of the clique graph described below; other distributions can have the same neighbourhood marginals (on the path $1 - 2 - 3 - 4$ with binary actions, the uniform distribution and the uniform distribution on profiles of even parity have the same marginals on every closed neighbourhood). Conversely every correlated equilibrium is payoff equivalent to such a $Q$, since its neighbourhood marginals are feasible for the program. Hence, for every linear objective in the variables $P_i$ (for instance the total expected payoff $\sum_i \sum_{\vec a^{\,i}} P_i(\vec a^{\,i}) M_i(\vec a^{\,i})$), linear programming computes an optimal correlated equilibrium of the tree graphical game in time polynomial in the size of its representation.

The paper states these results for binary actions and notes that the extension to finitely many actions per player is straightforward.

## Expansion

That local neighbourhood equivalence preserves expected payoffs and correlated equilibria is the elementary step already recorded in the linked pages: player $i$'s incentive constraints involve only the marginal on $N(i)$ (Lemmas 1, 2 and 5). The representation theorem then needs only Lemma 3. When some strictly positive distribution has the prescribed neighbourhood marginals, the maximum-entropy distribution with these marginals is strictly positive (an entropy maximizer over a convex set of distributions has maximal support in that set), and the Lagrange conditions of the entropy maximization give $\log Q(\vec a) = \sum_i \lambda_i(\vec a^{\,i}) + c$, a product of positive neighbourhood potentials.

For trees, the graph $G'$ obtained by making every closed neighbourhood a clique is chordal and each of its maximal cliques lies inside some $N(i)$, so by the junction-tree theorem for decomposable models any family of pairwise consistent neighbourhood marginals is realized by the displayed product–quotient formula, the unique realization that is Markov with respect to the junction tree (Lemma 6). The linear program therefore has $O(n 2^d)$ variables and constraints and its feasible set is, up to payoff equivalence, the set of all correlated equilibria (Theorem 7).

Key unstated prerequisites needed before this node is ready for formalization:

- Correlated equilibria of finite games and their linear incentive constraints, written in terms of neighbourhood marginals.
- Maximum-entropy distributions under linear marginal constraints and their factorization into neighbourhood potentials when the marginals are positive.
- The junction-tree (decomposable model) theorem: on a chordal graph, consistent marginals on the maximal cliques determine a unique joint distribution with the product–quotient form.
- Polynomial-time solvability of linear programs with rational data.

## Remarks

The source's claims beyond the statement above. The source states Lemma 3 without the positivity assumption: "For all graphs G, and for all joint distributions P over joint actions, there exists a distribution Q that is representable as a local Markov network with graph G such that Q ≡LN P with respect to G" (Lemma 3), with potentials taking values in $[0, \infty)$ (Definition 5), and Theorem 4 correspondingly for all correlated equilibria. For tree graphical games the statement above covers all correlated equilibria through item 3.

## Depends on

- [Graphical game](../nash-s-theorem/graphical-games/graphical-game.md)
- [Local neighbourhood equivalence of joint distributions](../nash-s-theorem/graphical-games/local-neighbourhood-equivalence-of-joint-distributions.md)
- [CE polytope and linear-programming computation](ce-polytope-and-linear-programming-computation.md)

## Proof depends on

- [Graphical game](../nash-s-theorem/graphical-games/graphical-game.md)
- [Local neighbourhood equivalence of joint distributions](../nash-s-theorem/graphical-games/local-neighbourhood-equivalence-of-joint-distributions.md)
- [CE polytope and linear-programming computation](ce-polytope-and-linear-programming-computation.md)
- [Local neighbourhood equivalence characterizes payoff equivalence in graphical games](../nash-s-theorem/graphical-games/local-neighbourhood-equivalence-characterizes-payoff-equivalence-in-graphical-ga.md)
- [Local neighbourhood equivalence preserves correlated equilibria](../nash-s-theorem/graphical-games/local-neighbourhood-equivalence-preserves-correlated-equilibria.md)

## Sources

- Sham Kakade, Michael Kearns, John Langford and Luis Ortiz, "Correlated equilibria in graphical games", *Proceedings of the 4th ACM Conference on Electronic Commerce (EC '03)*, 2003, 42–47, [https://doi.org/10.1145/779928.779934](https://doi.org/10.1145/779928.779934) (Section 2 for the model; Definitions 3–5; Lemmas 1–3 and Theorem 4; Lemmas 5 and 6; Theorems 7 and 8; the proof of Lemma 3 is in the appendix).
