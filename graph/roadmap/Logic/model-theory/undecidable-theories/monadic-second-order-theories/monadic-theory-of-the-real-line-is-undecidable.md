# The monadic theory of the real line is undecidable under CH

Assuming the continuum hypothesis, the set of monadic second-order sentences true in the real line $(\mathbb{R}, <)$ is undecidable, and so is the monadic theory of the class of all linear orders.

**Theorem (Shelah).** Assume the continuum hypothesis. Then:

1. the [monadic theory](monadic-second-order-theory-of-linear-orders.md) of the real order $(\mathbb{R}, <)$, with set quantifiers ranging over all subsets of $\mathbb{R}$, is undecidable;
2. the monadic theory of order, that is, of the class of all linear orders, is undecidable.

The source states that the continuum hypothesis can be weakened to the hypothesis that $\mathbb{R}$ is not the union of fewer than $2^{\aleph_0}$ sets of the first category, a consequence of Martin's axiom. In the same section it proves (under the same hypothesis) that the monadic theory of the binary tree $(2^{\leq\omega}, \trianglelefteq, \prec)$ of finite and infinite $0$-$1$ sequences, with the initial-segment and lexicographic orders, is undecidable (Theorem 7.3). By Rabin's theorem, restricting the set quantifiers to closed or $F_\sigma$ sets gives a decidable theory.

## Depends on

- [Monadic second-order theory of linear orders](monadic-second-order-theory-of-linear-orders.md)
- [Continuum hypothesis](../../../../SetTheory/cardinal-arithmetic/continuum-hypothesis/continuum-hypothesis.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Tarski's undefinability theorem](../../../proof-theory/g-del-s-incompleteness-theorems/tarski-s-undefinability-theorem.md)
- [Baire category theorem for completely pseudometrizable spaces](../../../../Topology/general-topology/baire-category-theorem.md)

## Expansion

- Prove that the continuum hypothesis implies that $\mathbb R$ is not the union of fewer than $2^{\aleph_0}$ sets of the first category (stated without proof in Shelah, 2023, arXiv:2305.00968v1, Section 7, after Theorem 7.3, p. 31).
- Define a perfect set as a closed nowhere dense subset of $\mathbb R$ with no isolated points and at least two points (Shelah, 2023, arXiv:2305.00968v1, Section 7, notation before Lemma 7.4, p. 31).
- Define an inner point of a perfect set $P$ as a point $x \in P$ such that every interval $(x - \epsilon, x)$ and every interval $(x, x + \epsilon)$ with $\epsilon > 0$ meets $P$ (Shelah, 2023, arXiv:2305.00968v1, Section 7, notation before Lemma 7.4, p. 31).
- Define a set $D \subseteq \mathbb R$ to be dense in a perfect set $P$ when between any two inner points $x < y$ of $P$ there is an inner point of $P$ in $D$ (Shelah, 2023, arXiv:2305.00968v1, Section 7, notation before Lemma 7.4, p. 31).
- Prove that, assuming $\mathbb R$ is not the union of fewer than $2^{\aleph_0}$ sets of the first category, for countable dense sets $D_i$ $(i \in J)$ with union $D$ such that $|D \cap P| < 2^{\aleph_0}$ for every perfect $P$, there is $Q \subseteq \mathbb R \setminus D$ such that $|P \cap Q| < 2^{\aleph_0}$ whenever $P \cap D \subseteq D_i$ and $D_i$ is dense in $P$ for some $i$, and $P \cap Q \ne \varnothing$ whenever $D$ is dense in $P$ but for no interval $I$ of $P$ and no $i$ is $P \cap D \cap I \subseteq D_i$ (Shelah, 2023, arXiv:2305.00968v1, Lemma 7.4, pp. 31–32).
- Prove that, under the continuum hypothesis, there are a dense set $D \subseteq \mathbb R$ with $|D \cap P| < 2^{\aleph_0}$ for every perfect set $P$ and $2^{\aleph_0}$ pairwise disjoint countable dense subsets $D_i$ $(i \in J)$ of $D$ (Shelah, 2023, arXiv:2305.00968v1, Lemma 7.5, p. 32).
- Define, for a finite $U \subseteq J$, $D_U = \bigcup_{i \in U} D_i$, and for a set $S$ of $n$-element subsets of $J$, $Q_S$ as a set $Q \subseteq \mathbb R \setminus D$ satisfying the two conditions of the Lemma 7.4 step for the family of sets $D_U$ with $U \in S$ or $|U| = n - 1$ (Shelah, 2023, arXiv:2305.00968v1, Section 7, notation after Lemma 7.5, p. 32).
- Define $\varphi_n(X, D, Q, I^*)$ as the monadic formula saying that $X \subseteq D$ is dense in the interval $I^*$ and that for every interval $I \subseteq I^*$ and pairwise disjoint sets $Y_1, \dots, Y_{n+1}$ with each $Y_i \cap I \subseteq X$ dense in $I$, some perfect set disjoint from $Q$ has each $Y_i \cap I$ dense in it (Shelah, 2023, arXiv:2305.00968v1, Definition 7.6, p. 32).
- Prove that, for $D$ and the $D_i$ as in Lemma 7.5, $(\mathbb R, <) \models \varphi_n[X, D, Q_S, I^*]$ if and only if $X \subseteq D$ is dense in $I^*$ and every interval $I \subseteq I^*$ has a subinterval $I_1$ with $X \cap I_1 \subseteq D_U$ for some $U \in S$ or some $U$ of size $n - 1$ (Shelah, 2023, arXiv:2305.00968v1, Lemma 7.7 and its proof, pp. 33–34).
- Define $\psi_n(X, D, Q, I^*)$ as the monadic formula saying that $\varphi_n(X, D, Q, I^*)$ holds and that for every interval $I_1 \subseteq I^*$ and every $Y$ disjoint from $X$ and dense in $I_1$, $\varphi_n(X \cup Y, D, Q, I_1)$ fails (Shelah, 2023, arXiv:2305.00968v1, Definition 7.8, p. 34).
- Prove that, in the same setting, if $(\mathbb R, <) \models \psi_n[X, D, Q_S, I^*]$ then $X \subseteq D$ is dense in $I^*$ and every interval $I \subseteq I^*$ has a subinterval $I_1$ with $X \cap I_1 = D_U \cap I_1$ for some $U \in S$, or some $U$ of size $n - 1$ with $U \cup \{i\} \notin S$ for every $i \in J$ (Shelah, 2023, arXiv:2305.00968v1, Lemma 7.9 and its proof, p. 34).
- Prove that, in the same setting, if $X \subseteq D$ is dense in $I^*$ and every interval $I \subseteq I^*$ has a subinterval $I_1$ with $X \cap I_1 = D_U \cap I_1$ for some $U \in S$, or some $U$ of size $n - 1$ with $U \cup \{i\} \notin S$ for every $i \in J$, then $(\mathbb R, <) \models \psi_n[X, D, Q_S, I^*]$ (stated without proof in Shelah, 2023, arXiv:2305.00968v1, proof of Lemma 7.9, p. 34).
- Define $\chi_1(D, Q, I^*)$ as the monadic formula saying that $D$ is dense in the interval $I^*$ and that whenever $X, Y$ are dense in an interval $I \subseteq I^*$ with $\psi_1[X, D, Q, I]$ and $\psi_1[Y, D, Q, I]$, some subinterval $I_1 \subseteq I$ has $X \cap Y \cap I = \varnothing$ or $X \cap I_1 = Y \cap I_1$ (Shelah, 2023, arXiv:2305.00968v1, Definition 7.10, p. 35).
- Prove that, for $D$ and the $D_i$ as in Lemma 7.5, $(\mathbb R, <) \models \chi_1[D, Q_J, I^*]$ for every interval $I^*$ (Shelah, 2023, arXiv:2305.00968v1, Lemma 7.11(A), p. 35).
- Prove that if $(\mathbb R, <) \models \chi_1[D, Q, I^*]$, there are an interval $I \subseteq I^*$, an ordinal $\alpha_0$ and dense subsets $X_i$ $(i < \alpha_0)$ of $I$ satisfying $\psi_1$, with $X_i \cap X_j$ nowhere dense for $i \ne j$, such that every $X$ dense in a subinterval $I_0 \subseteq I$ and satisfying $\psi_1$ there agrees with some $X_i$ on a subinterval of $I_0$ (Shelah, 2023, arXiv:2305.00968v1, proof of Lemma 7.11(B), p. 35).
- Prove that the cardinality of $\alpha_0$ in such a family depends only on $D$, $Q$ and $I$ (stated without proof in Shelah, 2023, arXiv:2305.00968v1, Lemma 7.11(C), p. 35).
- Define an $\omega$-model of a first-order sentence $\theta$ as a model whose universe with its first binary relation is isomorphic to $(\omega, x + 1 = y)$ (Shelah, 2023, arXiv:2305.00968v1, Theorem 7.14, p. 35).
- Define $\mathrm{Ar}$ as the set of first-order sentences that have an $\omega$-model (Shelah, 2023, arXiv:2305.00968v1, Theorem 7.14, p. 35).
- Prove that there is an effective map $\theta \mapsto G(\theta)$ from first-order sentences to monadic sentences such that $(\mathbb R, <) \models G(\theta)$ if and only if $\theta$ has an $\omega$-model (Shelah, 2023, arXiv:2305.00968v1, proof of Conclusion 7.15, pp. 36–37).
- Prove that $\mathrm{Ar}$ is recursive in the monadic theory of the class of all linear orders (Shelah, 2023, arXiv:2305.00968v1, Theorem 7.14, p. 35, with the proof of Conclusion 7.15, pp. 36–37).
- Prove that true first-order arithmetic is recursive in $\mathrm{Ar}$ (stated without proof in Shelah, 2023, arXiv:2305.00968v1, Conclusion 7.15, p. 36).

## Sources

- S. Shelah, "The monadic theory of order", *Annals of Mathematics* (2) 102(3):379–419, 1975, doi:10.2307/1971037; read as the slightly corrected version arXiv:2305.00968v1, <https://arxiv.org/abs/2305.00968v1>: Theorem 7.1 of arXiv:2305.00968v1, with Theorems 7.3 and 7.14, Conclusion 7.15 and Lemmas 7.4–7.5.
