# Jockusch–Soare low basis theorem for nonempty $\Pi^0_1$ classes

Every nonempty effectively closed subset of Cantor space contains an infinite binary sequence whose Turing jump is Turing equivalent to the halting set.

**Theorem (Jockusch and Soare, 1972).** Let $\mathcal{P} \subseteq 2^{\mathbb{N}}$ be a nonempty $\Pi^0_1$ class (equivalently, the set $[T]$ of infinite paths through an infinite computable binary tree $T \subseteq \{0, 1\}^*$). Then $\mathcal{P}$ contains a member $P \in \mathcal{P}$ of *low* Turing degree, meaning that its Turing jump satisfies

$$
P' \equiv_T \emptyset'.
$$

## Depends on

- [The Turing jump](jump.md)
- [Turing reducibility of predicates](turing-reducible-pred.md)
- [Turing equivalence of predicates](turing-equivalent-pred.md)

## Proof depends on

- [Kőnig's lemma for inverse systems](../../../ComputerScience/process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md)

## Expansion

Add planned prerequisite pages for computable binary trees $T \subseteq \{0, 1\}^*$, $\Pi^0_1$ classes $[T] \subseteq 2^{\mathbb{N}}$, and the $\Sigma^0_1$ decidability (using [Kőnig's lemma for inverse systems](../../../ComputerScience/process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md) on finite binary tree levels with prefix projections) (relative to $\emptyset'$) of emptiness of a $\Pi^0_1$ class via compactness of $2^{\mathbb{N}}$. Construct a $\emptyset'$-computable descending chain of nonempty $\Pi^0_1$ classes $T = T_0 \supseteq T_1 \supseteq T_2 \supseteq \cdots$ forcing the Turing jump at stage $e$: query $\emptyset'$ whether the $\Pi^0_1$ subclass $U_e = \{X \in [T_e] : \Phi_e^X(e)\uparrow\}$ is nonempty; set $T_{e+1}$ to the tree for $U_e$ if nonempty and $T_{e+1} = T_e$ otherwise. Show that the leftmost path $P \in \bigcap_e [T_e]$ decides $e \in P'$ directly from the $\emptyset'$-computable stage-$e$ choice, yielding $P' \le_T \emptyset'$. (Applications to low completions of Peano arithmetic and low separating sets for disjoint c.e. sets belong on companion pages.)

## Sources

- C. G. Jockusch Jr. and R. I. Soare, "Π⁰₁ classes and degrees of theories", *Transactions of the American Mathematical Society* 173 (1972), 33–56, Theorem 2.1.
