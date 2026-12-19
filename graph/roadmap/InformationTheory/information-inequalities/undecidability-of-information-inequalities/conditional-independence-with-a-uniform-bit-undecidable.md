# Conditional independence constraints with one uniform bit are undecidable

No algorithm decides whether finitely many conditional independence statements can hold together with one variable being a fair coin, nor whether they imply that a variable of bounded cardinality is constant; so conditional independence implication with a single cardinality constraint is undecidable.

As in the source, random variables are discrete (countably many values) with finite entropies, and entropies are in bits: a discrete random tuple with distribution $p$ has entropy $H = -\sum_x p(x) \log_2 p(x)$, which for a finitely supported $p$ is the [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md) of $p$. For jointly distributed such $X_1, \dots, X_n$ and $A \subseteq \{1, \dots, n\}$ write $X_A$ for the subtuple, and let

$$
I(X_A; X_B \mid X_C) = H(X_{A \cup C}) + H(X_{B \cup C}) - H(X_{A \cup B \cup C}) - H(X_C),
$$

the conditional mutual information, which for finitely supported variables is the [conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md); $I(X_A; X_B \mid X_C) = 0$ says that $X_A$ and $X_B$ are [conditionally independent](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md) given $X_C$.

**Theorem (Li).** It is undecidable, given $n$, $m$ and $A_j, B_j, C_j \subseteq \{1, \dots, n\}$ for $j = 1, \dots, m$, whether there are jointly distributed discrete random variables $X_1, \dots, X_n$ with finite entropies such that $I(X_{A_j}; X_{B_j} \mid X_{C_j}) = 0$ for all $j$ and $X_1$ is uniformly distributed on two values (Theorem 2 of the source).

The source deduces that for every fixed integer $r \ge 2$ it is undecidable, given such data, whether $I(X_{A_j}; X_{B_j} \mid X_{C_j}) = 0$ for all $j$ together with $|\mathrm{supp}\, X_1| \le r$ implies $H(X_1) = 0$ (Corollary 3), and that this remains undecidable when the sets $A_j, B_j, C_j$ are pairwise disjoint for each $j$, $n \ge 2$, and the conclusion is $I(X_1; X_2) = 0$ (Corollary 5). Without any cardinality constraint, the conditional independence implication problem was later shown undecidable by the same author: [conditional independence implication is undecidable](conditional-independence-implication-is-undecidable.md) (IEEE Trans. Inform. Theory 69 (2023) 3493–3510). If every variable has bounded cardinality the implication problem is decidable.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Conditional mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Equal uniform support sizes can be tested by two triples](uniform-support-size-equality.md)
- [Multiplication of uniform support sizes can be tested by independent copies](uniform-support-size-product.md)
- [Three disjoint conditional independence tests characterize perfect resolvability](perfect-resolvability-three-tests.md)
- [A chain of four triples tests equivalence of resolving variables](equivalence-via-resolvable-triples.md)

## Expansion

The proof reuses the construction behind [affine entropic undecidability](affine-entropic-constraints-are-undecidable.md). Its starting point is Gurevich and Koryakov’s undecidability theorem for periodic Wang tiling with no prescribed bound on the period. The affine undecidability statement does not supply that theorem or the construction details that show that the constraints are all conditional independence tests or uniformity at sizes $2$, $3$, $4$, and $105$, and that a periodic tiling gives finitely supported witnesses, including the auxiliary variables.

The [equal-size test](uniform-support-size-equality.md) lets each two-point uniformity requirement refer to the same distinguished fair bit. The [product test](uniform-support-size-product.md) gives powers by repeating an input. The other fixed uniformity requirements use the divisibility and square-root test, the resulting support-size comparison, and the rational brackets in Section V-A, equation (8). Corollary 3 uses a separate pair of rational bounds around $\log_2 3$ to rule out support size three, together with the support-size power $\lfloor\log_2 r\rfloor$ to transfer the cardinality bound $r$.

The [three-test characterization of perfect resolvability](perfect-resolvability-three-tests.md) and the [four-triple equivalence test](equivalence-via-resolvable-triples.md) are local steps in Theorem 4. The full polynomial-time reduction also uses three informationally equivalent copies of each input variable, adds conditional independence constraints separating each representing pair from the other pairs, and translates every premise and the conclusion to disjoint index sets. Corollary 5 additionally transfers the single bound to one member of the first representing pair and converts constancy of its common variable to independence of the pair.

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), no. 12, 7685–7701, https://doi.org/10.1109/TIT.2022.3190800; read in arXiv:2104.05634v4 (the notations, Section II on the class of random variables, Theorem 2 and its proof in Section V, Corollaries 3 and 5, and Theorem 4 of arXiv:2104.05634v4).
