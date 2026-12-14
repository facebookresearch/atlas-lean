# Kučera–Gács theorem

Every infinite binary sequence is computable from some Martin-Löf random sequence; Gács showed the reduction can be taken to be a weak truth-table reduction with use close to the identity.

**Theorem (Kučera, 1985; Gács, 1986).** Let $\mu$ be the uniform (fair-coin) measure on Cantor space $2^{\mathbb{N}}$, write $X \upharpoonright n$ for the first $n$ bits of $X \in 2^{\mathbb{N}}$, and call $X$ *Martin-Löf random* if $X \notin \bigcap_m [U_m]$ for every Martin-Löf test $(U_m)$, where $[U]$ is the set of sequences with a prefix in $U$. For every $X \in 2^{\mathbb{N}}$ there is a Martin-Löf random $R \in 2^{\mathbb{N}}$ with $X \le_T R$. Moreover (Gács) the reduction can be chosen to be a weak truth-table reduction: there are a Turing functional $\Phi$ and a computable function $u$ such that $X = \Phi^{R}$ and the computation of $X(n)$ queries $R$ only below $u(n)$, with $u(n) = n + O(\sqrt{n} \log n)$.

## Expansion

*Kučera's coding.* Let $\mathcal{P}$ be the complement of $[U_1]$ for the first level $U_1$ of a universal Martin-Löf test: a $\Pi^0_1$ class, consisting of Martin-Löf random sequences, with $\mu(\mathcal{P}) \ge 1/2$; fix $c$ with $\mu(\mathcal{P}) \ge 2^{-c}$. Write $\mu(\mathcal{P} \mid \tau) = 2^{|\tau|}\mu(\mathcal{P} \cap [\tau])$ for the relative measure. *Branching lemma:* if $\mu(\mathcal{P} \mid \sigma) \ge 2^{-k}$, then at least two strings $\tau \supseteq \sigma$ of length $|\sigma| + k + 1$ satisfy $\mu(\mathcal{P} \mid \tau) \ge 2^{-k-1}$, because $\mu(\mathcal{P} \mid \sigma)$ is the average of the $2^{k+1}$ values $\mu(\mathcal{P} \mid \tau)$ and a single large value contributes at most $2^{-k-1}$. Put $m_0 = 0$, $m_{n+1} = m_n + c + n + 1$, and for $|\sigma| = m_n$ let $A_n(\sigma)$ be the set of $\tau \supseteq \sigma$ of length $m_{n+1}$ with $\mu(\mathcal{P} \mid \tau) \ge 2^{-c-n-1}$. Starting from the empty string, choose $\sigma_{n+1}$ to be the lexicographically leftmost element of $A_n(\sigma_n)$ if $X(n) = 0$ and the rightmost one if $X(n) = 1$; by the branching lemma $A_n(\sigma_n)$ has at least two elements, so these choices differ, and the invariant $\mu(\mathcal{P} \mid \sigma_n) \ge 2^{-c-n}$ is kept. The limit $R = \bigcup_n \sigma_n$ lies in $\mathcal{P}$, hence is random. The encoding is not effective: deciding membership in $A_n(\sigma)$ needs $\emptyset'$, since relative measures of $\Pi^0_1$ classes are only right-c.e.

*Decoding protocol.* The sets $A_n(\sigma)$ are co-c.e. uniformly in $(n, \sigma)$: there are finite sets $A_{n,s}(\sigma)$, computable and decreasing in $s$, with intersection $A_n(\sigma)$. To compute $X(n)$ from $R$, let $\sigma = R \upharpoonright m_n$ and $\tau = R \upharpoonright m_{n+1}$ and search for a stage $s$ at which $\tau$ is the leftmost or the rightmost element of $A_{n,s}(\sigma)$; output $0$ or $1$ accordingly. If $X(n) = 0$, the finitely many strings to the left of $\tau$ eventually leave $A_{n,s}(\sigma)$, while some element of $A_n(\sigma)$ to the right of $\tau$ stays forever, so the search answers $0$; the case $X(n) = 1$ is symmetric. The decoder never needs to locate the live successors; it only waits for the competitors on one side to be eliminated. The computation of $X(n)$ reads only $R \upharpoonright m_{n+1}$, so this is already a weak truth-table reduction, with use growing quadratically in $n$.

*Gács's improvement.* Gács's separate construction codes $X$ with use $n + O(\sqrt{n}\log n)$, by a more economical arrangement of the coding blocks and measure bookkeeping; it is not obtained from the block lengths $m_n$ above.

Key unstated prerequisites needed before this node is ready for formalization:

- A $\Pi^0_1$ class of positive measure consisting of Martin-Löf random sequences (complement of a level of a universal test).
- Relative measure of a $\Pi^0_1$ class in a cylinder is right-c.e., uniformly in the cylinder.
- Kučera's branching lemma for relative measures (averaging over the extensions of a fixed length).
- Weak truth-table reducibility and use functions; Gács's coding with use $n + O(\sqrt{n}\log n)$ as a separate construction.

## Depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Turing reducibility of predicates](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-reducible-pred.md)

## Proof depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Turing reducibility of predicates](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-reducible-pred.md)
- [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md)
- [Existence of a universal Martin-Löf test](universal-martin-lof-test.md)

## Sources

- A. Kučera, "Measure, $\Pi^0_1$-classes and complete extensions of PA", in *Recursion Theory Week*, Lecture Notes in Mathematics 1141, Springer, 1985, 245–259, [https://doi.org/10.1007/BFb0076224](https://doi.org/10.1007/BFb0076224) (every set is computable from a random set).
- P. Gács, "Every sequence is reducible to a random one", *Information and Control* 70 (1986), 186–192, [https://doi.org/10.1016/S0019-9958(86)80004-3](https://doi.org/10.1016/S0019-9958(86)80004-3) (main theorem).
