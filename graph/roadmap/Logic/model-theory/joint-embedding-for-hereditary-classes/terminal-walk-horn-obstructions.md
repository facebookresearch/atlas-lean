# Terminal-walk obstructions for the auxiliary Horn sentence

Let $\Sigma$ be a finite terminal alphabet. Let $\tau_2(\Sigma)$ consist of distinct unary symbols $I,T,U$, a binary symbol $Q$, and distinct binary symbols $R_a$ for $a\in\Sigma$, with $Q$ different from every $R_a$. Let $\Phi_2(\Sigma)$ be the conjunction of the universal closures of the following clauses, indexed by $a\in\Sigma$:

$$
\begin{aligned}
U(y)\land I(x)&\Rightarrow Q(y,x),\\
U(y)\land Q(y,x)\land R_a(x,z)&\Rightarrow Q(y,z),\\
U(y)\land Q(y,x)\land R_a(x,z)\land T(z)&\Rightarrow\bot.
\end{aligned}
$$

The first clause is independent of $a$ and is included once when $\Sigma$ is nonempty. When $\Sigma$ is empty the conjunction has no clauses.

For every finite conjunction $\varphi(\bar v)$ of $\tau_2(\Sigma)\setminus\{Q\}$-atoms, where $\bar v$ lists its variables once each, the entailment

$$
\Phi_2(\Sigma)\models\forall\bar v\,(\varphi(\bar v)\Rightarrow\bot)
$$

holds if and only if there exist an integer $n\geq1$, letters $a_1,\ldots,a_n\in\Sigma$, and variables $y,x_1,\ldots,x_{n+1}$ from $\bar v$ such that every atom in the following conjunction occurs among the conjuncts of $\varphi$:

$$
U(y)\land I(x_1)\land T(x_{n+1})\land\bigwedge_{i=1}^{n}R_{a_i}(x_i,x_{i+1}).
$$

The variables $y,x_1,\ldots,x_{n+1}$ need not be distinct. Occurrence among the conjuncts is independent of their order and multiplicity.

## Depends on

- [Horn entailment criterion for joint embedding](horn-joint-embedding-entailment-criterion.md)

## Proof depends on

None.

## Sources

- Manuel Bodirsky, Jakub Rydval, and André Schrottenloher, "Universal Horn Sentences and the Joint Embedding Property", <https://arxiv.org/html/2104.11123v6>, Section 4, Theorem 3, clauses (8)–(10) and Claim 2, equation (11).
