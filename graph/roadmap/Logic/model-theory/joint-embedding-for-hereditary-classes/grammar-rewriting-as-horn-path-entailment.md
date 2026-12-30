# Grammar rewriting as Horn path entailment

Let $G=(N,\Sigma,P,S)$ be a context-free grammar. Here $N$ and $\Sigma$ are disjoint finite sets of nonterminals and terminals, $S\in N$, and $P$ is a finite set of productions $A\to u$, where $A\in N$ and $u$ is a nonempty word over $N\cup\Sigma$. Assume $A\to A$ belongs to $P$ for every $A\in N$. Write $v\to_G v'$ when a single production $A\to u$ replaces one occurrence, so that $v=pAq$ and $v'=puq$ for words $p,q$ that may be empty. Write $\to_G^{*}$ for zero or more such steps. Let $\Sigma^+$ be the set of nonempty words over $\Sigma$ and let $L(G)=\{w\in\Sigma^+:S\to_G^{*}w\}$.

Let $\tau_1(G)$ have distinct unary symbols $I,T$ and a distinct binary symbol $R_a$ for each $a\in N\cup\Sigma$. Define $\Phi_1(G)$ as the conjunction of the universal closures of the clauses

$$
\left(\bigwedge_{i=1}^{m}R_{b_i}(z_i,z_{i+1})\right)\Rightarrow R_B(z_1,z_{m+1})
\qquad\text{for each production }B\to b_1\cdots b_m\text{ in }P,
$$

and the universal closure of

$$
I(x)\land T(z)\land R_S(x,z)\Rightarrow\bot.
$$

For every $A\in N$ and every word $w=a_1\cdots a_n$ over $N\cup\Sigma$ with $n\geq1$,

$$
A\to_G^{*}w
\quad\Longleftrightarrow\quad
\Phi_1(G)\models\forall x_1\cdots\forall x_{n+1}\left(\left(\bigwedge_{i=1}^{n}R_{a_i}(x_i,x_{i+1})\right)\Rightarrow R_A(x_1,x_{n+1})\right).
$$

The quantified variables may be assigned repeated elements.

## Depends on

- [Horn entailment criterion for joint embedding](horn-joint-embedding-entailment-criterion.md)

## Proof depends on

None.

## Sources

- Manuel Bodirsky, Jakub Rydval, and André Schrottenloher, "Universal Horn Sentences and the Joint Embedding Property", <https://arxiv.org/html/2104.11123v6>, Section 4 (grammar conventions), Theorem 3, clauses (2)–(3) and Claim 1, equation (4).
