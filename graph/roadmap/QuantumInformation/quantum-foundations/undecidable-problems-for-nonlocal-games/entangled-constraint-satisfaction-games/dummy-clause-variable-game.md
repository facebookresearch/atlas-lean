# The ordered dummy clause–variable game

Let $B$ be a Boolean constraint system on a finite variable set $X$, with $m\ge 1$ clauses indexed by $[m]=\{1,\ldots,m\}$. Regard clause indices and variables as disjoint types of symbols. For each $i\in[m]$, let $V_i\subseteq X$ be a nonempty context and $C_i\subseteq\{0,1\}^{V_i}$ its nonempty set of satisfying assignments. Fix positive integers $J,R$ and put $N=(J+1)R$. The common question set comprises the ordered $N$-tuples of clause indices and the ordered $N$-tuples with exactly $R$ variable entries and $JR$ clause entries. Repetitions are allowed. An answer is a tuple with one entry per coordinate: an assignment in $C_i$ at a clause coordinate with index $i$, and a bit at a variable coordinate. Write $O_{\mathbf t}$ for this product of answer sets for question $\mathbf t$.

The referee draws $\mathbf i=(i_1,\ldots,i_N)$ uniformly from $[m]^N$, chooses a uniformly random $R$-element subset $L\subseteq\{1,\ldots,N\}$, and independently for each $q\in L$ draws $x_q$ uniformly from $V_{i_q}$. The first player receives $\mathbf i$. The second receives the tuple $\mathbf j$ with $j_q=x_q$ for $q\in L$ and $j_q=i_q$ otherwise. For a sampled pair, the answer map $\pi_{\mathbf j,\mathbf i}:O_{\mathbf i}\to O_{\mathbf j}$ sends $\boldsymbol\sigma$ to the tuple whose $q$-th entry is $\sigma_q$ for $q\notin L$ and $\sigma_q(x_q)$ for $q\in L$. The players win exactly when the second player's answer is $\pi_{\mathbf j,\mathbf i}(\boldsymbol\sigma)$, where $\boldsymbol\sigma$ is the first player's answer.

## Depends on

- [Constraint system games and entangled constraint satisfaction problems](constraint-system-games-and-entangled-csps.md)

## Proof depends on

None.

## Sources

- E. Culf, K. Mastel, C. Paddock, and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71; arXiv:2510.03477v3, Section 3.1, Definition 11, p. 13.
