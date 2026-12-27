# Marginal contributions of a committee under proportional approval voting sum to the number of represented voters

An approval election consists of a finite set $N$ of $n$ voters, a finite set $C$ of candidates, approval ballots $A_i \subseteq C$ for $i \in N$, and any subset $W \subseteq C$ (dropping the fixed positive committee size $1 \le k \le \lvert C \rvert$ with $\lvert W \rvert = k$ is derived here). The PAV score is $\mathrm{PAV}(W) = \sum_{i \in N} H(\lvert A_i \cap W \rvert)$ with $H(t) = \sum_{s = 1}^{t} 1/s$. For every committee $W$,

$$
\sum_{w \in W} \bigl(\mathrm{PAV}(W) - \mathrm{PAV}(W \setminus \{w\})\bigr) = \bigl\lvert \{ i \in N : A_i \cap W \ne \emptyset \} \bigr\rvert \le n,
$$

and for every candidate $c \notin W$, $\mathrm{PAV}(W \cup \{c\}) - \mathrm{PAV}(W) = \sum_{i \,:\, c \in A_i} \frac{1}{\lvert A_i \cap W \rvert + 1}$.

## Sources

- H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman, T. Walsh, "Justified Representation in Approval-Based Committee Voting", Social Choice and Welfare 48(2) (2017) 461–485, Theorem 6 and its proof, p. 471 (the removal contributions); also arXiv:1407.8269v4, pp. 10–11.
- M. Lackner, P. Skowron, "Multi-Winner Voting with Approval Preferences", SpringerBriefs in Intelligent Systems (2023), Section 4.2, proof of Theorem 4.3 (the addition formula), arXiv:2007.01795v5, p. 61.
