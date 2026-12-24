# Unconstrained equivalence and ordering for the LCTRS recursive path ordering

Fix a many-sorted LCTRS signature $\mathcal F = \mathcal F_{te} \cup \mathcal F_{th}$ with values $\mathcal{V}\!al$, carrier sets $\mathcal I_\iota$, and interpretation $\mathcal J$, as on [Logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md). Assume given a well-founded strict [partial ordering](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) $>_\iota$ on $\mathcal I_\iota$ for every theory sort $\iota$, and a well-founded strict partial ordering $\triangleright$ on $\mathcal F_{te} \setminus \mathcal F_{th}$.

On the set $\mathcal T(\mathcal F, \mathcal V)$ of all terms, define binary relations $\equiv$, $>$, and $\ge$ inductively (first $\equiv$, then $>$ and $\ge$ mutually) as the least relations closed under the following rules:

1. $s \equiv t$ holds if one of the following holds:
   - (a) $s$ and $t$ have the same theory sort $\iota$, lie in $\mathcal T(\mathcal F_{th}, \emptyset)$ (ground logical terms), and $[\![ s ]\!] = [\![ t ]\!]$;
   - (b) $s = t \in \mathcal V$, or $s = f(s_1, \ldots, s_n)$ and $t = f(t_1, \ldots, t_n)$ with $f \in \mathcal F$ and $s_i \equiv t_i$ for every $i \in \{1, \ldots, n\}$.
2. $s > t$ holds if one of the following holds:
   - (a) $s, t \in \mathcal T(\mathcal F_{th}, \emptyset)$ have the same theory sort $\iota$ and $[\![ s ]\!] >_\iota [\![ t ]\!]$;
   - (b) $s = f(s_1, \ldots, s_n)$ with $f \in \mathcal F_{te} \setminus \mathcal F_{th}$ and one of:
     - (i) $s_i > t$ or $s_i \equiv t$ for some $i \in \{1, \ldots, n\}$;
     - (ii) $t = g(t_1, \ldots, t_m)$ with $g \in \mathcal F_{th}$ or $f \triangleright g$, and $s > t_j$ for every $j \in \{1, \ldots, m\}$;
     - (iii) $t = f(t_1, \ldots, t_n)$, there is some $i \in \{1, \ldots, n\}$ with $s_i > t_i$, and $s_j \ge t_j$ for every other $j \in \{1, \ldots, n\}$;
   - (c) $s = f(s_1, \ldots, s_n)$ with $f \in \mathcal F_{th}$ and $s \notin \mathcal T(\mathcal F_{th}, \emptyset)$, and either:
     - $t = f(t_1, \ldots, t_n)$, there is some $i \in \{1, \ldots, n\}$ with $s_i > t_i$, and $s_j \ge t_j$ for every other $j \in \{1, \ldots, n\}$; or
     - $t \in \mathcal T(\mathcal F_{th}, \emptyset)$.
3. $s \ge t$ holds if either $s \equiv t$ or $s > t$.

When an arity $n$ or $m$ is $0$, universal conditions over $\{1, \ldots, 0\}$ in rules 1(b) and 2(b)(ii) hold vacuously, and existential conditions over $\{1, \ldots, 0\}$ in rules 2(b)(i), 2(b)(iii) and the first branch of 2(c) fail.

## Depends on

- [Logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md)
- [Partially ordered set](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

None.

## Sources

- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 6.2, proof sketch of Theorem 5, p. 16, and Appendix A.3, Definition 3, p. 24.
