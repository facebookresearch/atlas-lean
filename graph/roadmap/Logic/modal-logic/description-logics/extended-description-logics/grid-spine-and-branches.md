# Successor inclusions give a spine with a branch at each node

Let $L$ be an abstraction level, let $S,A_t,A_c$ be distinct concept names, and let $t,c$ be distinct role names. Suppose an interpretation satisfies

$$
S\sqsubseteq_L A_t,\qquad A_t\sqsubseteq_L\exists t.A_t,\qquad A_t\sqsubseteq_L\exists c.A_c,\qquad A_c\sqsubseteq_L\exists c.A_c.
$$

Write $\Delta_L$ for the domain at $L$ and $E^L,r^L$ for the extensions at $L$ of a concept $E$ and a role $r$, respectively. For every $d\in S^L$ there is a map $\pi:\mathbb N\times\mathbb N\to\Delta_L$, where $\mathbb N=\{0,1,2,\ldots\}$, with $\pi(0,0)=d$. For every $i,j\in\mathbb N$, one has $\pi(i,0)\in A_t^L$, $(\pi(i,0),\pi(i+1,0))\in t^L$, $(\pi(i,j),\pi(i,j+1))\in c^L$, and $\pi(i,j+1)\in A_c^L$. The map need not be injective.

## Depends on

- [Description logics with abstraction and refinement](description-logics-with-abstraction-and.md)

## Proof depends on

None.

## Sources

- C. Lutz and L. Schulze, "Description Logics with Abstraction and Refinement", KR 2023, doi:10.24963/kr.2023/48; arXiv:2306.03717v3, Section 6.3 and Appendix G, Lemma 23, only-if proof through the choice of the vertical edges; Appendix H, opening construction.
