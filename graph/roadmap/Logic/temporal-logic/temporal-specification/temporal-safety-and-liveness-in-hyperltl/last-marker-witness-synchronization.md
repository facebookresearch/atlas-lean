# Last-marker synchronization of HyperLTL witnesses

Let $A$ be a finite set of atomic propositions, let $d\notin A$ be a fresh proposition, and let $n,m\ge 0$ with $n+m\ge 1$. Let $Q$ be the prefix $\forall\pi_1\cdots\forall\pi_n\exists\pi_{n+1}\cdots\exists\pi_{n+m}$ on distinct trace variables, and let $\phi$ be a quantifier-free LTL body using only atoms $a_{\pi_i}$ with $a\in A$ and $1\le i\le n+m$. Suppose a nonempty set $T$ of infinite traces over $2^{A\cup\{d\}}$ satisfies

$$
Q.\,F\left(\phi\land\bigwedge_{i=1}^{n+m}(d_{\pi_i}\land XG\neg d_{\pi_i})\right),
$$

where $F$ means eventually, $X$ means next, and $G$ means always; $F$ and $G$ include the current position. For every tuple $(t_1,\ldots,t_n)\in T^n$, there are traces $t_{n+1},\ldots,t_{n+m}\in T$ and a time $s\ge 0$ such that the last occurrence of $d$ on every assigned trace is at $s$, and $\phi$ holds on their synchronous suffixes starting at $s$. Here $a_{\pi_i}$ reads proposition $a$ on the suffix of $t_i$, positions start at $0$, and a tuple of length zero is the empty tuple.

## Depends on

- [HyperLTL](../hyperltl.md)

## Proof depends on

None.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding Hyperproperties Combined with Functional Specifications", LICS 2022 (ACM, 2022), doi:10.1145/3531130.3533369, arXiv:2205.15138v1, Section 4.2, reverse direction of the proof of Theorem 4.3 (common last-marker time for a universal tuple and its witnesses).
