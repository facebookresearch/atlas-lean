# One globally operator stitches configuration pairs

Let $n$ be a positive integer and let $A=\{\ell_1,\ldots,\ell_n,c_1,c_2,t\}$ consist of distinct propositions, with $\ell_1,\ldots,\ell_n$ the instruction labels. Take two disjoint copies $A^r=\{a^r:a\in A\}$ for $r\in\{1,2\}$, so that $\ell_1^1,c_1^1,c_2^1$ are the first-copy propositions for $\ell_1,c_1,c_2$. For each trace $w:\mathbb N\to 2^{A^1\cup A^2}$, use the [configuration projections](counter-configuration-trace-encoding.md) $w^r(k)=\{a\in A:a^r\in w(k)\}$ at positions $k\in\mathbb N$, numbered from zero. Let $T$ be a nonempty set of valid pairs of encoded configurations over these copies. Write $(a^r)_\pi$ for the proposition $a^r$ on the trace assigned to $\pi$, and let $G$ mean truth at every position. For distinct trace variables $\pi,\pi',\rho$ ranging over $T$, the formula

$$
\forall\pi\,\exists\pi'\,\exists\rho.\;\left(G\left(\bigwedge_{a\in A}((a^2)_\pi\leftrightarrow(a^1)_{\pi'})\right)\right)\land(\ell_1^1)_\rho\land(c_1^1)_\rho\land(c_2^1)_\rho
$$

holds in $T$ if and only if both of the following conditions hold: some trace in $T$ has first ordinary configuration $(\ell_1,0,0)$, and for every $w\in T$ there is a trace $u\in T$ with $w^2(k)=u^1(k)$ for every $k\in\mathbb N$. The trace witnesses need not be distinct, and the first condition does not fix the initial countdown.

## Depends on

- [Trace encoding of counter configurations](counter-configuration-trace-encoding.md)
- [LTL and HyperLTL specifications](ltl-and-hyperltl-specifications.md)

## Proof depends on

None.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", LICS 2022, doi:10.1145/3531130.3533369, arXiv:2205.15138v1, Appendix A, proof of Theorem 3.11.
