# Respecting instances of constrained RPO steps are ordered by the unconstrained RPO

Let $\succ$ and $\succsim$ be the [recursive path ordering for LCTRSs](recursive-path-ordering-for-lctrss.md) and let $>$, $\equiv$, and $\ge$ be the [unconstrained equivalence and ordering for the LCTRS recursive path ordering](unconstrained-rpo-equivalence-and-ordering.md), defined over the same many-sorted LCTRS signature $\mathcal F = \mathcal F_{te} \cup \mathcal F_{th}$ from the same well-founded strict partial orderings $>_\iota$ on $\mathcal I_\iota$ and the same precedence $\triangleright$ on $\mathcal F_{te} \setminus \mathcal F_{th}$. Let $\ell \to r\ [\varphi]$ be a constrained rewrite rule and let $\gamma$ be a substitution that respects $\ell \to r\ [\varphi]$ in the sense of [Logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md) (in particular, $\gamma(x) \in \mathcal{V}\!al$ for every $x \in \mathrm{Var}(\varphi)$ and $[\![ \varphi\gamma ]\!] = \top$). If $\ell \succ r\ [\varphi]$, then $\ell\gamma > r\gamma$.

## Depends on

- [Logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md)
- [Recursive path ordering for LCTRSs](recursive-path-ordering-for-lctrss.md)
- [Unconstrained equivalence and ordering for the LCTRS recursive path ordering](unconstrained-rpo-equivalence-and-ordering.md)

## Proof depends on

- [Equivalence, transitivity and compatibility of the unconstrained LCTRS recursive path ordering](unconstrained-rpo-compatibility.md)

## Sources

- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 3, p. 5 (respecting substitutions), Section 6.2, p. 15, and Appendix A.3, Lemma 9, p. 26.
