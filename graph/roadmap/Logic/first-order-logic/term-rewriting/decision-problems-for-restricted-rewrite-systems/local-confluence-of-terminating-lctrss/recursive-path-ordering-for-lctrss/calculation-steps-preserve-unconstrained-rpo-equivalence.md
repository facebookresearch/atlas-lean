# Calculation steps are contained in the unconstrained RPO equivalence

Let $\equiv$ be the equivalence relation of the [unconstrained equivalence and ordering for the LCTRS recursive path ordering](unconstrained-rpo-equivalence-and-ordering.md) over a many-sorted LCTRS signature $\mathcal F = \mathcal F_{te} \cup \mathcal F_{th}$. For all terms $s, t \in \mathcal T(\mathcal F, \mathcal V)$, if $s \to_{\mathsf{calc}} t$ is a calculation step in the sense of [Logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md) (replacing a subterm $f(v_1, \ldots, v_n)$ with $f \in \mathcal F_{th} \setminus \mathcal{V}\!al$ and $v_1, \ldots, v_n \in \mathcal{V}\!al$ by the value $v \in \mathcal{V}\!al$ satisfying $[\![ v ]\!] = [\![ f(v_1, \ldots, v_n) ]\!]$), then $s \equiv t$.

## Depends on

- [Logically constrained term rewriting system](../../logically-constrained-term-rewriting-system.md)
- [Unconstrained equivalence and ordering for the LCTRS recursive path ordering](unconstrained-rpo-equivalence-and-ordering.md)

## Proof depends on

- [Equivalence, transitivity and compatibility of the unconstrained LCTRS recursive path ordering](unconstrained-rpo-compatibility.md)

## Sources

- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 3, p. 5 (calculation steps), and Appendix A.3, Lemma 8, p. 26.
