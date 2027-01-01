# A formula for one asynchronous transition into holes

Let $\mathcal K$ be a finite Kripke structure with state set $S$ and atomic propositions named by $S$, where each state $s$ carries exactly the proposition named $s$. Fix distinct path variables $\pi_1,\ldots,\pi_n$, with $n\ge 1$. For every $s\in S$ and $1\le d\le n$, let $B_{s,d}$ be a positive Boolean formula in hole names, using conjunction, disjunction and Boolean constants. Let $X_1,\ldots,X_m$ be the distinct names occurring across these formulas, with $m=0$ if no name occurs. Consider the $n$-tape AAPA over $S$ with these holes and one ordinary state $q$, with initial condition $q$. At $q$, reading $s$ on tape $d$ uses $B_{s,d}$ as the successor condition and advances only tape $d$. The priority of $q$ may be chosen arbitrarily: initial children other than $q$ and successor children not named in the selected condition can be discarded without affecting acceptance.

This automaton is $\mathcal K$-equivalent to the quantifier-free formula

$$
\bigvee_{d=1}^{n}\ \bigvee_{s\in S}\bigl(s_{\pi_d}\land\bigcirc_{\pi_d}B_{s,d}\bigr).
$$

Here $s_{\pi_d}$ tests the current letter on $\pi_d$, $\bigcirc_{\pi_d}$ advances only that path, and each $X_j$ in $B_{s,d}$ is read as a predicate variable. In the formula, the Boolean constants abbreviate an always-true formula and its negation, for example $p_{\pi_1}\lor\neg p_{\pi_1}$ and its negation for any $p\in S$.

## Depends on

- [Alternating asynchronous parity automata with holes](aapa-with-holes.md)
- [Equivalence of an AAPA and an H_μ formula over a Kripke structure](aapa-kripke-equivalence.md)
- [The fixpoint calculus H_μ for asynchronous hyperproperties](the-fixpoint-calculus-h-mu.md)

## Proof depends on

None.

## Sources

- J. O. Gutsfeld, M. Müller-Olm and C. Ohrem, "Automata and Fixpoints for Asynchronous Hyperproperties", Proceedings of the ACM on Programming Languages 5 (POPL), 2021, doi:10.1145/3434319, arXiv:2010.11605v1, Section 5.2, construction of the initial state formulas; Appendix C.3, proof of Lemma C.2, base case for a non-hole state.
