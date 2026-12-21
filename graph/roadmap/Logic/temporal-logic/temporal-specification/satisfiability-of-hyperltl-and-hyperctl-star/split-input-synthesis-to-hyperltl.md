# Encoding split-input LTL synthesis in universal HyperLTL

Let $a,b,c,d$ be distinct atomic propositions and let $\theta$ be an LTL formula over them, evaluated at position zero of a single trace. The split-input architecture has two strategies: $f_c:(2^{\{a\}})^*\to 2^{\{c\}}$ and $f_d:(2^{\{b\}})^*\to 2^{\{d\}}$. On each infinite input word $w=(w_n)_{n\geq 0}$ with $w_n\subseteq\{a,b\}$, their joint trace has valuation $w_n\cup f_c((w_j\cap\{a\})_{0\leq j<n})\cup f_d((w_j\cap\{b\})_{0\leq j<n})$ at position $n$. Each strategy sees only its own input history strictly before position $n$, with empty history at position zero.

There exist such strategies whose joint trace satisfies $\theta$ for every input word if and only if the following universal HyperLTL formula is realizable by a single strategy with inputs $\{a,b\}$ and outputs $\{c,d\}$:

$$
(\forall\pi.\,\theta_\pi)\land D_{\{a\}\to\{c\}}\land D_{\{b\}\to\{d\}}.
$$

Here $\theta_\pi$ replaces each atom $x$ of $\theta$ by $x_\pi$. The conjunction is read in prenex form by using the same pair of distinct universal trace variables for the two dependence constraints and evaluating $\theta_\pi$ on the first.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Realizability of HyperQPTL formulas](../hyperqptl/realizability-of-hyperqptl-formulas.md)
- [The HyperLTL trace-dependence predicate](hyperltl-trace-dependence.md)

## Proof depends on

None.

## Sources

- Bernd Finkbeiner, Christopher Hahn, Philip Lukert, Marvin Stenger and Leander Tentrup, "Synthesizing Reactive Systems from Hyperproperties", Computer Aided Verification (CAV 2018), 2018, doi:10.1007/978-3-319-96145-3_16, arXiv:1905.13511v1, Section 3, Definition 1, p. 4, and proof of Theorem 2 and Figure 1(a), p. 6.
