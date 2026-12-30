# Finite satisfiability of first-order sentences reduces to satisfiability of first-order LTL

**Lemma (Bauer, Küster and Vegliach).** For every sentence $\varphi$ of first-order logic one can effectively construct a sentence $\psi$ of [first-order LTL over action traces](first-order-ltl-over-action-traces.md) such that $\varphi$ has a finite model if and only if $\psi$ is satisfiable.

Here $\varphi$ is a classical first-order sentence, possibly with equality, over a finite vocabulary of constant, function and relation symbols, and a finite model of $\varphi$ is a [structure](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md) for that vocabulary with a finite nonempty domain in which $\varphi$ is true.

## Depends on

- [First-order LTL over action traces](first-order-ltl-over-action-traces.md)
- [Interpreting a first-order language](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)

## Proof depends on

None.

## Sources

- A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*, in *Runtime Verification*, Lecture Notes in Computer Science, Springer, 2013, pp. 59–75, doi:[10.1007/978-3-642-40787-1_4](https://doi.org/10.1007/978-3-642-40787-1_4); read as arXiv:1303.3645v1, <https://arxiv.org/abs/1303.3645v1>, whose numbering is used: Lemma 1 in Section 4, p. 7, and its proof in Appendix A, p. 17.
