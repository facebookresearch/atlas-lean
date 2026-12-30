# A formula selecting the elements whose E-set is a nice bipartite poset

There is a first-order formula $\Psi(w)$ of the language $\{\le\}$ such that, for every free lattice $\mathbf F$ and every $w\in\mathbf F$, $\mathbf F\models\Psi(w)$ if and only if all of the following hold:

1. $w$ is a proper meet;
2. $w\not\le x$ for all generators $x$ of $\mathbf F$;
3. the set $U_w=\{u\in\mathbf F: w\mathrel{E}u\}$ is finite and, ordered as in $\mathbf F$, is a [nice bipartite poset](nice-bipartite-posets.md).

## Depends on

- [Free lattices](free-lattices.md)
- [Nice bipartite posets](nice-bipartite-posets.md)
- [Join covers and the relation E](join-covers-and-the-relation-e.md)
- [Whitman's conditions in a free lattice](whitman-conditions-in-a-free-lattice.md) — proper meets and generators
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md) — first-order languages and sentences
- [A set presented by a formula with named parameters](../../first-order-structures-and-their-theories/definability-with-parameters/a-set-presented-by-a-formula-with-named-paramete.md) — formulas with free variables and the assignments that satisfy them, here with no parameters

## Proof depends on

- [The relation E is first-order definable at join irreducible elements](first-order-definability-of-the-relation-e.md)
- [Doubly minimal join covers of a proper meet in a free lattice](doubly-minimal-join-covers-of-a-proper-meet.md) — for the finiteness of $U_w$
- [Whitman's conditions in a free lattice](whitman-conditions-in-a-free-lattice.md) — the generators are the elements that are both join prime and meet prime

## Sources

- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Section 3, Lemma 3.3 and its proof, pp. 3–4, where $\Psi(w)$ is the conjunction of conditions (a)–(g).
