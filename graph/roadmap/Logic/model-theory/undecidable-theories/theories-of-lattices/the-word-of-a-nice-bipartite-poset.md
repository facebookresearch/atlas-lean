# The word of a nice bipartite poset in a free lattice

Let $Q=\{q_1,\ldots,q_m\}$ be a [nice bipartite poset](nice-bipartite-posets.md) with $m$ distinct elements, $A$ its set of maximal elements and $B=Q\setminus A$. Let $\kappa\ge m$ be a cardinal, fix distinct generators $x_1,\ldots,x_m$ of $\mathbf F_\kappa$, let $\xi(q_i)=\bigwedge\{x_j: q_j\ge q_i\}$ as in [Meets of generators embed a finite poset in a free lattice](meets-of-generators-embed-a-finite-poset.md), and put

$$
w_Q=\bigwedge_{a\in A}\Big(\xi(a)\vee\bigvee\{\xi(b): b\in B,\ b\not\le a\}\Big).
$$

Then:

1. $w_Q$ is a proper meet whose canonical meetands are the elements $\xi(a)\vee\bigvee\{\xi(b): b\in B,\ b\not\le a\}$ for $a\in A$; each of these is a proper join whose canonical joinands are $\xi(a)$ and the $\xi(b)$ with $b\in B$ and $b\not\le a$;
2. $\{u\in\mathbf F_\kappa: w_Q\mathrel{E}u\}=\xi(Q)$;
3. $\mathbf F_\kappa\models\Psi(w_Q)$, for the formula $\Psi$ of [A formula selecting the elements whose E-set is a nice bipartite poset](a-formula-selecting-nice-e-sets.md).

## Depends on

- [Free lattices](free-lattices.md)
- [Whitman's conditions in a free lattice](whitman-conditions-in-a-free-lattice.md) — proper meets and proper joins
- [Nice bipartite posets](nice-bipartite-posets.md)
- [Meets of generators embed a finite poset in a free lattice](meets-of-generators-embed-a-finite-poset.md)
- [Canonical form in a free lattice](canonical-form-in-a-free-lattice.md)
- [Join covers and the relation E](join-covers-and-the-relation-e.md)
- [A formula selecting the elements whose E-set is a nice bipartite poset](a-formula-selecting-nice-e-sets.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md) — first-order languages and sentences
- [A set presented by a formula with named parameters](../../first-order-structures-and-their-theories/definability-with-parameters/a-set-presented-by-a-formula-with-named-paramete.md) — formulas with free variables and the assignments that satisfy them, here with no parameters

## Proof depends on

- [Canonical meetands of a meet in a free lattice](canonical-meetands-of-a-meet-in-a-free-lattice.md)
- [Doubly minimal join covers of a proper meet in a free lattice](doubly-minimal-join-covers-of-a-proper-meet.md)
- [Whitman's conditions in a free lattice](whitman-conditions-in-a-free-lattice.md)

## Sources

- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Section 4, Notation 4.2, Lemma 4.3 and its proof, pp. 4–5.
