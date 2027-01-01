# Transfer of ∃∀-sentences from nice bipartite posets to free lattices

Let $\Psi(w)$ be the formula of [A formula selecting the elements whose E-set is a nice bipartite poset](a-formula-selecting-nice-e-sets.md) and $\varepsilon(t,u)$ the formula of [The relation E is first-order definable at join irreducible elements](first-order-definability-of-the-relation-e.md). For an $\exists\forall$-sentence $\varphi=\exists x_1\cdots\exists x_k\,\forall y_1\cdots\forall y_\ell\,\theta$ of the language $\{\le\}$, with $k,\ell\ge0$ and $\theta$ quantifier free, let $\varphi^*$ be the sentence

$$
\forall w\Big(\Psi(w)\to\exists x_1\cdots\exists x_k\Big(\bigwedge_{i=1}^{k}\varepsilon(w,x_i)\wedge\forall y_1\cdots\forall y_\ell\Big(\bigwedge_{j=1}^{\ell}\varepsilon(w,y_j)\to\theta\Big)\Big)\Big).
$$

Here an empty conjunction, for $k=0$ or $\ell=0$, is true. The map $\varphi\mapsto\varphi^*$ is computable, and:

1. if $\varphi$ holds in every [nice bipartite poset](nice-bipartite-posets.md), then $\varphi^*$ holds in every free lattice;
2. if $\varphi$ fails in a nice bipartite poset $Q$, then $\varphi^*$ fails in $\mathbf F_\kappa$ for every cardinal $\kappa\ge|Q|$.

## Depends on

- [Nice bipartite posets](nice-bipartite-posets.md)
- [Free lattices](free-lattices.md)
- [A formula selecting the elements whose E-set is a nice bipartite poset](a-formula-selecting-nice-e-sets.md)
- [The relation E is first-order definable at join irreducible elements](first-order-definability-of-the-relation-e.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md) — truth of a sentence in a structure
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) — computability of $\varphi\mapsto\varphi^*$

## Proof depends on

- [Doubly minimal join covers of a proper meet in a free lattice](doubly-minimal-join-covers-of-a-proper-meet.md)
- [A formula selecting the elements whose E-set is a nice bipartite poset](a-formula-selecting-nice-e-sets.md)
- [The word of a nice bipartite poset in a free lattice](the-word-of-a-nice-bipartite-poset.md) — the counterexample in item 2 is at $w_Q$

## Sources

- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Section 4, the sentence $\varphi^*$ before Lemma 4.4, and Lemma 4.4 and its proof, pp. 5–6. The source writes $\theta$ in disjunctive normal form with literals $s\le t$ and $s\not\le t$.
