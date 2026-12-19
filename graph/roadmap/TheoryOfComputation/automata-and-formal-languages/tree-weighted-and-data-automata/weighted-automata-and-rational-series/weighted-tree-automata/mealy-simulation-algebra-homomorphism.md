# The Mealy-machine simulation is an algebra homomorphism

Let $\mathcal M=(Q,\Delta,\tau,\nu)$ be a Mealy machine, and let $\Sigma_{\mathcal M}$, $\mathcal F_\infty$, $\nu'_q$, and $r_{\mathcal M}$ be given by the [weighted tree automaton associated with a Mealy machine](mealy-machine-weighted-tree-automaton.md), with $r_{\mathcal M}$ interpreted through [initial algebra semantics](weighted-tree-automata-over-strong-bimonoids.md).

Define the $\Sigma_{\mathcal M}$-algebra

$$
\mathcal F_{\mathcal M}
=\bigl(\mathcal F_\infty,(\sigma_{\mathcal M}\mid
\sigma\in\Sigma_{\mathcal M})\bigr)
$$

by

$$
e_{\mathcal M}=\operatorname{id}_{\mathcal F_\infty},
\qquad
q_{\mathcal M}(f)=f\circ\nu'_q
\quad(q\in Q,\ f\in\mathcal F_\infty).
$$

Let $T_{\Sigma_{\mathcal M}}$ be the term algebra of $\Sigma_{\mathcal M}$-trees, with $\overline e=e$ and $\overline q(\xi)=q(\xi)$ for $q\in Q$ and $\xi\in T_{\Sigma_{\mathcal M}}$. Then $r_{\mathcal M}$ is a $\Sigma_{\mathcal M}$-algebra homomorphism from

$$
\bigl(T_{\Sigma_{\mathcal M}},
(\overline\sigma\mid\sigma\in\Sigma_{\mathcal M})\bigr)
$$

to $\mathcal F_{\mathcal M}$.

## Depends on

- [Weighted tree automaton associated with a Mealy machine](mealy-machine-weighted-tree-automaton.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

- [Weighted tree automaton associated with a Mealy machine](mealy-machine-weighted-tree-automaton.md)
- [Image of the Mealy-machine simulation](mealy-simulation-image-and-monoid.md)

## Sources

- Z. Fülöp, D. Kószó, H. Vogler, "Crisp-determinization of weighted tree automata over strong bimonoids", *Discrete Mathematics & Theoretical Computer Science* 23(1), article 5943, 2021, doi:[10.46298/dmtcs.5943](https://doi.org/10.46298/dmtcs.5943). Published version arXiv:1912.02660v3, Section 8.2, the definition of $\mathcal F_{\mathcal M}$ and Lemma 8.3 with its proof.
