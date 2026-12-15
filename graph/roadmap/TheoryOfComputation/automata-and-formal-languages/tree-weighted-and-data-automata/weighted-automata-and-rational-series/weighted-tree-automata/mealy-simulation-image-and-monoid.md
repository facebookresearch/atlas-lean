# Image of the Mealy-machine simulation

Let $\mathcal M=(Q,\Delta,\tau,\nu)$ be a Mealy machine, and let $\Sigma_{\mathcal M}$, $\mathcal F_\infty$, $\nu'_q$, $\mathcal A_{\mathcal M}$, and $r_{\mathcal M}$ be given by the [weighted tree automaton associated with a Mealy machine](mealy-machine-weighted-tree-automaton.md). Interpret $h_{\mathcal V(\mathcal A_{\mathcal M})}$ using the [initial algebra semantics of weighted tree automata](weighted-tree-automata-over-strong-bimonoids.md), identifying its values with their only component. Put $H_{\mathcal A_{\mathcal M}}=\langle\operatorname{im}(\delta_{\mathcal M})\rangle_{\{\circ\}}$.

Then

$$
\operatorname{im}(r_{\mathcal M})
=\operatorname{im}\bigl(h_{\mathcal V(\mathcal A_{\mathcal M})}\bigr)
=\left\langle\{\nu'_q\mid q\in Q\}\right\rangle_
{\{\circ,\operatorname{id}_{\mathcal F_\infty}\}}
=H_{\mathcal A_{\mathcal M}}.
$$

Moreover,

$$
\left|\operatorname{im}(r_{\mathcal M})\right|
=\left|\langle\mathcal M\rangle_{\{\circ\}}\right|.
$$

## Depends on

- [Weighted tree automaton associated with a Mealy machine](mealy-machine-weighted-tree-automaton.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

- [Weighted tree automaton associated with a Mealy machine](mealy-machine-weighted-tree-automaton.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Sources

- Z. Fülöp, D. Kószó, H. Vogler, "Crisp-determinization of weighted tree automata over strong bimonoids", *Discrete Mathematics & Theoretical Computer Science* 23(1), article 5943, 2021, doi:[10.46298/dmtcs.5943](https://doi.org/10.46298/dmtcs.5943). Published version arXiv:1912.02660v3, Section 8.1, Lemma 8.2 and its proof, including Equation (12).
