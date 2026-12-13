# The rigid designator assumption for traces

A [partial trace](partial-and-total-traces.md) $\mathfrak M = ((\mathbb N, <), \Delta, \mathcal I)$ satisfies the rigid designator assumption (RDA) if for every individual name $a \in \mathsf{N_I}$ and all instants $w, v \in \mathbb N$: if $a^{\mathcal I_w}$ is defined, then $a^{\mathcal I_v}$ is defined and $a^{\mathcal I_w} = a^{\mathcal I_v}$. So in a trace that satisfies the RDA an individual name that denotes at some instant denotes the same element of $\Delta$ at every instant. The assumption constrains individual names only, not definite descriptions.

## Remarks

The source states: "Given $\mathfrak M = (\mathfrak F, \Delta, \mathcal I)$, with $\mathfrak F = (W, \sim)$, we say that $\mathfrak M$ satisfies the rigid designator assumption (RDA) if, for every individual name $a \in \mathsf N_I$ and every $w, v \in W$, the following condition holds: if $a^{\mathcal I_w}$ is defined, then $a^{\mathcal I_w} = a^{\mathcal I_v}$, i.e., $a$ is a rigid designator." (Section 2, p. 2), for the epistemic interpretations on which partial traces are modelled ("defined as in the epistemic case", p. 3). The page writes out that $a^{\mathcal I_v}$ is then defined, as the equation $a^{\mathcal I_w} = a^{\mathcal I_v}$ presupposes.

The source's claims beyond the statement above. "Moreover, $a$ is called a ghost in $\mathfrak M$ if, for every $w \in W$, $a$ does not denote in $\mathcal I_w$." and "Note that a ghost individual is vacuously rigid." (Section 2, pp. 2–3).

## Depends on

- [Partial and total traces over the natural numbers](partial-and-total-traces.md)

## Proof depends on

None.

## Sources

- A. Artale and A. Mazzullo, "Non-Rigid Designators in Epistemic and Temporal Free Description Logics (Extended Abstract)", in O. Kutz, C. Lutz and A. Ozaki (eds.), *Proceedings of the 36th International Workshop on Description Logics (DL 2023)*, CEUR Workshop Proceedings 3515, 2023, paper 4 of the extended abstracts; read in the open-access PDF at <https://ceur-ws.org/Vol-3515/abstract-4.pdf>, which has 7 pages and no printed page numbers, counted here from its first page: Section 2, pp. 2–3. The extended version, [arXiv:2308.08640v1](https://arxiv.org/abs/2308.08640v1), states the same definition as Definition 1 in Section 2.1, p. 3.
