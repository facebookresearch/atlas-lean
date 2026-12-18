# The rigid designator assumption for traces

A [partial trace](partial-and-total-traces.md) $\mathfrak M = ((\mathbb N, <), \Delta, \mathcal I)$ satisfies the rigid designator assumption (RDA) if for every individual name $a \in \mathsf{N_I}$ and all instants $w, v \in \mathbb N$: if $a^{\mathcal I_w}$ is defined, then $a^{\mathcal I_v}$ is defined and $a^{\mathcal I_w} = a^{\mathcal I_v}$. So in a trace that satisfies the RDA an individual name that denotes at some instant denotes the same element of $\Delta$ at every instant. The assumption constrains individual names only, not definite descriptions.

## Remarks

The source defines the assumption for epistemic interpretations $\mathfrak M = (\mathfrak F, \Delta, \mathcal I)$ with $\mathfrak F = (W, \sim)$: for every individual name $a$ and all $w, v \in W$, $a^{\mathcal I_w} = a^{\mathcal I_v}$ whenever $a^{\mathcal I_w}$ is defined, so that $a$ is a rigid designator (Section 2, p. 2); partial traces are defined as those interpretations are (p. 3). The page writes out that $a^{\mathcal I_v}$ is then defined, as the equation $a^{\mathcal I_w} = a^{\mathcal I_v}$ presupposes.

The source's claims beyond the statement above. The source calls $a$ a ghost in $\mathfrak M$ when $a$ denotes in no $\mathcal I_w$, $w \in W$, and remarks that a ghost satisfies the condition of rigidity vacuously (Section 2, pp. 2–3).

## Depends on

- [Partial and total traces over the natural numbers](partial-and-total-traces.md)

## Proof depends on

None.

## Sources

- A. Artale and A. Mazzullo, "Non-Rigid Designators in Epistemic and Temporal Free Description Logics (Extended Abstract)", in O. Kutz, C. Lutz and A. Ozaki (eds.), *Proceedings of the 36th International Workshop on Description Logics (DL 2023)*, CEUR Workshop Proceedings 3515, 2023, paper 4 of the extended abstracts; read in the open-access PDF at <https://ceur-ws.org/Vol-3515/abstract-4.pdf>, which has 7 pages and no printed page numbers, counted here from its first page: Section 2, pp. 2–3. The extended version, [arXiv:2308.08640v1](https://arxiv.org/abs/2308.08640v1), states the same definition as Definition 1 in Section 2.1, p. 3.
