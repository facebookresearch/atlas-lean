# Håstad–Zuckerman theorem: deterministic $n^{1-\varepsilon}$ inapproximability of Max Clique and Chromatic Number

Both Maximum Clique and Graph Chromatic Number on $n$-vertex graphs are $\mathsf{NP}$-hard to approximate within $n^{1 - \varepsilon}$ for every $\varepsilon > 0$ under deterministic polynomial-time reductions (removing Håstad's original $\mathsf{NP} \neq \mathsf{ZPP}$ assumption via Zuckerman's derandomization).

**Theorem (Håstad, 1999; Zuckerman, 2007).** For every fixed real $\varepsilon > 0$:

1. (**Maximum Clique**) Unless $\mathsf{P} = \mathsf{NP}$, no polynomial-time algorithm approximates the maximum clique size $\omega(G)$ (equivalently, the maximum independent set size $\alpha(G)$) of an $n$-vertex graph $G$ within a factor of $n^{1 - \varepsilon}$.
2. (**Chromatic Number**) Unless $\mathsf{P} = \mathsf{NP}$, no polynomial-time algorithm approximates the chromatic number $\chi(G)$ of an $n$-vertex graph $G$ within a factor of $n^{1 - \varepsilon}$.

Both bounds are essentially tight since trivial algorithms achieve factor $n$.

## Depends on

- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../../pcp-theorem.md)
- [Probabilistically checkable proofs](../../../complexity-classes/time-and-space-complexity-classes/pcp.md)
- [FGLSS graph of a nonadaptive PCP verifier](../../pcp-verifiers-and-local-tests/fglss-graph-of-a-pcp-verifier.md)

## Expansion

Add planned prerequisite pages for graph clique number $\omega(G)$, chromatic number $\chi(G)$, Håstad's amortized free-bit PCP, Zuckerman's explicit linear-degree dispersers, and the Feige–Kilian reduction from Clique to Chromatic Number. Formalize: (1) the FGLSS graph reduction ([the FGLSS graph reduction](../../pcp-verifiers-and-local-tests/fglss-graph-of-a-pcp-verifier.md)) from PCP verifiers with free-bit complexity $f$ and soundness $s$ to Maximum Clique gap instances; (2) Håstad's optimal amortized free-bit PCP construction giving gap $n^{1-\varepsilon}$ under randomized reductions ($\mathsf{NP} \neq \mathsf{ZPP}$), via long-code testing with Fourier analysis; (3) Zuckerman's deterministic graph-product derandomization using explicit linear-degree dispersers (from sum-product extractors) to eliminate randomness from the FGLSS amplification step, upgrading hardness from $\mathsf{NP} \neq \mathsf{ZPP}$ to $\mathsf{P} \neq \mathsf{NP}$; and (4) Feige–Kilian's reduction (derandomized by Zuckerman) establishing the $n^{1-\varepsilon}$ hardness of $\chi(G)$.

## Sources

- J. Håstad, "Clique is hard to approximate within $n^{1-\varepsilon}$", *Acta Mathematica* 182(1) (1999), 105–142 (conference version: *FOCS 1996*, 627–636).
- D. Zuckerman, "Linear degree extractors and the inapproximability of Max Clique and Chromatic Number", *Theory of Computing* 3 (2007), 103–128 (conference version: *STOC 2006*, 681–690).
