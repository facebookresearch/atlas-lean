# Local penalties for an unfinished computation

In a marked history chain let $M$ denote the right marker symbol. Let $S$ consist of the simulated machine head states and the counter head states that indicate an unfinished increment. For a unit vector $v$ write $P_v=|v\rangle\langle v|$. At a bond penalize the patterns with the indicated head immediately before a marker by

$$
\sum_{h\in S}P_{hM}.
$$

At a site penalize $P_{q_?;-}$, the simultaneous occurrence of the readout probe state $q_?$ and the tape qubit $|-\rangle=(|0\rangle-|1\rangle)/\sqrt2$. The failure penalty is the sum of these operators over the available bonds and sites, acting trivially on unspecified tracks.

## Depends on

- [Marker signatures and bounded tape segments](marker-signature-sectors.md)
- [Gottesman–Irani clock with a reversible counter](six-track-history-clock.md)
- [A distinguished head state during phase readout](phase-readout-probe-sweep.md)
- [On Site](on-site.md)
- [On Bond](on-bond.md)

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §VI.A, immediately after Remark 19, p. 16.
