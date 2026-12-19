# A looping computation reaches a clock penalty

Run the counter-driven history construction on a finite marked segment with a correctly initialized computation that loops indefinitely without leaving its tape. The encoded evolution reaches a configuration with an unfinished counter increment at the right marker, detected by the bond part of the failure penalty.

## Depends on

- [Initializing a machine history inside a marked segment](segment-history-initialization.md)
- [Local penalties for an unfinished computation](failed-computation-penalties.md)
- [Gottesman–Irani clock with a reversible counter](six-track-history-clock.md)

## Proof depends on

None.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §VI.A, Remark 19 and its proof, p. 16.
