# Sign of the energy on one marked tape

Fix a universal machine and input $n$. Consider the single-segment construction with signature $1\,0^w\,1$, where $w$ counts the interior cells. Use the length and parity restrictions of the augmented readout, with at least ten tape positions and even precision. Take the marker path size $f(w)$ large enough that $2^{f(w)}>T_{\max}(w)^3$, where $T_{\max}(w)$ bounds the duration of the encoded computation on that tape as in (11)–(12) of Bausch, Cubitt, Lucia and Perez-Garcia. Write $H_{\mathrm{mark}}$ for the marker operator, $H_{\mathrm{hist}}$ for the initialized history operator and $P$ for the failure penalty. Let $\nu(w)$ be the least energy of

$$
\mu(n)H_{\mathrm{mark}}+H_{\mathrm{hist}}+P
$$

on this segment. Write $p(w)$ for the least energy of $H_{\mathrm{hist}}+P$ on the initialized computational track, including all its clock components. The target signs are subject to the following quantitative condition in the truncated case:

- If readout truncates the input and $p(w)>\mu(n)2^{-f(w)}$, then $\nu(w)>0$.
- If readout is exact but the simulation does not halt within the available space, then $\nu(w)>0$.
- If readout is exact and the simulation halts with spare tape, then $\nu(w)<0$.

## Depends on

- [Halting of a code on an input](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/halts.md)
- [Marker signatures and bounded tape segments](marker-signature-sectors.md)
- [Interleaved binary phase for a spin chain](interleaved-binary-input.md)
- [Marker Hamiltonian with a prescribed path evolution](variable-length-marker-hamiltonian.md)
- [Initializing a machine history inside a marked segment](segment-history-initialization.md)
- [Local penalties for an unfinished computation](failed-computation-penalties.md)
- [Ground Energy](ground-energy.md)

## Proof depends on

- [A looping computation reaches a clock penalty](clock-overflow-on-a-loop.md)
- [A distinguished head state during phase readout](phase-readout-probe-sweep.md)
- [Tape state after the controlled phase powers](controlled-phase-output-on-tape.md)
- [Lower bound on the endpoint-bonus energy](lower-bound-for-marker-path.md)
- [Upper bound on the endpoint-bonus energy](upper-bound-for-marker-path.md)

## Expansion

Establish the missing uniform bound $p(w)>\mu(n)2^{-f(w)}$ on every admissible truncated tape, or modify the readout and recheck the allowed matrix form. In (10), for even precision $k$ and phase $\phi$, distinguish the probe probability $\sin^2(\pi 2^{k-1}\phi)$ from the amplitude. Do not use the order-$\mu(n)$ probability estimate in Lemma 15 as a uniform bound. A bound on one history also needs a lower bound for the penalized operator on the whole block. Separately bound the cost of a failed simulation after exact readout and isolate the unpenalized history after successful termination.

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: Remark 13 and (9), p. 13, §V, (10) and Lemma 15, p. 14, §VI.A, Theorem 20, pp. 16–17, (13), and note [65], p. 23. The truncated case here requires a separate penalty bound, not the disputed probability estimate.
