# δ-products with a K component

Adding the diagonal constant $\delta$ to the product of the unimodal logic $\mathbf K$ of all frames with a Kripke complete logic that has an infinite fan among its frames gives an undecidable logic. In particular $\mathbf K \times^\delta \mathbf{S5}$ is undecidable, while $\mathbf K \times \mathbf{S5}$ is coNEXPTIME-complete.

- [K ×δ L is undecidable for every Kripke complete logic L with an ω-fan among its frames](k-delta-l-is-undecidable.md)
- [K ×δ S5 is undecidable](k-delta-s5-is-undecidable.md)
- [Counter machines with terminal states](counter-machines-with-terminal-states.md)
- [Reliable runs of a counter machine along an instruction sequence](reliable-runs-of-counter-machines.md)
- [Lossy runs of a counter machine along an instruction sequence](lossy-runs-of-counter-machines.md)
- [Insertion-error runs of a counter machine along an instruction sequence](insertion-error-runs-of-counter-machines.md)
- [The non-termination problem for counter machines](counter-machine-non-termination.md)
- [A reliable run along an instruction sequence exists if and only if lossy and insertion-error runs along it exist](faulty-approximation-of-reliable-runs.md)
- [The grid formula for δ-products with a K component](delta-product-grid-formula.md)
- [Grid generation in δ-products](grid-generation-in-delta-products.md)
- [Lossy and insertion-error counter formulas](lossy-and-insertion-error-counter-formulas.md)
- [Lossy and insertion-error counting in δ-product models](lossy-and-insertion-error-counting.md)
- [The run formula of a counter machine](run-formula-of-a-counter-machine.md)
- [A model of the grid and run formulas yields lossy and insertion-error runs along one instruction sequence](run-emulation-in-delta-product-models.md)
- [An infinite reliable run gives a model of the grid and run formulas on the δ-product of the spy-point successor frame with any ω-fan](soundness-of-the-run-formula.md)

The proof reduces the non-termination of counter machines to satisfiability. A formula forces an $\omega \times \omega$ grid in any model on a δ-product frame, using that the diagonal point is unique in each row and each column. The formalism does not force reliable counter updates directly, but it encodes, for one instruction sequence, a lossy run, whose counters may spontaneously decrease, and an insertion-error run, whose counters may spontaneously increase and are decremented only at diagonal points. A reliable run exists exactly when both faulty runs do. Conversely, a non-terminating machine gives a model on the δ-product of the successor frame on $\omega$ with a spy point and an $\omega$-fan. By contrast, $\mathbf K \times^\delta \mathbf{Alt}(n)$ is decidable in coNEXPTIME (Theorem 6 of the source).

## Sources

C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 1, pp. 455–460, Section 2, pp. 460–462, Section 4, pp. 465–468, and Section 5, pp. 468–474, for the statements and their proofs; Section 7, p. 481, Theorem 6. The preprint [arXiv:1509.02060v1](https://arxiv.org/abs/1509.02060v1) numbers the sections, results and formulas used here as the published version does.
