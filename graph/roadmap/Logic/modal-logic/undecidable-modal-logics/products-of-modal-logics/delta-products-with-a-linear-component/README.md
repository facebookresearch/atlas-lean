# δ-products with a linear component

Adding the diagonal constant $\delta$ to the product of a logic of linear orders with a Kripke complete logic that has an infinite fan among its frames gives an undecidable logic. If $L_h$ is a Kripke complete logic containing $\mathbf{K4.3}$, the source's name for the unimodal logic of strict linear orders, with $\langle \omega, < \rangle$ among its frames, and $L_v$ is a Kripke complete logic with an $\omega$-fan among its frames, then $L_h \times^\delta L_v$ is undecidable. In particular $\mathbf{K4.3} \times^\delta \mathbf{S5}$ and $\mathbf{K4.3} \times^\delta \mathbf K$ are undecidable, while $\mathbf{K4.3} \times \mathbf{S5}$ is decidable in 2EXPTIME.

- [Lₕ ×δ Lᵥ is undecidable for every Kripke complete Lₕ containing K4.3 with ⟨ω, <⟩ among its frames and every Kripke complete Lᵥ with an ω-fan among its frames](lh-delta-lv-is-undecidable-for-a-k4-3-component.md)
- [K4.3 ×δ S5 is undecidable](k4-3-delta-s5-is-undecidable.md)
- [K4.3 ×δ K is undecidable](k4-3-delta-k-is-undecidable.md)
- [The unimodal logic of strict linear orders](logic-of-strict-linear-orders.md)
- [Every frame for a Kripke complete logic containing K4.3 with ⟨ω, <⟩ among its frames is transitive and weakly connected](frames-for-k4-3-are-transitive-and-weakly-connected.md)
- [The grid formula for δ-products with a linear component](linear-grid-formula.md)
- [Grid generation in δ-products with a transitive and weakly connected horizontal component](grid-generation-with-a-linear-component.md)
- [Horizontal next-time for persistent formulas along the grid of a linear component](horizontal-next-time-for-persistent-formulas.md)
- [The persistence formula of a counter machine](persistence-formula-of-a-counter-machine.md)
- [Lossy and insertion-error counter formulas for a linear component](linear-counter-formulas.md)
- [Lossy and insertion-error counting in δ-product models with a linear component](linear-lossy-and-insertion-error-counting.md)
- [The run formula of a counter machine for a linear component](linear-run-formula-of-a-counter-machine.md)
- [A model of the linear grid and run formulas yields lossy and insertion-error runs along one instruction sequence](linear-run-emulation.md)
- [An infinite reliable run gives a model of the linear grid and run formulas on the δ-product of ⟨ω, <⟩ with any ω-fan](soundness-of-the-linear-run-formula.md)

The proof reduces the non-termination of counter machines to satisfiability, as for a $\mathbf K$ component. A formula generates an $\omega \times \omega$ grid whose horizontal coordinates form an increasing chain in the linear component. As the horizontal relation is transitive, the horizontal box acts as a next-time operator only on formulas that persist along the chain, so each counter is represented by a pair of persistent variables. For one instruction sequence, the formulas encode a lossy run, whose counters may spontaneously decrease, and an insertion-error run, whose counters may spontaneously increase; a reliable run exists exactly when both faulty runs do. Conversely, a non-terminating machine gives a model on the δ-product of $\langle \omega, < \rangle$ with an $\omega$-fan. The pages on counter machines, their reliable, lossy and insertion-error runs, the problem CM non-termination and the faulty approximation of reliable runs are in the folder [δ-products with a K component](../delta-products-with-a-k-component/README.md).

## Sources

C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 1, pp. 455–460, and Section 2, pp. 460–462, for the definitions; Section 6, pp. 475–480, for the statements and their proofs. The preprint [arXiv:1509.02060v1](https://arxiv.org/abs/1509.02060v1) numbers the sections, results and formulas used here as the published version does.
