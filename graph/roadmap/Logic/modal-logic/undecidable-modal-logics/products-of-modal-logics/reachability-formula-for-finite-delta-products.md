# A formula for reaching a terminal state in finite δ-products

Let $M$ be a [counter machine](delta-products-with-a-k-component/counter-machines-with-terminal-states.md) with states $Q$, initial state $q_{\mathsf{ini}}$, terminal states $H$, counters $c_0, \dots, c_{N-1}$ and instruction sets $I_q$. Use the formulas of [δ-products](delta-products-of-modal-logics.md) with the abbreviations of the page on the [grid formula](delta-products-with-a-k-component/delta-product-grid-formula.md). Take the variables $\mathsf C^\circ_i$, $\mathsf C^\bullet_i$ ($i < N$) and $\mathsf S_q$ ($q \in Q$) and the formulas $\mathsf{do}^\circ(\alpha)$, $\mathsf{do}^\bullet(\alpha)$ and $\widehat{\mathsf S}_q$ of the page on the [run formula](delta-products-with-a-k-component/run-formula-of-a-counter-machine.md) of $M$, and two further variables $\mathsf B$ and $\mathsf P$. Let $\mathsf T = \bigvee_{q \in H} \mathsf S_q$.

The formula $\psi_M$ is the conjunction of the following formulas.

1. $\Diamond_h \delta$
2. $\Box_v (\Diamond_h \delta \vee \Box_h \neg \mathsf B)$
3. $\Box_h \bigl( \neg \mathsf T \to \Diamond_v (\mathsf B \wedge \Diamond_h \delta \wedge \Box_h \delta) \bigr)$
4. $\Box_h \Bigl( \delta \to \Bigl( \widehat{\mathsf S}_{q_{\mathsf{ini}}} \wedge \Box^+_v \bigl( \neg \mathsf P \wedge \bigwedge_{i < N} ( \neg \mathsf C^\circ_i \wedge \neg \mathsf C^\bullet_i ) \bigr) \Bigr) \Bigr)$
5. $\Box_h \bigvee_{q \in Q} \widehat{\mathsf S}_q$
6. $\Box_h \bigwedge_{q \in Q - H} \Bigl( \widehat{\mathsf S}_q \to \bigvee_{\langle \alpha, q' \rangle \in I_q} \bigl( \Box_h \widehat{\mathsf S}_{q'} \wedge \mathsf{do}^\circ(\alpha) \wedge \mathsf{do}^\bullet(\alpha) \bigr) \Bigr)$
7. $\Box_h \bigl( \neg \mathsf T \to \Box^+_v ( \Box_h \mathsf P \leftrightarrow ( \mathsf P \vee \delta ) ) \bigr)$
8. $\Box^+_v \Box_h ( \delta \to \neg \mathsf P )$

The first three formulas generate a sequence of diagonal points as long as no terminal state is reached. The variable $\mathsf B$ marks the rows that may be used, so that the vertical frame can be larger than the horizontal one. The variable $\mathsf P$ marks the diagonal points that were passed, and by the last formula no such point is reached again.

## Depends on

- [Delta-products of modal logics](delta-products-of-modal-logics.md)
- [Counter machines with terminal states](delta-products-with-a-k-component/counter-machines-with-terminal-states.md)
- [The grid formula for δ-products with a K component](delta-products-with-a-k-component/delta-product-grid-formula.md)
- [Lossy and insertion-error counter formulas](delta-products-with-a-k-component/lossy-and-insertion-error-counter-formulas.md)
- [The run formula of a counter machine](delta-products-with-a-k-component/run-formula-of-a-counter-machine.md)

## Proof depends on

None.

## Expansion

A good expansion compares the formula with the one that the source sketches for its Theorem 3.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, <https://doi.org/10.1007/s11225-015-9647-7>, in the numbering of arXiv:1509.02060v1, Section 5, proof of Theorem 3 (not read; unverified), for a modification of this kind of the run formula.

The formula given here is defined here.
