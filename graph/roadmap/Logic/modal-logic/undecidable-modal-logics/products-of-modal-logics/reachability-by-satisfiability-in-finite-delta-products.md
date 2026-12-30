# Satisfiability in δ-products with a finite component expresses the reachability of a terminal state

Let $M$ be a [counter machine](delta-products-with-a-k-component/counter-machines-with-terminal-states.md) with terminal states $H$, and let $\psi_M$ be [its reachability formula](reachability-formula-for-finite-delta-products.md). Let $\mathfrak H_K$ and the $J$-fans be the frames defined on the page on [δ-products](delta-products-of-modal-logics.md).

1. Let $\mathfrak F_h$ and $\mathfrak F_v$ be unimodal frames, at least one of them finite. If $\psi_M$ is true at a point of a model based on $\mathfrak F_h \times^\delta \mathfrak F_v$, then $M$ has a finite [reliable run](delta-products-with-a-k-component/reliable-runs-of-counter-machines.md) that ends in a state of $H$.
2. Suppose that $M$ has a reliable run $\langle \langle q_n, \vec c(n) \rangle : n \le m \rangle$ with $q_m \in H$. Then for all $K, J \le \omega$ with $K, J \ge m + 1$ and every $J$-fan $\mathfrak F$, the formula $\psi_M$ is true at a point of a model based on $\mathfrak H_K \times^\delta \mathfrak F$.

So if $\mathcal C_h$ and $\mathcal C_v$ are classes of frames as in the theorem on [δ-products over finite frames](delta-products-over-finite-frames-are-not.md), then $\psi_M$ is satisfiable in $\mathcal C_h \times^\delta \mathcal C_v$ if and only if $M$ can reach a terminal state from its initial state with empty counters.

## Depends on

- [A formula for reaching a terminal state in finite δ-products](reachability-formula-for-finite-delta-products.md)
- [Delta-products of modal logics](delta-products-of-modal-logics.md)
- [Counter machines with terminal states](delta-products-with-a-k-component/counter-machines-with-terminal-states.md)
- [Reliable runs of a counter machine along an instruction sequence](delta-products-with-a-k-component/reliable-runs-of-counter-machines.md)

## Proof depends on

- [A formula for reaching a terminal state in finite δ-products](reachability-formula-for-finite-delta-products.md)
- [The run formula of a counter machine](delta-products-with-a-k-component/run-formula-of-a-counter-machine.md)
- [Lossy and insertion-error counter formulas](delta-products-with-a-k-component/lossy-and-insertion-error-counter-formulas.md)

## Expansion

A good expansion constructs the diagonal points and the counter values of a run from a model, and for the converse matches the increments of each counter with the later decrements.

## Related topics

- [Lossy and insertion-error counting in δ-product models](delta-products-with-a-k-component/lossy-and-insertion-error-counting.md): the same argument for the points of an infinite grid
- [K ×δ L is undecidable for every Kripke complete logic L with an ω-fan among its frames](delta-products-with-a-k-component/k-delta-l-is-undecidable.md): the case in which the horizontal logic is $\mathbf K$

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, <https://doi.org/10.1007/s11225-015-9647-7>, in the numbering of arXiv:1509.02060v1, Section 5, Theorem 3 with its proof (not read; unverified), for the reduction of reachability.

The statement given here and its proof are derived here.
