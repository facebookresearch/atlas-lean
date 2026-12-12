# Goldwasser–Kalai–Rothblum: doubly-efficient interactive proofs for shallow circuits

Goldwasser, Kalai and Rothblum gave interactive proofs for logspace-uniform circuits of size S and depth d in which the verifier runs in time n·poly(d, log S), while the honest prover runs in time polynomial in the circuit size.

**Theorem (Goldwasser–Kalai–Rothblum, 2015).** Let $L$ be decided by a family of Boolean circuits $C_n$ of fan-in two, size $S(n) \ge n$ and depth $d(n) \ge 1$, layered so that wires connect consecutive layers, and logspace-uniform: a deterministic Turing machine using space $O(\log S(n))$ outputs the description of $C_n$ on input $1^n$. Then $L$ has a public-coin interactive proof with perfect completeness and soundness error at most $1/2$ in which, on inputs $x$ of length $n$:

1. the verifier runs in time $n \cdot \mathrm{poly}(d(n), \log S(n))$ and space $O(\log S(n))$, and in time $\mathrm{poly}(d(n), \log S(n))$ if it is given oracle access to the low-degree extension of $x$ over the protocol's field;
2. the number of rounds and the communication are $d(n) \cdot \mathrm{polylog}(S(n))$;
3. the honest prover runs in time $\mathrm{poly}(S(n))$.

In particular (Corollary 1.2 of the source), every language in logspace-uniform $\mathrm{NC}$ has such an interactive proof with verifier time $n \cdot \mathrm{polylog}(n)$ and prover time $\mathrm{poly}(n)$.

## Expansion

Work over a field $\mathbb{F}$ of size $\mathrm{poly}(S)$ (large enough that the sum-check and line-restriction errors, summed over all rounds, are at most $1/2$) and let $\tilde V_i$ be the multilinear extension of the gate values on layer $i$. A claim about $\tilde V_i$ at a point is reduced, by a sum-check over $O(\log S)$ variables, to claims about $\tilde V_{i+1}$ at two points and about the low-degree extensions $\widetilde{\mathrm{add}}_i$, $\widetilde{\mathrm{mult}}_i$ of the wiring predicates at one point; the two points are combined into one along a line. After $d$ layers, the final claim is about the low-degree extension of the input $x$ at one point, which the verifier evaluates in time $n \cdot \mathrm{poly}(\log S)$ directly, or with one oracle query. The wiring claims are where uniformity enters: GKR first prove the theorem for circuits whose wiring extensions can be evaluated in time $\mathrm{poly}(d, \log S)$, and then show that for logspace-uniform circuits these evaluations can be delegated to the prover by a further interactive proof, applying the first stage to a circuit of size $\mathrm{poly}(S)$ and depth $\mathrm{polylog}(S)$ that computes the wiring extensions (obtained from the logspace machine generating $C_n$). The bootstrap adds only $\mathrm{poly}(d, \log S)$ verifier time and $\mathrm{polylog}(S)$ communication per wiring claim, which preserves the stated bounds.

Key unstated prerequisites needed before this node is ready for formalization:

- The sum-check protocol and multilinear extensions over a finite field, with error accounting over all rounds.
- Layered arithmetization of Boolean circuits and line-based reduction of two evaluation claims to one.
- Evaluation of the low-degree extension of the input, and bootstrapping from circuits with efficiently evaluable wiring extensions to logspace-uniform circuits.

## Depends on

None.

## Proof depends on

- [The sum-check protocol](the-sum-check-protocol.md)

## Sources

- S. Goldwasser, Y. T. Kalai and G. N. Rothblum, "Delegating computation: interactive proofs for muggles", Journal of the ACM 62(4) (2015), Article 27, [doi:10.1145/2699436](https://doi.org/10.1145/2699436) (§1.1, Theorem 1.1 (verifier time $n \cdot \mathrm{poly}(d, \log S)$, communication $d \cdot \mathrm{polylog}(S)$, space $O(\log S)$) and Corollary 1.2 (logspace-uniform $\mathrm{NC}$)).
