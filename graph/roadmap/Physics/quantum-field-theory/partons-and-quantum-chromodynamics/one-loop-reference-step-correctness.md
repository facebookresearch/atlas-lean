# Correctness of the one-loop reference step

The reference-step guard can be checked against the integration scale without solving a second differential equation.

**Theorem.** Fix an integral flavor count $0\le n_f\le16$, $b=b_0(n_f)$, and input $a_0>0$ at momentum $Q_0>0$. Set $\Lambda=Q_0\exp(-1/(2ba_0))$. For every target momentum $Q>0$, the reference step returns a value if and only if $Q>\Lambda$. In that case its output is exactly the fixed-flavor one-loop coupling $\alpha_s(Q^2)$ with integration scale $\Lambda$; at or below $\Lambda$ it returns no value.

## Proof idea

Eliminating the reference scale gives

$$
1+b a_0\ln(Q^2/Q_0^2)=b a_0\ln(Q^2/\Lambda^2).
$$

Since $ba_0>0$, this denominator is positive exactly when $Q>\Lambda$. On that branch it can be divided out, giving $a_0/(ba_0\ln(Q^2/\Lambda^2))=\alpha_s(Q^2)$. In particular the identity step $Q=Q_0$ returns $a_0$. A target just above the pole is in the mathematical domain but need not be in the perturbative regime.

## Depends on

- [One-loop beta coefficient for three colors](one-loop-beta-coefficient.md)
- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [Evolving a one-loop coupling from a reference measurement](one-loop-reference-step.md)

## Proof depends on

- [One-loop beta coefficient for three colors](one-loop-beta-coefficient.md)
- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [Evolving a one-loop coupling from a reference measurement](one-loop-reference-step.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md)

## Sources

- A. Deur, S. J. Brodsky and G. F. de Téramond, [*The QCD Running Coupling*](https://slac.stanford.edu/pubs/slacpubs/16250/slac-pub-16448.pdf), §3.2, Eqs. (3.15)–(3.17): the reference-scale and integration-scale forms of the same one-loop solution. The equivalence of the two domain tests follows from their equality above.
