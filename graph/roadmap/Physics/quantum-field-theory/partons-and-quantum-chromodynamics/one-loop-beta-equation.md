# The one-loop coupling solves the truncated beta equation

**Theorem.** Fix $n_f\in\mathbb N$ and $\Lambda>0$. Write $A(s)=\alpha_s(s)$ for the one-loop coupling at **squared** scale $s>\Lambda^2$. Then $A$ is smooth on $(\Lambda^2,\infty)$ and for every such $s$,

$$
s\,A'(s)=-b_0(n_f)A(s)^2.
$$

Thus, for any reference momentum $Q_*>0$, the derivative of $t\mapsto A(Q_*^2e^t)$ is $-b_0(n_f)A(Q_*^2e^t)^2$ wherever $Q_*^2e^t>\Lambda^2$. This is a statement about the explicit one-loop function, not the untruncated quantum beta function.

## Derivation

Write $L(s)=\ln(s/\Lambda^2)$. On the stated open ray $L(s)>0$, $L'(s)=1/s$, and $b_0(n_f)\ne0$. Taking the derivative of $1/(b_0(n_f)L(s))$ and multiplying by $s$ gives the equation. Smoothness follows on the same domain from the smoothness of the logarithm and reciprocal away from their singularities. No endpoint value is assigned.

## Depends on

- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [One-loop beta coefficient for three colors](one-loop-beta-coefficient.md)

## Proof depends on

- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [One-loop beta coefficient for three colors](one-loop-beta-coefficient.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md)

## Sources

- Particle Data Group, [*Quantum Chromodynamics* (2024)](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-qcd.pdf), §9.1.1, Eq. (9.3) and the fixed-flavor solution just after Eq. (9.4).
- A. Deur, S. J. Brodsky and G. F. de Téramond, [*The QCD Running Coupling*](https://slac.stanford.edu/pubs/slacpubs/16250/slac-pub-16448.pdf), §3.2, Eqs. (3.13)–(3.17).
