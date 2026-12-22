# A positive one-loop solution determines its scale

A positive solution of the fixed-flavor one-loop equation has one integration scale on its entire interval, including any endpoints at which it is continuous.

**Theorem.** Fix $0\le n_f\le16$ integral, $b=b_0(n_f)$ and a reference momentum $Q_*>0$. Use the dimensionless coordinate $t=\ln(Q^2/Q_*^2)$. Let $I\subseteq\mathbb R$ be an interval with nonempty interior and $a:I\to(0,\infty)$ be continuous on $I$ and differentiable on its interior. If $a'(t)=-b\,a(t)^2$ for every interior point, there is a unique $\Lambda>0$ such that **for every** $t\in I$, with $Q=Q_*e^{t/2}$, one has $Q>\Lambda$ and $a(t)=\alpha_s(Q^2)$ for the one-loop coupling with parameters $(n_f,\Lambda)$.

## Recovering the scale

Set $h(t)=t-1/(b\,a(t))$. Positivity of $b$ and $a$ makes $h$ continuous on $I$, with derivative zero in the interior. For any two distinct points of $I$, apply the mean value theorem on the closed segment between them. Thus $h$ has a single value $c$, including at any endpoints belonging to $I$. Also $t-c=1/(b\,a(t))>0$ pointwise. Set $\Lambda=Q_*e^{c/2}$; then $\ln(Q^2/\Lambda^2)=t-c$ and substitution gives the claimed coupling. Conversely any admissible $\Lambda$ satisfies $2\ln(\Lambda/Q_*)=h(t)$ at even one point of $I$, so is unique.

The pole coordinate $c$ can equal an *excluded* left endpoint of $I$; it need not lie strictly below the infimum. The zero solution is not positive and determines no such scale.

## Depends on

- [One-loop beta coefficient for three colors](one-loop-beta-coefficient.md)
- [Leading-order effective strong coupling](leading-order-strong-coupling.md)

## Proof depends on

- [One-loop beta coefficient for three colors](one-loop-beta-coefficient.md)
- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Sources

- A. Deur, S. J. Brodsky and G. F. de Téramond, [*The QCD Running Coupling*](https://slac.stanford.edu/pubs/slacpubs/16250/slac-pub-16448.pdf), §3.2, Eqs. (3.13)–(3.17): integration of the truncated equation and recovery of $\Lambda$ from one reference value. The interval and endpoint conditions above spell out the mean-value argument for that integration.
- Particle Data Group, [*Quantum Chromodynamics* (2024)](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-qcd.pdf), §9.1.1, Eq. (9.3) and the positive branch after Eq. (9.4).
