# Gallavotti–Cohen fluctuation theorem for reversible Anosov systems

For a dissipative time-reversible transitive Anosov diffeomorphism, the finite-time phase-space contraction $p_\tau$ satisfies an LDP under the SRB measure $\mu_+$ whose rate function obeys the exact odd-linear symmetry $\zeta(-p) - \zeta(p) = \langle\sigma\rangle_+\, p$.

Let $(M, \Phi, i)$ be a dissipative, time-reversible, topologically mixing $C^2$ Anosov diffeomorphism on a compact Riemannian manifold $M$, with unique SRB steady-state measure $\mu_+$, positive average contraction rate $\langle \sigma \rangle_+ = \int \sigma\, d\mu_+ > 0$, and dimensionless finite-time averaged entropy production $p_\tau$ over $\tau$ steps. Assume $\sigma$ is not cohomologous to a constant (so $p_\tau$ has nondegenerate fluctuations).

**Theorem (Gallavotti–Cohen, 1995).**

1. (Large deviation principle.) There exists $p^* > 1$ and a real-analytic, strictly convex large-deviation rate function $\zeta : (-p^*, p^*) \to [0, \infty)$ (vanishing uniquely at $p = 1$) such that the laws of $p_\tau$ under $\mu_+$ satisfy a large deviation principle at speed $\tau$ with rate function $\zeta$.

2. (Gallavotti–Cohen fluctuation symmetry.) For every $p \in (-p^*, p^*)$,

$$
\zeta(-p) - \zeta(p) = \langle \sigma \rangle_+\, p.
$$

Equivalently, for every $p \in (-p^*, p^*)$ and every $\delta > 0$, both the limit inferior and the limit superior as $\tau \to \infty$ of

$$
\frac{1}{\tau} \log \frac{\mu_+\big(p_\tau \in (p - \delta, p + \delta)\big)}{\mu_+\big(p_\tau \in (-p - \delta, -p + \delta)\big)}
$$

equal $\langle \sigma \rangle_+\, p + O(\delta)$.

This theorem quantifies the exponentially rare negative entropy-production fluctuations in deterministic chaotic nonequilibrium steady states.

The proof codes the system by a [time-reversible Markov pavement](time-reversible-markov-pavement-and-symbolic-code.md), reads the steady state as [a one-dimensional Gibbs state with a short-range interaction](srb-measure-as-a-short-range-gibbs-state.md), which gives [the large deviation principle of part 1](large-deviations-of-the-coded-entropy-production.md); it obtains the symmetry of part 2 from [the pairing of the coarse-grained weights under time reversal](pairing-the-coarse-grained-weights.md), whose ratio is the phase-space contraction because [time reversal exchanges the stable and unstable Jacobians](time-reversal-exchanges-the-jacobians.md), and carries that symmetry from the approximants to the steady state itself by [the comparison of the two](comparing-the-steady-state-with-its-approximants.md).

## Depends on

- [Time-reversible Anosov dynamical system and entropy production rate](time-reversible-anosov-nonequilibrium-steady-state.md): time-reversible Anosov diffeomorphism, SRB measure $\mu_+$, and $p_\tau$
- [Large deviation principle for a sequence of measures](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md): large deviation principle and rate function

## Proof depends on

- [Time reversal exchanges the stable and unstable Jacobians](time-reversal-exchanges-the-jacobians.md)
- [A time-reversible Markov pavement and its symbolic code](time-reversible-markov-pavement-and-symbolic-code.md)
- [The steady state as a short-range Gibbs state on the code](srb-measure-as-a-short-range-gibbs-state.md)
- [Large deviations of the entropy production of the coded chain](large-deviations-of-the-coded-entropy-production.md)
- [Pairing the coarse-grained weights under time reversal](pairing-the-coarse-grained-weights.md)
- [Comparing the steady state with its coarse-grained approximants](comparing-the-steady-state-with-its-approximants.md)
- [Gärtner–Ellis theorem (differentiable case)](../../../Probability/large-deviations/satisfies-ldp-of-tendsto-scaled-cgf.md): Gärtner–Ellis large deviation principle from the thermodynamic-formalism pressure

## Sources

- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in nonequilibrium statistical mechanics", *Physical Review Letters* 74 (1995), 2694–2697, [doi:10.1103/PhysRevLett.74.2694](https://doi.org/10.1103/PhysRevLett.74.2694).
- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in stationary states", *Journal of Statistical Physics* 80 (1995), 931–970, Theorem, [doi:10.1007/BF02179860](https://doi.org/10.1007/BF02179860); numbering of arXiv:chao-dyn/9501015v1: the fluctuation theorem of §7 and equation (7.3), whose error in the argument of the exponential the paper states to be independent of $p$ and of $\tau$.
- G. Gallavotti, "Reversible Anosov diffeomorphisms and large deviations", *Mathematical Physics Electronic Journal* 1 (1995), no. 1, 12 pp., accepted 3 May 1995; numbering of arXiv:chao-dyn/9501011v1: the fluctuation theorem of §2, equation (2.4), with the large deviation statement (2.6) that follows it and the $O(\tau^{-1})$ corollary of §4, the formal proof of the result first stated in the two papers above.
- G. Gentile, "Large deviation rule for Anosov flows" (the analogue for Anosov flows), *Forum Mathematicum* 10 (1998), 89–118, [doi:10.1515/form.10.1.89](https://doi.org/10.1515/form.10.1.89).
