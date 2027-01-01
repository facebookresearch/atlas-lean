# Leading-logarithmic scale dependence of parton distributions

Feynman, Field and Fox make the hard-scattering inputs scale dependent through Mellin moments: the moments of the parton distributions at a scale $Q^2$ are a known matrix applied to the moments at a reference scale $Q_0^2$. They take the matrix from the QCD analysis of their Ref. 18; Sections III B–C use it without displaying its entries.

**Definition.** Let $i$ range over the nine constituent types $u, d, s, c, \bar u, \bar d, \bar s, \bar c$ and the gluon. For $Q^2,Q_0^2>0$ and moment indices $n$ for which the integrals converge, the scale-dependent distributions $G_i(x, Q^2)$, $0 < x \le 1$, have Mellin moments

$$
M_i(n, Q^2) = \int_0^1 x^{n}\, G_i(x, Q^2)\, dx ,
$$

and they evolve at leading logarithmic order if

$$
M_j(n, Q^2) = \sum_{i} M_i(n, Q_0^2)\, R_{ij}(n, Q^2, Q_0^2)
$$

for the evolution matrix $R$ of leading-order QCD with scale parameter $\Lambda$. The entries of $R$ are parameters here. For the incoming partons use the leading-order splitting functions with prefactor $\alpha_s(Q^2)/(2\pi)$ in the derivative with respect to $\ln Q^2$. Fragmentation functions $D_i^h(z, Q^2)$ evolve by the analogous formula with a different matrix.

**Source conventions.** Sections III B–C of Feynman, Field and Fox specify the moment convention and the order of the matrix indices. In Eqs. (3.4)–(3.5) the moments form a row vector: $M(Q^2)=M(Q_0^2)R$. The authors obtain the distributions by inverse Mellin transformation and choose the reference distributions at $Q_0^2=4\,\mathrm{GeV}^2$ to match data. For example, their input gluon distribution is $xG(x,Q_0^2)=(1+9x)(1-x)^4$ (p. 3325); this is a model input, not a QCD prediction. Eqs. (3.7)–(3.8) apply the same $z^n$ convention to the fragmentation moments and evolve them with a related but distinct matrix $\bar R$. The [leading-order coupling](leading-order-strong-coupling.md) corresponds to their Eq. (3.1) with the correction $C$ set to zero.

## Depends on

- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [Hard-scattering model of large-transverse-momentum hadron production](hard-scattering-model.md)
- [Leading-order splitting functions for parton distributions](leading-order-splitting-functions-for-parton-distributions.md): the incoming-parton kernel normalization, not the fragmentation matrix.

## Expansion

The moment matrix still requires the following steps.

- Evaluate the splitting functions on $x^n$ with the denominator plus prescription. Specify the domain of each moment, including the separate quark-number case. Distinguish a single quark or antiquark from a flavor pair and from the full singlet.
- Derive and solve the linear moment evolution equation for four active flavors. Give the entries of $R$ in terms of $\alpha_s(Q_0^2)/\alpha_s(Q^2)$, reconciling the output-first kernel indices with the row-vector convention in Eq. (3.5). Treat the fragmentation matrix separately.
- Establish the momentum and quark-number sum rules and their implications for $R$. Give conditions for Mellin inversion to recover the distributions and specify the sense of recovery.

## Sources

- R. P. Feynman, R. D. Field and G. C. Fox, [*Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets*](https://authors.library.caltech.edu/records/a8xmb-q6107), Physical Review D 18 (1978), 3320–3343, §III A, Eq. (3.1), pp. 3323–3324; §III B, Eqs. (3.4)–(3.5), pp. 3324–3325, for the nine constituent types, inverse Mellin transform and reference distributions; §III C, Eqs. (3.7)–(3.8), p. 3326.
- M. Miyama and S. Kumano, [*Numerical solution of $Q^2$ evolution equations in a brute-force method*](https://arxiv.org/abs/hep-ph/9508246v1), Computer Physics Communications 94 (1996), 185–215, arXiv version 1, [Eq. (1.1), p. 3](https://arxiv.org/pdf/hep-ph/9508246v1#page=3), [§2.1, Eqs. (2.1)–(2.7), pp. 5–6](https://arxiv.org/pdf/hep-ph/9508246v1#page=5), and [Appendices A–B, Eqs. (A.1), (A.3)–(A.4) and (B.1)–(B.2), p. 29](https://arxiv.org/pdf/hep-ph/9508246v1#page=29).
- G. Altarelli and G. Parisi, [*Asymptotic freedom in parton language*](https://doi.org/10.1016/0550-3213(77)90384-4), Nuclear Physics B 126 (1977), 298–318 (not read; unverified).
