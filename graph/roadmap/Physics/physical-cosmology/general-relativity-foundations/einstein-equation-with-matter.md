# Einstein field equation with matter and cosmological constant

A Lorentzian metric and a stress-energy tensor solve the Einstein equation when their curvature and matter terms balance as tensors, not just in one chosen coordinate system.

Let $(M,g)$ be a smooth four-dimensional spacetime of signature $(-,+,+,+)$. Write $\mathcal G$ for its [Einstein tensor](einstein-tensor.md), using the [spacetime Ricci convention](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md) for the Levi-Civita connection. Let $T$ be a smooth symmetric covariant two-tensor (the stress-energy tensor), $\Lambda\in\mathbb R$ a constant, and $\kappa=8\pi G/c^4$, where $G>0$ is Newton's constant and $c>0$ is the speed of light.

The pair $(g,T)$ **satisfies the Einstein field equation** with cosmological constant $\Lambda$ precisely when the following equality of tensors holds at every point of $M$:

$$
\mathcal G_{ab}+\Lambda g_{ab}=\kappa T_{ab}.
$$

This is a condition on the pair, not an assertion of existence or uniqueness for prescribed matter.

## Depends on

- [Spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md)
- [Lorentzian metric](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci curvature of a spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md)
- [Metric trace on spacetime](spacetime-metric-trace.md)
- [Scalar curvature of a spacetime](spacetime-scalar-curvature.md)
- [Einstein tensor of a spacetime](einstein-tensor.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above.

- **Trace.** With $S$ the scalar curvature and $\tau=\operatorname{tr}_g T$, the trace equation is $S+\kappa\tau=4\Lambda$ (Ellis et al., §3, Eq. (18) and the paragraph following (19)).
- **Trace reversal.** Kunduri and Lucietti (§§2.2–2.3, Eq. (15)) use a unit coefficient for the matter tensor. In four spacetime dimensions their $n$ is $2$, and their equation reads $\mathrm{Ric}_{ab}=\Lambda g_{ab}+T_{ab}-\tfrac12\tau g_{ab}$ in that normalization.
- **Vacuum.** For $T=0$ the four-dimensional field equation takes the form $\mathrm{Ric}=\Lambda g$, with $S=4\Lambda$. Frolov, Krtouš and Kubizňák (§3.2, Eqs. (3.12)–(3.13) and (3.17)) give vacuum solutions with nonzero $\Lambda$. For $\Lambda=0$ the vacuum equation is Ricci flatness, $\mathrm{Ric}=0$ (Dafermos, Holzegel and Rodnianski, §1, Eq. (2)).

## Sources

- G. F. R. Ellis, H. van Elst, J. Murugan and J.-P. Uzan, *On the trace-free Einstein equations as a viable alternative to general relativity*, Classical and Quantum Gravity 28 (2011), 225007. Numbering follows [arXiv:1008.1196v2](https://arxiv.org/abs/1008.1196v2), §2, Eq. (1) (standard field equation with $8\pi G/c^4$), and §3, pp. 4–5, Eqs. (18)–(19) and the discussion after (19).
- H. K. Kunduri and J. Lucietti, *Classification of near-horizon geometries of extremal black holes*, Living Reviews in Relativity 16 (2013), 8. Numbering follows [arXiv:1306.2517v2](https://arxiv.org/abs/1306.2517v2), §2.2, p. 12 (dimension notation), and §2.3, Eq. (15) (spacetime equation before taking the near-horizon limit).
- V. P. Frolov, P. Krtouš and D. Kubizňák, *Black holes, hidden symmetries, and complete integrability*, Living Reviews in Relativity 20 (2017), 6. Numbering follows [arXiv:1705.05482v3](https://arxiv.org/abs/1705.05482v3), §3.2, pp. 43–44, Eqs. (3.12)–(3.13) and (3.17), and Appendix A.1 (sign conventions).
- M. Dafermos, G. Holzegel and I. Rodnianski, *The linear stability of the Schwarzschild solution to gravitational perturbations*, Acta Mathematica 222 (2019), 1–214. Numbering follows [arXiv:1601.06467v1](https://arxiv.org/abs/1601.06467v1), §1, Eq. (2).
- David Tong, *General Relativity*, [chapter 4](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S4.html), University of Cambridge lecture notes, §4.5.2, Eq. (4.193) (the Einstein equation with matter and cosmological constant, in units with $c = 1$), and §4.1.1 (the prefactor $c^3/16\pi G$ of the action).
- Leonard Susskind and André Cabannes, [*General Relativity: The Theoretical Minimum*](https://www.hachettebookgroup.com/titles/leonard-susskind/general-relativity/9781541601789/), Basic Books, 2023.
