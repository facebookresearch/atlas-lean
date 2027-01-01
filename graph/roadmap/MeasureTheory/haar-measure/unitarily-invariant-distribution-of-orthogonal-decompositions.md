# Unitarily invariant distribution of orthogonal decompositions

Orthogonal decompositions of a finite-dimensional complex Hilbert space with prescribed dimensions are drawn at random by rotating a fixed reference decomposition by a Haar-random unitary.

Let $\mathcal H$ be a complex Hilbert space of finite dimension $D \ge 1$ and $d_1, \dots, d_n \ge 1$ integers with $d_1 + \dots + d_n = D$. An orthogonal decomposition of $\mathcal H$ with dimensions $(d_\nu)$ is a family $\mathcal D = (\mathcal H_1, \dots, \mathcal H_n)$ of mutually orthogonal subspaces with $\dim \mathcal H_\nu = d_\nu$, so that $\mathcal H = \mathcal H_1 \oplus \dots \oplus \mathcal H_n$. The unitary group $U(\mathcal H)$ acts on these decompositions by $U \cdot \mathcal D = (U\mathcal H_1, \dots, U\mathcal H_n)$, and the action is transitive.

Let $\mu$ be the [Haar](is-haar-measure.md) probability measure on the compact group $U(\mathcal H)$ and fix a reference decomposition $\mathcal D^0$ with dimensions $(d_\nu)$. The unitarily invariant distribution of orthogonal decompositions with dimensions $(d_\nu)$ is the law of the random decomposition $U \cdot \mathcal D^0$ for $U$ distributed according to $\mu$. It does not depend on the choice of $\mathcal D^0$: another reference decomposition is $V \cdot \mathcal D^0$ for some unitary $V$, and $U \mapsto UV$ preserves $\mu$. A property of decompositions has probability at least $p$ under this distribution when the set of $U$ for which $U \cdot \mathcal D^0$ has it has $\mu$-measure at least $p$.

## Depends on

- [Haar measure](is-haar-measure.md)

## Proof depends on

None.

## Sources

- J. von Neumann, "Proof of the ergodic theorem and the H-theorem in quantum mechanics", translated by R. Tumulka, *The European Physical Journal H* 35 (2010), 201–237; arXiv:1003.2133v2, §2.4 after Eq. (87) (all such systems arise from one of them by unitary transformations) and Appendix A.1, Eqs. (119)–(124) (the translation's numbering): the average over decompositions is the average over unitary matrices relating them to a reference frame, taken with respect to the invariant (Haar) averaging on the unitary group, which favours no reference frame. [doi:10.1140/epjh/e2010-00008-5](https://doi.org/10.1140/epjh/e2010-00008-5)
- S. Goldstein, J. L. Lebowitz, R. Tumulka and N. Zanghì, "Long-time behavior of macroscopic quantum systems", *The European Physical Journal H* 35 (2010), 173–200; arXiv:1003.2129v2, footnote 9, p. 9: the uniform distribution over orthogonal decompositions with given dimensions is an image of Haar measure on the unitary group. [doi:10.1140/epjh/e2010-00007-7](https://doi.org/10.1140/epjh/e2010-00007-7)
