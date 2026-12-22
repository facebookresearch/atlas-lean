# Radial Coulomb eigenvalues at fixed orbital index

For $\gamma>0$ and orbital index $\ell\ge0$, a number $E$ is an eigenvalue of the reduced radial Coulomb operator if some nonzero $u$ in its domain satisfies $A_\ell u=Eu$. Its eigenvalues are exactly

$$
E_n=-\left(\frac{\gamma}{2(n+1)}\right)^2,\qquad n=\ell,\ell+1,\ldots .
$$

The index $n$ starts at $\ell$ for this radial operator, so the lowest energy in this sector is $-\gamma^2/[4(\ell+1)^2]$.

## Depends on

- [Reduced radial Coulomb operator](reduced-radial-coulomb-operator.md)

## Proof depends on

- [Kummer reduction at negative radial energy](negative-energy-kummer-reduction.md)
- [Series coefficients of the origin-regular Coulomb solution](series-for-the-origin-regular-coulomb-solution.md)
- [Termination and square integrability at infinity](termination-and-square-integrability-at-infinity.md)
- [Virial theorem exclusion of nonnegative Coulomb eigenvalues](virial-exclusion-of-nonnegative-coulomb-eigenvalues.md)
- [Endpoint uniqueness and simplicity of Sturm–Liouville eigenvalues](sturm-liouville-endpoint-uniqueness-and-simplicity.md)

## Expansion

- Prove that every eigenvalue $E$ of the reduced radial Coulomb operator $A_\ell$ satisfies $E < 0$ (used without proof in Teschl, 2014, Section 10.4, p. 268, proof of Theorem 10.10).
- Prove that $A_\ell$ is in the limit-point case at $r = 0$ for $\ell > 0$ and in the limit-circle case at $r = 0$ with separated boundary condition $\lim_{r \downarrow 0}(u(r) - r u'(r)) = 0$ for $\ell = 0$ (Teschl, 2014, Section 10.4, p. 266, Theorem 10.9).
- Prove that for every $E < 0$, every eigenfunction $u \in D(A_\ell)$ with $A_\ell u = E u$ is a nonzero scalar multiple of the origin-regular Kummer series solution $x^{\ell+1} e^{-x/2} v(x)$ (Teschl, 2014, Section 9.2, p. 228, remark following Theorem 9.10).
- Prove that for $E < 0$, the condition $j = \gamma/(2\sqrt{-E}) - (\ell + 1) \in \mathbb{N}_0$ holds if and only if $E = -(\gamma/(2(n + 1)))^2$ for some integer $n \ge \ell$ (Teschl, 2014, Section 10.4, pp. 268–269, proof of Theorem 10.10, (10.64)).
- Prove the alternative ladder factorization $A_\ell = Q_\ell^* Q_\ell - c_\ell^2$ and $A_{\ell+1} = Q_\ell Q_\ell^* - c_\ell^2$ with $c_\ell = \gamma/(2(\ell + 1))$ (Teschl, 2014, Section 10.4, p. 270, Theorem 10.11).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=282), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, pp. 268–270, (10.64), the relation between the terminating index and the energy in the proof of Theorem 10.10, and the fixed-orbital-index point spectrum (10.74)–(10.75); §10.2, p. 259, Theorem 10.4, (10.13).

## Related topics

- [Hydrogen-like energy levels](../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-energy.md)
