# Brown representability for reduced cohomology theories

Let $\widetilde h^*$ be a reduced generalized cohomology theory on
based CW complexes satisfying the wedge axiom for arbitrary wedges.
It has a representing sequential $\Omega$-spectrum of spaces $E_m$. For each
integer $q$ and $m\geq \max(0,-q)$, there are natural isomorphisms

$$
\widetilde h^q(X)\cong [\Sigma^m X,E_{m+q}]_*,
$$

where the right side consists of based homotopy classes of maps of
spaces. The identifications are compatible with suspension. The
comparison of models regards this representing object as a spectrum in $\mathrm{Sp}$.

## Proof sketch

Brown's representability theorem for based spaces gives representing
spaces $E_q$ for the individual degrees. The suspension isomorphisms and
the suspension-loop adjunction identify the functors represented by $E_q$
and $\Omega E_{q+1}$. Applying the natural identifications and their
inverses to the two identity maps produces mutually inverse maps
$E_q\rightleftarrows\Omega E_{q+1}$ in the homotopy category. Their adjoints give the structure
maps of an $\Omega$-spectrum representing the graded theory.

## Depends on

- [Reduced generalized cohomology theories](generalized-cohomology.md)
- [Sequential spectra of based spaces](sequential-spectra.md)
- [Sequential and symmetric models of spectra](sequential-spectrum-comparison.md)
- [CW complexes](../homotopy-theory/cw-complex.md)

## Proof depends on

- [Degreewise Brown representability](degreewise-brown-representability.md)

## Expansion

- Prove that each $\widetilde h^n$ satisfies the Mayer–Vietoris axiom, from the Mayer–Vietoris exact sequences of the theory (Hatcher, §4.E, p. 449).
- Prove that for maps $f, g \colon \Sigma X \to K$ the induced maps satisfy $(f+g)^* = f^* + g^*$ (Hatcher, §4.E, Lemma 4.60).
- Prove that for based CW complexes $X$ and $K$ the based suspension–loop adjunction gives a natural bijection $\langle\Sigma X,K\rangle\cong\langle X,\Omega K\rangle$ (used without proof in Hatcher, §4.3, pp. 396–397).
- Prove that each $\widetilde h^n$ satisfies the homotopy and wedge axioms (Hatcher, 2002, §4.E, proof of Theorem 4E.1, p. 452).
- Prove that the maps $\varepsilon_n\colon K_n\to\Omega K_{n+1}$ corresponding to the suspension isomorphisms $\widetilde h^n(X)\cong\widetilde h^{n+1}(\Sigma X)$ under the representations $\widetilde h^n(X)=\langle X,K_n\rangle$ are weak homotopy equivalences, so that the $K_n$ form an $\Omega$-spectrum (Hatcher, 2002, §4.E, proof of Theorem 4E.1, pp. 452–453).
- Prove that iterating the suspension–loop bijection identifies $\widetilde h^q(X)$ with $[\Sigma^mX,E_{m+q}]_*$ for every $m\ge\max(0,-q)$, compatibly with the suspension isomorphisms (not covered in Hatcher, 2002, §4.E, pp. 452–453).

## Sources

- E. H. Brown, Jr., “Cohomology theories,” *Annals of Mathematics* **75** (1962), 467–484.
- J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974, Part III, §2, pp. 173–175, for the representing $\Omega$-spectrum, and §6, Remark 6.5.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 4E.1 and §4.F, for the based representing spaces and their $\Omega$-spectrum.
