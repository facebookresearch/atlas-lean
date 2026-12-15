# Brown representability for reduced cohomology theories

Let $\widetilde h^*$ be a reduced generalized cohomology theory on
based [CW complexes](../homotopy-theory/cw-complex.md) satisfying the wedge axiom for arbitrary wedges.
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
- Prove that for maps $f, g \colon \Sigma X \to K$ the induced maps satisfy $(f+g)^* = f^* + g^*$ (used without proof in Hatcher, §4.E, citing Lemma 4.60).
- Prove that for based CW complexes $X$ and $K$ the based suspension–loop adjunction gives a natural bijection $\langle\Sigma X,K\rangle\cong\langle X,\Omega K\rangle$ (used without proof in Hatcher, §4.3, pp. 396–397).

## Sources

- E. H. Brown, Jr., “Cohomology theories,” *Annals of Mathematics* **75** (1962), 467–484.
- J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974, Part III, §2, pp. 173–175, for the representing $\Omega$-spectrum, and §6, Remark 6.5.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 4E.1 and §4.F, for the based representing spaces and their $\Omega$-spectrum.
