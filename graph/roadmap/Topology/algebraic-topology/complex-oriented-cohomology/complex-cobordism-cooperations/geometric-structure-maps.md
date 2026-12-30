# Geometric structure maps for complex cobordism cooperations

Let $u$ and $m$ be the unit and multiplication of $MU$. Put $A=\pi_*MU$
and $\Gamma=\pi_*(MU\wedge MU)$. Write $\eta_L,\eta_R:A\to\Gamma$
for the maps induced by $1\wedge u$ and $u\wedge 1$, respectively.
Then $\Gamma$ is free, hence flat, over $A$ via $\eta_L$.

Use the right action via $\eta_R$ on the first copy of $\Gamma$ and
the left action via $\eta_L$ on the second. The external product followed
by multiplication of the two middle factors induces an isomorphism

$$
\Gamma\otimes_A\Gamma
\xrightarrow{\ \cong\ }\pi_*(MU\wedge MU\wedge MU).
$$

With this identification, the following maps make $(A,\Gamma)$ a flat
graded Hopf algebroid:

- the two units $\eta_L,\eta_R$;
- the counit $\epsilon:\Gamma\to A$ induced by $m$;
- the coproduct $\Delta:\Gamma\to\Gamma\otimes_A\Gamma$ induced by inserting the unit in the middle, $1\wedge u\wedge 1$;
- the conjugation $c:\Gamma\to\Gamma$ induced by interchanging the two factors.

This means that for every graded-commutative ring $R$, degree-preserving
ring maps $A\to R$ are the objects and maps $\Gamma\to R$ the arrows
of a groupoid. The two units give source and target. The counit,
coproduct and conjugation give identities, composition of composable
arrows and inverses, respectively.

## Depends on

- [Complex cobordism](../complex-cobordism.md)
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Groupoid](../../../../CategoryTheory/examples-of-categories/groupoids-and-connected-categories/groupoid.md)

## Proof depends on

- [Polynomial generators for the homology of complex cobordism](polynomial-generators.md), for freeness over the left unit.
- [Projective semimodules are flat](../../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/projective-semimodules-are-flat.md)
- [Finite spectra](../../stable-homotopy-theory/finite-spectra.md), for the cell induction in the tensor product comparison before passage to direct limits.

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), AMS Chelsea, 2nd ed., revision of 29 April 2026, Lemma 2.2.7 and Proposition 2.2.8 with the intervening construction (pp. 50–51), applied to $MU$ after (4.1.10) on p. 107; Definition A1.1.1 (pp. 303–304) for the groupoid convention.
