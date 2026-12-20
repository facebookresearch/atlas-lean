# $E_*$-Adams resolution

Fix a [spectrum](../../stable-homotopy-theory/spectra.md) $E$ and a spectrum $X$ for which the [generalized homology](../../stable-homotopy-theory/generalized-homology.md) $E_*(X)$ is a comodule over $E_*(E)$ and $\operatorname{Ext}_{E_*(E)}(E_*(S^0),E_*(X))$, abbreviated $\operatorname{Ext}(E_*(X))$, is defined. An $E_*$-Adams resolution for $X$ is a diagram of spectra $X_s$ and $K_s$ with maps $X_{s+1}\to X_s$ and $f_s\colon X_s\to K_s$ for all integers $s\ge 0$, with $X_0=X$, such that for every $s\ge 0$, including $s=0$:

(a) $X_{s+1}$ is the fiber of $f_s$.

(b) $E\wedge X_s$, a [smash product](../../stable-homotopy-theory/smash-product-of-spectra.md), is a retract of $E\wedge K_s$: there is $h_s\colon E\wedge K_s\to E\wedge X_s$ with $h_s\circ(E\wedge f_s)$ the identity of $E\wedge X_s$.

(c) $K_s$ is a retract of $E\wedge K_s$.

(d) For all $t\ge 0$ and all $u$, including $t=0$ and $u=0$, $\operatorname{Ext}^{t,u}(E_*(K_s))$ equals the [homotopy groups](../../stable-homotopy-theory/stable-homotopy-groups.md) $\pi_u(K_s)$ if $t=0$ and equals $0$ if $t>0$.

## Depends on

- [Spectra](../../stable-homotopy-theory/spectra.md)
- [Smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Stable homotopy groups](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [Generalized homology represented by a spectrum](../../stable-homotopy-theory/generalized-homology.md)
## Proof depends on

None.

## Expansion

- Define comodules over a Hopf algebroid (Ravenel, Appendix 1, Definition A1.1.2).
- Define $\operatorname{Ext}$ of comodules over a Hopf algebroid (Ravenel, Appendix 1, Definition A1.2.3).

## Sources

- Douglas C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://doi.org/10.1090/chel/347), 2nd ed., §2.2, Definition 2.2.1.
