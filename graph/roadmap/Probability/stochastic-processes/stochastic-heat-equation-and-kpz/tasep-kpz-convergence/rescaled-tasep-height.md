# The 1:2:3 rescaled TASEP height function

Use TASEP on $\mathbb Z$, with each particle attempting its jump to the right at rate $1$ and jumping only when its destination is empty. Write $X_s(k)$ for the positions in decreasing order indexed by $k\in\mathbb Z$, allowing inactive particles at $\pm\infty$ for one-sided data, and $X_s^{-1}(u)=\min\{k:X_s(k)\le u\}$ for the label of the rightmost particle at or to the left of $u$. The particle-label convention for the integer height at time $s\ge0$ is

$$
h_s(z)=-2\bigl(X_s^{-1}(z-1)-X_0^{-1}(-1)\bigr)-z,\qquad z\in\mathbb Z.
$$

This convention fixes $h_0(0)=0$. Equivalently, the associated height dynamics has slopes $+1$ over occupied sites and $-1$ over unoccupied sites. At the times of independent rate-one Poisson clocks at $z\in\mathbb Z$, lower $h_s(z)$ by $2$ if it is a strict local maximum; otherwise leave it unchanged. Extend the integer heights by linear interpolation between consecutive integers for the continuous height profiles. In the projected cylinder formula the heights are instead extended constantly on each open lattice cell, with the endpoint values chosen to make the extension upper semicontinuous, as in §3.2.

For $\varepsilon>0$, macroscopic time $t\ge0$ and position $x\in\mathbb R$, the **rescaled TASEP height** in the 1:2:3 normalization is

$$
h^\varepsilon(t,x)=\varepsilon^{1/2}\bigl[h_{2\varepsilon^{-3/2}t}(2\varepsilon^{-1}x)+\varepsilon^{-3/2}t\bigr].
$$

## Depends on

- [TASEP as the rate-one right-jump exclusion process](../../interacting-particle-systems/asymmetric-simple-exclusion-process-definition.md)
- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Independence of sigma-algebras](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

None.

## Expansion

Link the particle-to-height correspondence and the graphical construction of the integer-height evolution, including the sentinel and height-origin conventions in (2.1) and (3.3).

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, [DOI](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), [published PDF](https://par.nsf.gov/servlets/purl/10332314); §2, (2.1) and the Poisson-clock and interpolation description, p. 120; (3.1), p. 135, the label convention (3.3), p. 136, and §3.2, p. 140, for the piecewise-constant extension.
