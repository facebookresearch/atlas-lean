# The 1:2:3 rescaled TASEP height function

Use TASEP on $\mathbb Z$, with each particle attempting its jump to the right at rate $1$ and jumping only when its destination is empty. Write $X_s(k)$ for the positions in decreasing order indexed by $k\in\mathbb Z$, allowing inactive particles at $\pm\infty$ for one-sided data, and $X_s^{-1}(u)=\min\{k:X_s(k)\le u\}$ for the label of the rightmost particle at or to the left of $u$. The particle-relative integer height in (2.1) is

$$
h_s^{\mathrm{rel}}(z)=-2\bigl(X_s^{-1}(z-1)-X_0^{-1}(-1)\bigr)-z,\qquad z\in\mathbb Z.
$$

This fixes $h_0^{\mathrm{rel}}(0)=0$. For the evolution from a prescribed initial height with the same slopes, use $h_s(z)=h_s^{\mathrm{rel}}(z)+c$ with the initial height offset $c=h_0(0)$, held fixed during the microscopic evolution. The offset may depend on the initial profile and on the scaling parameter. In either convention the integer increments satisfy $h_s(z+1)-h_s(z)=+1$ when $z$ is occupied and $-1$ when it is empty. At the times of independent rate-one Poisson clocks at $z\in\mathbb Z$, lower $h_s(z)$ by $2$ if it is a strict local maximum; otherwise leave it unchanged.

Use linear interpolation between consecutive integers for continuous spatial profiles. For the piecewise-constant upper semicontinuous version used for lower height cylinders, use $h_s(z)$ on the open cell $(z,z+1)$ and the maximum of the two adjacent cell values at each integer. For the particle-coordinate approximation of §3, the label convention is $X_0^{-1}(-1)=1$: label $1$ is the rightmost particle strictly to the left of $0$. This is a label convention, separate from the choice of height offset.

For $\varepsilon>0$, macroscopic time $t\ge0$ and position $x\in\mathbb R$, the **rescaled TASEP height** in the 1:2:3 normalization is

$$
h^\varepsilon(t,x)=\varepsilon^{1/2}\bigl[h_{2\varepsilon^{-3/2}t}(2\varepsilon^{-1}x)+\varepsilon^{-3/2}t\bigr].
$$

## Depends on

- [TASEP as the rate-one right-jump exclusion process](../../interacting-particle-systems/asymmetric-simple-exclusion-process-definition.md)
- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Independence of sigma-algebras](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Upper semicontinuous profiles, UC](../uc.md)

## Proof depends on

None.

## Expansion

Link the particle-to-height correspondence and the graphical construction of the integer-height evolution, including the sentinel and height-origin conventions in (2.1) and (3.3).

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, [DOI](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), [published PDF](https://par.nsf.gov/servlets/purl/10332314); §2, p. 120, for (2.1), the Poisson-clock evolution from a prescribed initial height, and linear interpolation; (3.1), p. 135, and the label convention (3.3), p. 136; §3.2, p. 140, for the piecewise-constant upper semicontinuous height extension; §3.5, p. 148, for the shifted height at the origin, and Remark 4.21, p. 164, for the shifted microscopic wedges.
