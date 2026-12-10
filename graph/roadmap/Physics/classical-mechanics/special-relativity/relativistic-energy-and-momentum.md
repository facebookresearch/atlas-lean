# Relativistic energy and momentum of a particle

A particle of rest mass $m>0$ moving with velocity $\mathbf v$, $|\mathbf v|<c$, has momentum $\mathbf p = \gamma m\mathbf v$ and energy $E = \gamma mc^2$, with $\gamma = (1-|\mathbf v|^2/c^2)^{-1/2}$; these satisfy $E^2 - |\mathbf p|^2c^2 = m^2c^4$.

**Definition.** For $c>0$, $m>0$ and $\mathbf v\in\mathbb R^3$ with $|\mathbf v|<c$, set $\gamma = (1-|\mathbf v|^2/c^2)^{-1/2}$,

$$\mathbf p = \gamma m\mathbf v,\qquad E = \gamma mc^2.$$

**Properties.**

1. $E^2 - |\mathbf p|^2c^2 = m^2c^4$ and $\mathbf v = \mathbf pc^2/E$.
2. Low-speed expansion: $E = mc^2 + \tfrac12 m|\mathbf v|^2 + \tfrac38 m|\mathbf v|^4/c^2 + O(|\mathbf v|^6/c^4)$ as $|\mathbf v|\to0$.
3. Under the standard boost of [the boost page](time-dilation-length-contraction-and-simultaneity.md) with speed $u$, $|u|<c$, and $\gamma_u = (1-u^2/c^2)^{-1/2}$, the pair $(E/c,\mathbf p)$ transforms like $(ct, \mathbf r)$: $E' = \gamma_u(E - u\,p_x)$, $p'_x = \gamma_u(p_x - uE/c^2)$, $p'_y = p_y$, $p'_z = p_z$, where $E'$, $\mathbf p'$ are computed from the velocity seen in $S'$.

For light one uses $E = |\mathbf p|c$, the relation of item 1 with $m = 0$; it is not a consequence of the definition above, which requires $m > 0$, but of the electromagnetic momentum of a plane wave.

## Depends on

- [Time dilation, length contraction and the relativity of simultaneity](time-dilation-length-contraction-and-simultaneity.md)

## Proof depends on

- [Relativistic composition of velocities](relativistic-velocity-addition.md)
- [Time dilation, length contraction and the relativity of simultaneity](time-dilation-length-contraction-and-simultaneity.md)

## Expansion

Item 1 is $\gamma^2(1-|\mathbf v|^2/c^2) = 1$. Item 2 is the binomial series of $(1-x)^{-1/2}$ at $x = |\mathbf v|^2/c^2$. Item 3 uses the velocity transformation (collinear and transverse parts) together with the identity $\gamma(\mathbf v') = \gamma_u\gamma(\mathbf v)(1-uv_x/c^2)$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 15-8 and 15-9: [Chapter 15](https://www.feynmanlectures.caltech.edu/I_15.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 16-4 and 16-5: [Chapter 16](https://www.feynmanlectures.caltech.edu/I_16.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 17-4, Eqs. (17.10)–(17.12) (item 3, in units with $c = 1$): [Chapter 17](https://www.feynmanlectures.caltech.edu/I_17.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 34-9: [Chapter 34](https://www.feynmanlectures.caltech.edu/I_34.html).
- A. Einstein, Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?, *Annalen der Physik* 323 (1905) 639–641, [doi:10.1002/andp.19053231314](https://doi.org/10.1002/andp.19053231314).
