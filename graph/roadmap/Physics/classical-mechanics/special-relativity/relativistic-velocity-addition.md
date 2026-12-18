# Relativistic composition of velocities

A uniform velocity $u$ along the boost axis in $S$ is seen in $S'$ as $u' = (u-v)/(1-uv/c^2)$; if $|u|\le c$ and $|v|<c$ then $|u'|\le c$, with $|u'|=c$ exactly when $|u|=c$.

Use the standard boost of [the boost page](time-dilation-length-contraction-and-simultaneity.md) with $c>0$, $|v|<c$. Let a particle move in $S$ along the $x$-axis as $x = x_0 + ut$ with $|u|\le c$. Then $1-uv/c^2>0$ and in $S'$ it moves uniformly along $x'$ with velocity

$$u' = \frac{u-v}{1-uv/c^2},\qquad 1-\frac{u'^2}{c^2} = \frac{(1-u^2/c^2)(1-v^2/c^2)}{(1-uv/c^2)^2}.$$

Consequently $|u'|\le c$, and $|u'| = c$ iff $|u| = c$. In rapidities, writing $u = c\tanh a$ and $v = c\tanh b$ for $|u|<c$, one has $u' = c\tanh(a-b)$.

For transverse motion: if a particle moves in $S'$ along the $y'$-axis with $x'=0$ and $y' = wt'$, then in $S$ its velocity is $(v,\, w/\gamma,\, 0)$.

## Expansion

Substitute $x = x_0+ut$ into the boost: $x' = \gamma(x_0 + (u-v)t)$ and $t' = \gamma((1-uv/c^2)t - vx_0/c^2)$, so $dx'/dt'$ is the stated constant. The identity for $1-u'^2/c^2$ is direct algebra, and its right side is nonnegative and vanishes iff $u^2 = c^2$. The rapidity form is the subtraction formula for $\tanh$. For transverse motion, $x'=0$ gives $x = \gamma vt'$, $t = \gamma t'$ and $y = y' = wt'$.

Statement prerequisites:

- [Time dilation, length contraction and the relativity of simultaneity](time-dilation-length-contraction-and-simultaneity.md)

Proof prerequisites:

- [Time dilation, length contraction and the relativity of simultaneity](time-dilation-length-contraction-and-simultaneity.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 16-3: [Chapter 16](https://www.feynmanlectures.caltech.edu/I_16.html).
- A. Einstein, Zur Elektrodynamik bewegter Körper, *Annalen der Physik* 322 (1905) 891–921, [doi:10.1002/andp.19053221004](https://doi.org/10.1002/andp.19053221004), §5 ("The composition of velocities" in the [English translation of 1923, e-text](https://www.fourmilab.ch/etexts/einstein/specrel/www/)): the collinear law, the transverse component $\sqrt{1 - v^2/c^2}\,w_\eta$, and the bound by $c$.
- D. Tong, *Dynamics and Relativity*, [lecture notes](https://davidtong.org/pdfs/teaching/dynamics-and-relativity/dynrel.pdf), University of Cambridge, §7.2.5, Eq. (7.9) and the bound $|u| < c$ that follows it, and §7.3.2 ("Rapidity"): composition of collinear boosts.
