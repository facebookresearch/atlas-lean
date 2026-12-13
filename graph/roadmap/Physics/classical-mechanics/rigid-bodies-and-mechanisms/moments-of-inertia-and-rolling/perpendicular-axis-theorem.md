# Perpendicular-axis theorem for a plane lamina

For a finite mass distribution with finite second moment lying in the plane $z=0$, the moment of inertia about the $z$-axis is the sum of the moments about the $x$- and $y$-axes: $I_z = I_x + I_y$.

Let $\mu$ be a finite positive Borel measure on $\mathbb R^3$ (the mass distribution) with $\int |\mathbf r|^2\,d\mu < \infty$, and define

$$I_x = \int (y^2+z^2)\,d\mu,\qquad I_y = \int (x^2+z^2)\,d\mu,\qquad I_z = \int (x^2+y^2)\,d\mu.$$

In general $I_x + I_y - I_z = 2\int z^2\,d\mu \ge 0$. Hence $I_z = I_x + I_y$ if and only if $\mu$ is concentrated on the plane $z = 0$ (that is, $\mu(\{z\ne0\})=0$).

## Remarks

The source's claims beyond the statement above. Tong, §5.4.2 (pp. 82–85), “A Disc”: “A uniform disc has radius $a$ and mass $M = \pi\rho a^2$.” “We start with an axis of rotation through the centre, perpendicular to the plane of the disc. […] The moment of inertia is then […] $= \frac{1}{2}Ma^2$”. “We can also look at an axis rotation that passes through the centre of the disc but, this time, lies within the plane of the disc. […] The moment of inertia is now […] $= \frac{1}{4}Ma^2$”.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 19-3: [Chapter 19](https://www.feynmanlectures.caltech.edu/I_19.html).
- D. Tong, *Dynamics and Relativity*, [lecture notes](https://davidtong.org/pdfs/teaching/dynamics-and-relativity/dynrel.pdf), University of Cambridge, §5.4.2 ("A Disc"): the disc values $\tfrac12 Ma^2$ and $\tfrac14 Ma^2$ and the perpendicular axis theorem $I_z = I_x + I_y$ for a lamina.
