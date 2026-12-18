# Fluxoid quantization along a current-free loop

If a nowhere-vanishing wave function carries zero probability current at every point of a closed loop, the circulation of the vector potential around the loop is an integer multiple of $2\pi\hbar/q$, the integer being the winding number of the wave function along the loop.

**Theorem.** Let $d\ge2$, $U\subseteq\mathbb R^d$ open, $m,\hbar>0$ and $q\ne0$. Let $\psi:U\to\mathbb C\setminus\{0\}$ be continuously differentiable and $A:U\to\mathbb R^d$ continuous, and let

$$
J=\frac\hbar m\operatorname{Im}\big(\overline\psi\,\nabla\psi\big)-\frac qm\,A\,|\psi|^2
$$

be the static probability current. Let $\gamma:[0,1]\to U$ be a piecewise continuously differentiable closed curve with $J(\gamma(s))=0$ for all $s$. Then

$$
\oint_\gamma A\cdot d\ell=\frac{2\pi\hbar}q\,w,
$$

where $w\in\mathbb Z$ is the winding number about $0$ of the closed curve $\psi\circ\gamma$ in
$\mathbb C\setminus\{0\}$. In dimension three, suppose $A$ agrees on $U$ with a $C^1$ field $A'$ on
an open set $V\supseteq U$. Let $r_i:[0,1]^2\to V$ be finitely many $C^2$ patches, with the squares
given their standard orientation. Pair the interior edges so that their parametrisations agree after
$s\mapsto 1-s$. Assume $\gamma$ is injective on $[0,1)$ and that a finite subdivision of $[0,1]$
identifies its successive arcs with all the unpaired edges, each once in its induced orientation:
after affine rescaling of each subinterval, the arc is the edge composed with a strictly increasing
$C^1$ map of $[0,1]$ fixing both endpoints. Then the flux, the sum over the patches of the integrals
of $(\nabla\times A')(r_i)\cdot(\partial_1r_i\times\partial_2r_i)$ over $[0,1]^2$, equals
$(2\pi\hbar/q)w$. The patches need not lie in $U$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 21-5 and 21-7 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S7)); the source writes the current of the superconducting wave function in terms of its phase, sets it to zero inside a ring, and obtains the quantization of the trapped flux.
