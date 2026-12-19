# The torus-fixed CM point on $X_0(N)$

**Lemma (Cai–Shu–Tian, §1B, Example following Special case 2, p. 2534).** Let $K$ be an imaginary quadratic field of discriminant $D$ with ring of integers $\mathcal O_K$. Let $c,N$ be coprime positive integers, set $\Delta=Dc^2$ and $\mathcal O_c=\mathbb Z+c\mathcal O_K$, and suppose $a,b\in\mathbb Z$ satisfy $\gcd(N,a,b)=1$ and $a^2-4Nb=\Delta$. Fix a square root $\sqrt{\Delta}\in K$. Embed $K$ into the algebra $M_2(\mathbb Q)$ of two-by-two rational matrices by sending

$$\frac{\Delta+\sqrt{\Delta}}{2}\longmapsto\begin{pmatrix}(\Delta+a)/2&-1\\Nb&(\Delta-a)/2\end{pmatrix}.$$

Let $z$ be the fixed point of the resulting fractional linear action of $K^\times$ in the upper half-plane $\mathfrak H$. Then $z$ is the upper-half-plane root of $Nbz^2-az+1=0$. Identify $K$ with its image under the complex embedding sending $\sqrt{\Delta}$ to $i\sqrt{|\Delta|}$, of positive imaginary part. Indeed, $Nb>0$ and $Nbz=(a+i\sqrt{|\Delta|})/2$, so the displayed matrix has eigenvalue $Nbz+(\Delta-a)/2=(\Delta+i\sqrt{|\Delta|})/2$ on the column vector $(z,1)^T$. The quadratic equation gives $z^{-1}=a-Nbz=(a-\sqrt{\Delta})/2$ under this embedding. The lattices

$$\mathcal O_c=\mathbb Z+\mathbb Z z^{-1},\qquad \mathfrak N^{-1}=\mathbb Z+\mathbb Z N^{-1}z^{-1}$$

identify an invertible $\mathcal O_c$-ideal $\mathfrak N$ with $\mathcal O_c/\mathfrak N\cong\mathbb Z/N\mathbb Z$. The point of $X_0(N)(\mathbb C)$ represented by $z$ is the cyclic isogeny $\mathbb C/\mathcal O_c\to\mathbb C/\mathfrak N^{-1}$. In fact, the lattices in the modular uniformization are $\mathbb Z+\mathbb Z z$ and $N^{-1}\mathbb Z+\mathbb Z z$; multiplying both by $z^{-1}$ gives the two lattices above.

## Depends on

- [Complex points of $X_0(N)$ as cyclic $N$-isogenies](complex-points-of-x0-n-as-cyclic-isogenies.md)

## Sources

- L. Cai, J. Shu and Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra & Number Theory 8 (2014), no. 10, 2523–2572, [doi:10.2140/ant.2014.8.2523](https://doi.org/10.2140/ant.2014.8.2523): §1B, Example following Special case 2, p. 2534, for the embedding, fixed-point equation, and lattice identification.
