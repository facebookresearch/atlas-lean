# Reflection formula for Kenyon’s signed half-plane coupling kernel

On the unit lattice let $H=\{x+iy:x,y\in\mathbb Z,\ y>0\}$. Let $W_0,W_1,B_0,B_1$ be the coordinate parity classes $(0,0),(1,1),(1,0),(0,1)$ modulo $2$, respectively. Let $C_0$ be the whole-plane coupling kernel in Kenyon’s signed gauge. For each $j\in\{0,1\}$ and $v\in W_j\cap H$, there is a unique function $C_H(v,\cdot):(B_0\cup B_1)\cap H\to\mathbb C$ that tends to zero as $|w|\to\infty$ and, with values at black vertices outside $H$ set to zero, satisfies

$$C_H(v,u+1)+iC_H(v,u+i)-C_H(v,u-1)-iC_H(v,u-i)=\delta_v(u)$$

for every $u\in(W_0\cup W_1)\cap H$, where $\delta_v(u)$ is $1$ for $u=v$ and $0$ otherwise. For every $w\in(B_0\cup B_1)\cap H$, this function is given by

$$C_H(v,w)=C_0(v,w)-(-1)^j C_0(\overline v,w).$$

Here $\overline v$ is the reflection of the source across the real axis.

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [Fourier formula for the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-function.md)

## Proof depends on

- [Discrete analyticity and boundary data of Kenyon’s coupling function](kenyon-discrete-coupling-boundary-data.md)
- [Large-distance asymptotics of the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-asymptotics.md)

## Sources

- R. Kenyon, "Conformal invariance of domino tiling", Ann. Probab. 28 (2000), 759–795, doi:10.1214/aop/1019160260, arXiv:math-ph/9910002v1, Section 5.2, equations (4)–(5), pp. 13–14 of the author version.
