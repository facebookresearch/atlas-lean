# Wigner's formula for the spin-j rotation matrix about the second axis

The matrix of a rotation by $\beta$ about the second axis, in the standard basis of spin $j$, has entries given by Wigner's finite sum of factorial ratios times powers of $\cos(\beta/2)$ and $\sin(\beta/2)$; for spin one-half it is the matrix $U_2(\beta)$.

**Theorem (Wigner).** Let $j\in\{0,\tfrac12,1,\tfrac32,\dots\}$ and let $V_j$ be a complex inner product space of dimension $2j+1$ with orthonormal basis $|m\rangle$, $m\in\{-j,-j+1,\dots,j\}$. Define operators (in units with $\hbar=1$) by $J_z|m\rangle=m|m\rangle$,

$$
J_\pm|m\rangle=\sqrt{(j\mp m)(j\pm m+1)}\;|m\pm1\rangle,
$$

where the right side is $0$ when $m\pm1$ is out of range, and $J_y=(J_+-J_-)/(2i)$. Then for $\beta\in\mathbb R$ and $m,m'\in\{-j,\dots,j\}$, with the convention $0^0=1$,

$$
\langle m'|e^{-i\beta J_y}|m\rangle=\sum_k\frac{(-1)^{k-m+m'}\sqrt{(j+m)!\,(j-m)!\,(j+m')!\,(j-m')!}}{(j+m-k)!\,k!\,(j-m'-k)!\,(k-m+m')!}\Big(\cos\frac\beta2\Big)^{2j-2k+m-m'}\Big(\sin\frac\beta2\Big)^{2k-m+m'},
$$

the sum running over the integers $k$ for which all four factorials in the denominator have nonnegative arguments; both exponents are then nonnegative integers.

For $j=\tfrac12$ the matrix is $U_2(\beta)$, with the basis ordered $m=\tfrac12,-\tfrac12$. For $j=1$, with the basis ordered $m=1,0,-1$, it is

$$
\begin{pmatrix}\frac{1+\cos\beta}2&-\frac{\sin\beta}{\sqrt2}&\frac{1-\cos\beta}2\\ \frac{\sin\beta}{\sqrt2}&\cos\beta&-\frac{\sin\beta}{\sqrt2}\\ \frac{1-\cos\beta}2&\frac{\sin\beta}{\sqrt2}&\frac{1+\cos\beta}2\end{pmatrix},
$$

which, at $-\beta$ in place of $\beta$, gives Feynman's spin-one table for a rotation of the coordinate system about the second axis. The signs of the off-diagonal entries depend on the phase convention of the basis; the one above makes the matrix elements of $J_\pm$ nonnegative.

## Depends on

None.

## Proof depends on

- [Spin-one-half rotation operators](spin-half-rotation-operator.md)

## Expansion

The standard route, which Feynman follows, builds spin $j$ out of $2j$ spins one-half: the symmetric subspace of $(\mathbb C^2)^{\otimes2j}$, with $|m\rangle$ the normalized symmetrization of $j+m$ up spins and $j-m$ down spins, carries the operators $J_z,J_\pm$ above as the sums of the one-spin operators, and $e^{-i\beta J_y}$ acts there as $U_2(\beta)^{\otimes2j}$. Expanding the tensor power of the explicit $2\times2$ matrix and collecting the symmetric terms gives the sum, $k$ counting the up spins turned down. A good expansion adds pages for: the spin-$j$ representation as the symmetric power of spin one-half, including the matrix elements of $J_\pm$; the exponential of the total angular momentum as the tensor power of the one-spin exponentials; and the combinatorial evaluation of the coefficients. An alternative route uses two bosonic modes (Schwinger's oscillator construction). A Lean statement also needs a reading of $J_\pm$ on half-integer labels, for instance by indexing with $j+m\in\{0,\dots,2j\}$.

- Prove that for $U\in\operatorname{End}(\mathbb C^2)$ with $U|+\rangle=a|+\rangle+b|-\rangle$ and $U|-\rangle=c|+\rangle+d|-\rangle$, and with $s_1=\tfrac1{\sqrt3}(|{+}{+}{-}\rangle+|{+}{-}{+}\rangle+|{-}{+}{+}\rangle)$ and $s_2=\tfrac1{\sqrt3}(|{+}{-}{-}\rangle+|{-}{+}{-}\rangle+|{-}{-}{+}\rangle)$, $(U\otimes U\otimes U)|{+}{+}{+}\rangle=a^3|{+}{+}{+}\rangle+\sqrt3a^2b\,s_1+\sqrt3ab^2\,s_2+b^3|{-}{-}{-}\rangle$ (Feynman, Leighton and Sands, 2010, Vol. III, §18-4, Eqs. (18.31)–(18.32)).
- Prove that, with $U$, $s_1$ and $s_2$ as above, $(U\otimes U\otimes U)\,s_1=\sqrt3a^2c\,|{+}{+}{+}\rangle+(a^2d+2abc)\,s_1+(2abd+b^2c)\,s_2+\sqrt3b^2d\,|{-}{-}{-}\rangle$ (Feynman, Leighton and Sands, 2010, Vol. III, §18-4, Eqs. (18.33)–(18.34)).
- Prove that, with $U$, $s_1$ and $s_2$ as above, $(U\otimes U\otimes U)\,s_2=\sqrt3ac^2\,|{+}{+}{+}\rangle+(bc^2+2acd)\,s_1+(2bcd+ad^2)\,s_2+\sqrt3bd^2\,|{-}{-}{-}\rangle$ and $(U\otimes U\otimes U)|{-}{-}{-}\rangle=c^3|{+}{+}{+}\rangle+\sqrt3c^2d\,s_1+\sqrt3cd^2\,s_2+d^3|{-}{-}{-}\rangle$ (stated without proof in Feynman, Leighton and Sands, 2010, Vol. III, §18-4, Table 18-2).

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 18-4 and 18-7, with the spin-one tables of Sections 5-7 and 17-6 ([official online edition](https://www.feynmanlectures.caltech.edu/III_18.html#Ch18-S4)); the source builds higher spins from symmetric combinations of spin one-half objects and derives the rotation matrix for any spin in its added note.
