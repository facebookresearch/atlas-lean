# Bound state at an impurity in a tight-binding chain

For every nonzero impurity shift $F$ the tight-binding chain has exactly one eigenvalue, $E_0+\operatorname{sgn}(F)\sqrt{F^2+4A^2}$, outside the band, with a simple eigenvector decaying geometrically away from the impurity; for $F=0$ it has no eigenvalue at all.

**Theorem.** Let $E_0\in\mathbb R$, $A>0$, $F\in\mathbb R$ and $H_F$ the [tight-binding chain with a single impurity site](tight-binding-chain-with-a-single-impurity.md) on $\ell^2(\mathbb Z)$.

1. If $F=0$, $H_F$ has no eigenvalue.
2. If $F\ne0$, put $s=\operatorname{sgn}F$, $W=\sqrt{F^2+4A^2}$ and

$$
E_b=E_0+sW,\qquad \rho=\frac{F-sW}{2A}.
$$

Then $0<|\rho|<1$, $\rho$ has the sign of $-F$, $E_b$ is the only eigenvalue of $H_F$, and its eigenspace is spanned by $a_n=\rho^{|n|}$, with $\|a\|_2^2=(1+\rho^2)/(1-\rho^2)$.

For an attractive impurity ($F<0$) the bound state lies below the band at $E_0-\sqrt{F^2+4A^2}<E_0-2A$, with amplitudes of one sign decaying as $e^{-\kappa|x_n|}$, $2A\sinh\kappa b=-F$; this is Feynman's trapped electron. A repulsive impurity ($F>0$) gives a state above the band with alternating signs. In one dimension a bound state exists for every $F\ne0$, however small, not only when $E_0+F$ lies outside the band. By Weyl's theorem on the invariance of the essential spectrum under a perturbation of finite rank, the spectrum of $H_F$ is then $[E_0-2A,E_0+2A]\cup\{E_b\}$.

## Depends on

- [Tight-binding chain with a single impurity site](tight-binding-chain-with-a-single-impurity.md)

## Proof depends on

- [Tight-binding chain with a single impurity site](tight-binding-chain-with-a-single-impurity.md)

## Expansion

An eigenvalue $E$ of the self-adjoint $H_F$ is real. For $n\ge1$ the eigenvalue equation is the recurrence $a_{n+1}=\frac{E_0-E}{A}a_n-a_{n-1}$, whose characteristic roots $r,1/r$ are real when $|E-E_0|>2A$ and of modulus one otherwise; so a square-summable solution on $n\ge0$ must be $a_n=cr^n$ with $|r|<1$ real, and none exists when $|E-E_0|\le2A$ (a double root $\pm1$ gives $(c+dn)(\pm1)^n$). The same holds for $n\le0$ with the same root, so $a_n=c\,r^{|n|}$ and $E-E_0=-A(r+1/r)$. The equation at $n=0$, $E-E_0-F=-2Ar$, then forces $F=A(r-1/r)$. For $F=0$ this gives $r=\pm1$, a contradiction. For $F\ne0$ the function $r\mapsto A(r-1/r)$ is increasing on $(-1,0)$ and on $(0,1)$ with ranges $(0,\infty)$ and $(-\infty,0)$, so there is exactly one root in $(-1,1)$, namely $\rho$, since $\rho^2-(F/A)\rho-1=0$; then $E-E_0=-A(\rho+1/\rho)=sW$. The norm is a geometric series.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 13-7 and 13-8 ([official online edition](https://www.feynmanlectures.caltech.edu/III_13.html#Ch13-S7)); the source finds the trapped state with exponentially decaying amplitudes and its energy $E_0-\sqrt{4A^2+F^2}$ in its Eq. (13.43) for an impurity of lower energy.
