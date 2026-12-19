# Adjacent ratios of Gauss hypergeometric coefficients

**Lemma (Baricz–Vesti–Vuorinen, proof of Theorem 3.1).** Let $a,b,c>0$, and for integers $n\ge0$ put $A_n=(a)_n(b)_n/((c)_n n!)$, where $(t)_0=1$ and $(t)_n=t(t+1)\cdots(t+n-1)$ for $n\ge1$. If $2ab(c+1)\le(a+1)(b+1)c$ and $c\ge a+b-1$, then for every integer $n\ge1$,

$$\frac{A_n}{A_{n-1}}=\frac{(a+n-1)(b+n-1)}{(c+n-1)n}\le\frac{(a+n)(b+n)}{(c+n)(n+1)}=\frac{A_{n+1}}{A_n}.$$

## Depends on

- [Generalized hypergeometric coefficient](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md), with upper parameters $a,b$ and lower parameter $c$.

## Proof

Cancel successive rising factorials to obtain the displayed ratios. Their denominators are positive. Clearing them, the required inequality becomes $W(n)\ge0$, where, writing $s=a+b$ and $p=ab$,

$$W(n)=(c+1-s)n^2+(s+c-2p-1)n+c(s-p-1).$$

The hypothesis $c\ge s-1$ makes the quadratic coefficient nonnegative. Using $n^2\ge2n-1$ gives

$$W(n)\ge W(1)+(n-1)(3c+1-s-2p),\qquad W(1)=c(s+1-p)-2p\ge0.$$

The last inequality is the first parameter hypothesis after rearrangement. If $s-1>p$, then $c\ge s-1>(s+2p-1)/3$. If $s-1\le p$, then $0<2p/c\le s+1-p\le2$, so $c\ge p\ge(s+2p-1)/3$. In either case the coefficient of $n-1$ in the lower bound is nonnegative, proving the ratio inequality.

## Sources

- Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*](https://doi.org/10.2478/v10062-011-0009-2), *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, 1–16. §3, proof of Theorem 3.1, including (3.2), printed p. 10.
