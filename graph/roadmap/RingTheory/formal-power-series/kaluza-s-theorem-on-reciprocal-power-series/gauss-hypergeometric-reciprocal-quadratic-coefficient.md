# Quadratic coefficient of the reciprocal Gauss hypergeometric series

**Lemma (Baricz–Vesti–Vuorinen, proof of Theorem 3.3).** Let $a,b,c>0$ and write $F(x)={}_2F_1(a,b;c;x)=\sum_{n\ge0}A_nx^n$, where $A_n=(a)_n(b)_n/((c)_n n!)$, $(t)_0=1$, and $(t)_n=t(t+1)\cdots(t+n-1)$ for integers $n\ge1$. If $1/F(x)=\sum_{n\ge0}d_nx^n$ at zero, then

$$d_2=A_1^2-A_2=\frac{ab}{c}\left(\frac{ab}{c}-\frac{(a+1)(b+1)}{2(c+1)}\right).$$

## Depends on

- [Generalized hypergeometric coefficient](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md), for $A_0$, $A_1$, and $A_2$.

## Proof

Since $A_0=1$, the constant term of the reciprocal is $d_0=1$. Comparing the coefficients of $x$ and $x^2$ in the product of the two series gives $d_1=-A_1$ and $0=d_2+A_1d_1+A_2$. Thus $d_2=A_1^2-A_2$. Substitute $A_1=ab/c$ and $A_2=a(a+1)b(b+1)/(2c(c+1))$ to get the stated formula. The factor $ab/c$ is positive, and multiplying the bracket by the positive number $2c(c+1)$ gives $2ab(c+1)-(a+1)(b+1)c$.

## Sources

- Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*](https://doi.org/10.2478/v10062-011-0009-2), *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, 1–16. §1, Proposition 1.2 and its proof, printed p. 2; §3, proof of Theorem 3.3, printed p. 11.
