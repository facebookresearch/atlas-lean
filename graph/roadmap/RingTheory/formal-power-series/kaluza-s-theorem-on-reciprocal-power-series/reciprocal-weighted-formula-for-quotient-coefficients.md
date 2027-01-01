# Reciprocal-weighted formula for quotient coefficients

**Lemma (algebraic consequence of Baricz–Vesti–Vuorinen, equation (1.1), p. 1, and the proof of Proposition 1.2, p. 2).** Let $f(x)=\sum_{n\ge0}a_nx^n$ and $g(x)=\sum_{n\ge0}b_nx^n$ be formal power series over $\mathbb{R}$ with $b_n>0$ for every $n\ge0$. Since $b_0\ne0$, write $1/g(x)=\sum_{n\ge0}c_nx^n$ and $f(x)/g(x)=\sum_{n\ge0}q_nx^n$ in $\mathbb{R}[[x]]$. For every integer $n\ge1$,

$$q_n=\sum_{k=0}^{n-1}\left(\frac{a_k}{b_k}-\frac{a_n}{b_n}\right)b_kc_{n-k}.$$

**Derivation.** The degree-$n$ Cauchy products for $f(1/g)$ and $g(1/g)=1$ give $q_n=\sum_{k=0}^n a_kc_{n-k}$ and $0=\sum_{k=0}^n b_kc_{n-k}$, respectively. Subtracting $a_n/b_n$ times the second sum from the first cancels the $k=n$ term and gives the formula.

## Sources

- Árpád Baricz, Jetro Vesti and Matti Vuorinen, [*On Kaluza’s sign criterion for reciprocal power series*](https://doi.org/10.2478/v10062-011-0009-2), *Annales UMCS, Sectio A (Mathematica)* **65** (2011), no. 2, Section 1, equation (1.1), p. 1 (Cauchy product), and the proof of Proposition 1.2, p. 2 (reciprocal convolution).
