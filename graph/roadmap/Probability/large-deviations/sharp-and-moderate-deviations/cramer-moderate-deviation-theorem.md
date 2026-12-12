# Cramér's moderate deviation theorem

Cramér's moderate deviation theorem gives the exact ratio between the tail of a normalized sum and the normal tail, through a cumulant power series, for deviations up to o(sqrt(n)).

**Theorem (Cramér).** Let $X_1,X_2,\dots$ be independent identically distributed with $EX_1=0$, $EX_1^2=1$ and $Ee^{t|X_1|}<\infty$ for some $t>0$, and let $F_n(x)=P(S_n\le x\sqrt n)$ with $S_n=X_1+\dots+X_n$. Then there is a power series $\lambda(u)=\sum_{k\ge0}c_ku^k$ (Cramér's series), convergent for small $|u|$, with coefficients determined by the cumulants of $X_1$ and $c_0=EX_1^3/6$, such that for $x\ge0$ with $x=o(\sqrt n)$,

$$
\frac{1-F_n(x)}{1-\Phi(x)}=\exp\Big(\frac{x^3}{\sqrt n}\lambda\Big(\frac{x}{\sqrt n}\Big)\Big)\Big(1+O\Big(\frac{1+x}{\sqrt n}\Big)\Big),\qquad\frac{F_n(-x)}{\Phi(-x)}=\exp\Big(-\frac{x^3}{\sqrt n}\lambda\Big(-\frac{x}{\sqrt n}\Big)\Big)\Big(1+O\Big(\frac{1+x}{\sqrt n}\Big)\Big).
$$

In particular, for every deterministic sequence $b_n=o(n^{1/6})$, both ratios tend to $1$ uniformly in $0\le x\le b_n$.

## Expansion

Tilt the law of $X_1$ by $e^{hX_1}$ with $h$ chosen so that the tilted mean equals $x/\sqrt n$; the probability factorizes into an exact exponential factor, which expands into $\frac{x^2}{2}-\frac{x^3}{\sqrt n}\lambda(x/\sqrt n)$ via the inverse of the cumulant generating function, and a tilted Gaussian integral evaluated by the Berry-Esseen theorem under the tilted law. The error $O((1+x)/\sqrt n)$ comes from the Berry-Esseen rate. Pages needed: the definition of Cramér's series through inversion of $\Lambda'$, and the tilted Berry-Esseen estimate.

## Depends on

- [Cramér's theorem in ℝᵈ](../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)
- [Berry–Esseen theorem](../../central-limit-theorems/berry-esseen-theorem/berry-esseen-bound/berry-esseen.md)

## Proof depends on

- [Cramér's theorem in ℝᵈ](../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)
- [Berry–Esseen theorem](../../central-limit-theorems/berry-esseen-theorem/berry-esseen-bound/berry-esseen.md)
- [Tilted measures](../tilted-large-deviation-principle/tilted-measure.md)

## Sources

- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik und ihrer Grenzgebiete 82, Springer (1975), Chapter VIII (Probabilities of Large Deviations), <https://doi.org/10.1007/978-3-642-65809-9>
