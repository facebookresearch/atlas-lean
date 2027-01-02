# Square-root infimum criterion for uniform nonpretentiousness

Let $f:\mathbb N\to\mathbb C$ satisfy $|f(n)|\le 1$ for every positive integer $n$. Then $f$ is uniformly nonpretentious against character twists if and only if, for every positive integer $q$ and every complex Dirichlet character $\chi$ modulo $q$,

$$
\lim_{\substack{N\to\infty\\N\in\mathbb N}}\inf_{t\in[-N,N]}\sqrt{D_f(\chi,t;N)}=+\infty.
$$

The frequency interval lies in $\mathbb R$, with $N$ interpreted as a real number at its endpoints. It contains $0$ even when $N=0$. The square root is the nonnegative real square root, and the infimum is attained for each $N$.

## Depends on

- [Uniform nonpretentiousness against character twists](uniform-nonpretentiousness.md)
- [Squared distance to a character twist](character-twist-squared-distance.md)

## Proof depends on

- [Nonnegativity of the squared character-twist distance](character-twist-distance-nonnegative.md)
- Attainment of the minimum of a continuous real-valued function on a nonempty compact interval, together with monotonicity and unboundedness of the square root on $[0,\infty)$.

## Expansion

Show continuity of $t\mapsto D_f(\chi,t;N)$ on $[-N,N]$, combine nonnegativity with minimum attainment on $[-N,N]$, and match real thresholds $K$ against squared thresholds $R^2$ for $R>0$.

## Sources

- Derived here from the linked definitions; see also OpenAI (2026) (not read; unverified).
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
