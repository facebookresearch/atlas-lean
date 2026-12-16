# Shortest straddling prediction band for a future maximum with unknown uniform scale

For real $z$ let $F(z)=\int_0^1 \min(1,zx)^3\,dx$, and for real $l,u$ let
$\mathrm{err}(l,u)=F(l)+1-F(u)$. Then $F(z)=z^3/4$ for $0\le z\le 1$ and $F(z)=1-3/(4z)$ for
$z\ge 1$. Fix a real $b$ with $0\lt b<1$. Then $\mathrm{err}(b,1/b)=(b^3+3b)/4$, and every pair of
reals $l,u$ with $0\le l\le 1\le u$ and $\mathrm{err}(l,u)\le(b^3+3b)/4$ has $u-l\ge 1/b-b$,
with equality exactly when $l=b$ and $u=1/b$.

In the source's setting, take one reading $X$ and three further readings, all independent and
uniform on $[0,\theta]$ for an unknown $\theta>0$. For $0\le l\le 1\le u$, $\mathrm{err}(l,u)$ is
then the noncoverage probability of the band $[lX,uX]$ for the maximum of the three further
readings; that reduction is not formalised here.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Exercise I.18, p. 178 (uniform sampling with unknown upper limit). Proved here: the closed form of $F$ on $[0,1]$ and on $[1,\infty)$, and the unique shortest band in terms of $\mathrm{err}$. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
