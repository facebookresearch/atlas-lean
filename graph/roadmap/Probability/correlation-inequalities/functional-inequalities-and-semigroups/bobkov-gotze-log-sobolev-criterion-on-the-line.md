# Bobkov-Götze criterion for log-Sobolev inequalities on the real line

On the real line, a probability measure satisfies a logarithmic Sobolev inequality exactly when two explicit Hardy-type quantities, built from the tail masses and the inverse density, are finite.

**Theorem (Bobkov and Götze).** Let $\mu$ be a Borel probability measure on $\mathbb{R}$ with median $m$, and let $p$ be the density of the absolutely continuous part of $\mu$ with respect to Lebesgue measure. Define

$$
B_+=\sup\Big\{\mu([x,\infty))\,\log\frac{1}{\mu([x,\infty))}\int_m^x\frac{dt}{p(t)}:\ x>m,\ \mu([x,\infty))>0\Big\},
$$

$$
B_-=\sup\Big\{\mu((-\infty,x])\,\log\frac{1}{\mu((-\infty,x])}\int_x^m\frac{dt}{p(t)}:\ x<m,\ \mu((-\infty,x])>0\Big\},
$$

with $1/0=\infty$ inside the integrals and $\sup\varnothing=0$. For a locally Lipschitz $f$ let $|\nabla f|(x)=\limsup_{y\to x}|f(y)-f(x)|/|y-x|$ be its slope. Then there is $C<\infty$ with $\operatorname{Ent}_\mu(f^2)\le2C\int|\nabla f|^2d\mu$ for all locally Lipschitz $f$ if and only if $B_+<\infty$ and $B_-<\infty$. Moreover the optimal constant satisfies $c_1\max(B_+,B_-)\le C\le c_2\max(B_+,B_-)$ for universal constants $0<c_1\le c_2<\infty$.

## Expansion

Split $f$ at the median and reduce to functions vanishing at $m$ on each half-line. On a half-line the log-Sobolev inequality is equivalent, up to universal constants, to a weighted Hardy inequality in Orlicz form, whose sharp constant is characterized by Muckenhoupt-type criteria; Bobkov and Götze compute it for the entropy functional, giving $B_\pm$. Pages needed: the reduction to functions vanishing at the median, the Muckenhoupt criterion for Hardy inequalities and the Orlicz-norm comparison for entropy.

## Depends on

- [Logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)

## Proof depends on

- [Logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)
- [Local Lipschitz constant (slope)](../../concentration-inequalities/transport-cost-inequalities/local-lipschitz-constant.md)

## Sources

- S. G. Bobkov and F. Götze, Exponential integrability and transportation cost related to logarithmic Sobolev inequalities, Journal of Functional Analysis 163(1) (1999), 1-28, criterion for the real line, <https://doi.org/10.1006/jfan.1998.3326>
- F. Barthe and C. Roberto, Sobolev inequalities for probability measures on the real line, Studia Mathematica 159(3) (2003), 481-497, main theorem, <https://doi.org/10.4064/sm159-3-9>
