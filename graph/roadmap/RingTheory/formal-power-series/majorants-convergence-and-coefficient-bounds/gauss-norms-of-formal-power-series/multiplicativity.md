# Multiplicativity from a dominant pair of attaining exponents

Let $f,g$ be formal series over a unital ring $R$, with variable set $S$ having decidable equality. Take $c:S\to\mathbb R$ strictly positive. Let $w:R\to\mathbb R$ be nonnegative, vanish at zero and nowhere else, and satisfy

$$
 w(-x)=w(x),\qquad w(x+y)\le\max\{w(x),w(y)\},\qquad w(xy)=w(x)w(y)
$$

for all $x,y\in R$. For a finite-support exponent $t$ put $c^t=\prod_{s\in\operatorname{supp}(t)} c(s)^{t(s)}$ and $G(h)=\sup_t w(h_t)c^t$, where $h_t$ denotes a coefficient of $h$. Assume that the weighted terms for each of $f$, $g$ and $fg$ are bounded above. Suppose there exist exponents $i,j$ with

$$
 w(f_i)c^i=G(f),\qquad w(g_j)c^j=G(g)
$$

such that $w(f_u g_v)<w(f_i)w(g_j)$ whenever $u+v=i+j$ and $(u,v)\ne(i,j)$. Then $G(fg)=G(f)G(g)$. The strict comparison concerns the unweighted coefficient products with the same total exponent.

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727 (fall 2004, PDF dated 23 September 2004), Lemma 1(c) and its proof, p. 2, for multiplicativity in a standard Tate algebra, where maximizers can be chosen using a monomial order. The pinned theorem instead assumes a suitable pair of attaining exponents and the three boundedness conditions.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.gaussNorm_mul_eq_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/GaussNorm.lean#L240 "MvPowerSeries.gaussNorm_mul_eq_mul").
