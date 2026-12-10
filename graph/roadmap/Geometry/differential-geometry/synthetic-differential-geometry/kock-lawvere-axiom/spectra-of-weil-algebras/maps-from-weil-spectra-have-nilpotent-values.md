# Basepoint-zero maps from Weil spectra have nilpotent values

Let $k$ be a commutative ring in $\mathbf{Set}$, let $\mathcal E$ be cartesian closed with
finite limits, and let $R$ be a commutative $k$-algebra object.
Let $W=k^N$ be a Weil algebra, $N\geq1$, with augmentation ideal $I$ satisfying $I^N=0$, and
let $b:1\to S_W=\operatorname{Spec}_R(W)$ be its canonical base point. Assume that the canonical
evaluation morphism $\alpha_W:R\otimes W\to R^{S_W}$ is an isomorphism for this $W$;
the general axiom $1^W_k$ supplies this hypothesis, but other Weil algebras need not be considered.

For every parameter object $X$ and morphism $g:X\times S_W\to R$ such that

$$
g\circ\langle\operatorname{id}_X,b\circ!_X\rangle=0:X\longrightarrow R,
$$

the morphism $g$ factors uniquely through $D_{N-1}\hookrightarrow R$:

$$
X\times S_W\longrightarrow D_{N-1}\longrightarrow R.
$$

Equivalently, $g^N=0$ as a morphism $X\times S_W\to R$. In particular, a map
$S_W\to R$ taking $b$ to $0$ has a single uniform nilpotence bound. When $N=1$ the target is
$D_0=\{0\}$. The basepoint-zero hypothesis cannot be dropped: a constant map with value $1$
need not have nilpotent values.

Under $\alpha_W$, evaluation at $b$ is the augmentation $\pi_R:R\otimes W\to R$. The
hypothesis therefore puts the parameterized coefficient in $R\otimes I$, whose $N$-fold product
is zero by the defining structure-constant identity.

## Depends on

- [The general Kock–Lawvere axiom](general-kock-lawvere-axiom.md)
- [Higher-order infinitesimal objects](../higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.16, Proposition 16.3 and the parameterized form immediately
  following its proof. The uniform exponent is the $N$ in the Weil algebra's $I^N=0$ and (16.2).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
