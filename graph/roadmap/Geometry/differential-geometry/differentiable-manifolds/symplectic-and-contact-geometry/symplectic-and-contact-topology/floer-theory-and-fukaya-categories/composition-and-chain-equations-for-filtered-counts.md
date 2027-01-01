# Composition and chain equations for filtered counts

Let $X,Y,Z$ be graded action sets over the same additive abelian group $\Gamma$ and homomorphisms $\omega:\Gamma\to\mathbb R$, $c:\Gamma\to\mathbb Z$. Use the completed modules $C(X),C(Y),C(Z)$ over the Novikov ring $\Lambda$ with coefficient field $\mathbb K$. Translation by $e^A$ adds $\omega(A)$ to the action and subtracts $2c(A)$ from the degree.

Let $n:Y\times X\to\mathbb K$ and $n':Z\times Y\to\mathbb K$ be counts of degrees $d,d'\in\mathbb Z$ with action losses at most $\delta,\delta'\ge0$, respectively. Thus both are invariant under simultaneous translation, each column has finite support below every action level, and nonzero entries shift the degree as specified and decrease action by at most the stated loss. Write $T_n$ and $T_{n'}$ for the induced linear maps on completed sums.

For every $x\in X$ and $z\in Z$, the sum

$$
(n'n)(z,x)=\sum_{y\in Y}n'(z,y)n(y,x)
$$

has only finitely many nonzero terms. This product is a count from $X$ to $Z$ of degree $d+d'$ with action loss at most $\delta+\delta'$, and $T_{n'n}=T_{n'}\circ T_n$.

The following tests use equality of counts at every pair of indices. All counts have finite action loss. Operator equations are on the completed modules, with the indicated degree shifts on their homogeneous $\mathbb K$-subspaces.

1. A degree $-1$ count $n$ from $X$ to itself defines a differential, $T_n^2=0$, if and only if

    $$
    \sum_{y\in X}n(z,y)n(y,x)=0\qquad(x,z\in X).
    $$

2. Let $n_X,n_Y$ be degree $-1$ counts defining differentials on $C(X),C(Y)$. A degree zero count $m$ from $X$ to $Y$ defines a chain map, $T_{n_Y}T_m=T_mT_{n_X}$, if and only if $n_Ym=mn_X$.
3. For two such chain maps given by $m,m'$, a degree one count $h$ from $X$ to $Y$ defines a chain homotopy, $T_m-T_{m'}=T_{n_Y}T_h+T_hT_{n_X}$, if and only if

    $$
    m-m'=n_Yh+hn_X.
    $$

## Depends on

- [Bounded-loss counts act on completed Novikov sums](bounded-loss-counts-act-on-completed-novikov-sums.md): the count conditions and the coefficient formula for $T_n$.
- [Sums that are finite below every action level form a free module over the Novikov ring](sums-finite-below-every-action-level.md)
- [Chain complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/chain-complex.md): take degree $k$ to degree $k-1$.
- [Chain maps and morphisms of homological complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/chain-maps-of-homological-complexes.md): use the degreewise maps over $\mathbb K$.

## Proof depends on

- [A finite dependent sum of finite sets](../../../../../../SetTheory/finite-sets/a-finite-dependent-sum-of-finite-sets/a-finite-dependent-sum-of-finite-sets.md): at output level $C$ the intermediate action is at most $C+\delta'$.
- [Reindexing a finite sum by a bijection](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-nbij.md)
- [Sum over a finite Cartesian product](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-prod-type.md)
- [The union of two finite sets is finite](../../../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md): for sums and differences of counts of the same degree use the larger loss bound.

## Sources

The composition formula and the coefficient tests are derived here.

- ATLAS, [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md), for the coefficient ring only.
