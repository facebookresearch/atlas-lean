# Axioms for a family of mod-2 squares

Write $H^n(X,A)$ for singular cohomology with coefficients in $\mathbb F_2$,
with $H^n(X)=H^n(X,\varnothing)$. A family satisfying the **square axioms**
consists of homomorphisms

$$
S^i:H^n(X,A)\longrightarrow H^{n+i}(X,A)
$$

for all CW pairs $(X,A)$ and integers $n,i\ge 0$, subject to these conditions:

- For every map of pairs $f:(X,A)\to(Y,B)$, $f^*S^i=S^if^*$.
- For the connecting map $\delta:H^n(A)\to H^{n+1}(X,A)$, $S^i\delta=\delta S^i$.
- For $x\in H^n(X,A)$, $S^0(x)=x$, $S^n(x)=x\smile x$, and $S^i(x)=0$ if $i>n$.
- For an excisive CW triad $(X;A,B)$, $x\in H^p(X,A)$, $y\in H^q(X,B)$
  and integers $p,q,k\ge 0$, the Cartan formula holds in $H^{p+q+k}(X,A\cup B)$:

    $$
    S^k(x\smile y)=\sum_{i=0}^k S^i(x)\smile S^{k-i}(y).
    $$

## Depends on

- [CW pairs](../../homotopy-theory/cw-subcomplex.md)
- [Relative singular cohomology](../../homology-cohomology/relative-cohomology.md)
- [Cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operation.md)
- [The cohomology long exact sequence of a pair](../../homology-cohomology/cohomology-long-exact-sequence-pair.md): the connecting map.
- [The cup product](../../homology-cohomology/cup-product.md)

## Expansion

- The relative cup pairing for an excisive CW triad with target relative to $A\cup B$.

## Sources

- [N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations* (Chapter I, Sections 1–2)][steenrodEpstein1962] (not read; unverified).
