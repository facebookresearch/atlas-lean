# Axioms for a family of mod-2 squares

Use singular cohomology with coefficients in $\mathbb F_2$, writing $H^n(X)=H^n(X,\varnothing)$. A **family of mod-2 squares** assigns to each CW pair $(X,A)$ and all integers $n,i\ge 0$ a group homomorphism

$$
S^i:H^n(X,A)\longrightarrow H^{n+i}(X,A).
$$

The assignments must satisfy all of the following conditions.

- For every map of pairs $f:(X,A)\to(Y,B)$ and $y\in H^n(Y,B)$, one has $f^*(S^i y)=S^i(f^*y)$.
- For the connecting homomorphism $\delta:H^n(A)\to H^{n+1}(X,A)$ and $a\in H^n(A)$, one has $S^i(\delta a)=\delta(S^i a)$ in $H^{n+i+1}(X,A)$.
- For $x\in H^n(X,A)$, one has $S^0x=x$, $S^n x=x\smile x$, and $S^i x=0$ for $i>n$. The square uses the relative pairing with both subcomplexes equal to $A$.
- For every excisive CW triad $(X;A,B)$, integers $p,q,k\ge 0$, $x\in H^p(X,A)$ and $y\in H^q(X,B)$, the Cartan formula holds in $H^{p+q+k}(X,A\cup B)$:

    $$
    S^k(x\smile y)=\sum_{i=0}^k S^i(x)\smile S^{k-i}(y).
    $$

## Depends on

- [CW pairs](../../homotopy-theory/cw-subcomplex.md)
- [Relative singular cohomology](../../homology-cohomology/relative-cohomology.md)
- [Cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operation.md)
- [The cohomology long exact sequence of a pair](../../homology-cohomology/cohomology-long-exact-sequence-pair.md): the connecting homomorphism.
- [The cup product](../../homology-cohomology/cup-product.md)
- [Relative cup pairing for an excisive CW triad](relative-cup-pairing-mod-two.md): the product used in the top square and on both sides of the Cartan formula.

## Proof depends on

None.

## Sources

- [N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations* (Chapter I, Sections 1–2)][steenrodEpstein1962] (not read; unverified).
