# Bundle pairs over successive skeleta

Over the cells added in one dimension, the relative bundle pair is represented by products of disks with fibres.

Let $p:Y\to X$ be a fibre bundle with finite CW fibre over a finite CW complex. Put $X_s=X^{(s)}$, $Y_s=p^{-1}(X_s)$ and $X_{-1}=Y_{-1}=\varnothing$. For $s\ge 0$ let $\chi_e:D^s\to X_s$ be the characteristic map of each $s$-cell $e$, and put $F_e=p^{-1}(\chi_e(0))$. The pullback over each disk is trivial. With a choice of trivializations, the induced map of pairs

$$
\coprod_{e}(D^s\times F_e,S^{s-1}\times F_e)\longrightarrow (Y_s,Y_{s-1})
$$

is a relative homeomorphism: it restricts to a homeomorphism of the complements of the indicated subspaces. Here $S^{-1}=\varnothing$.

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Topological fibre bundle](../../homotopy-theory/fibre-bundles-and-local-trivializations/topological-fibre-bundle.md)

## Proof depends on

None.

## Expansion

Separate triviality over a contractible disk from the gluing along its boundary. Identify each open cell with the interior of its characteristic disk and check the relative homeomorphism for the disjoint union, including the case $s=0$.

## Sources

- Haynes Miller, [*Algebraic Topology II*, Chapter 4](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch4/), MIT 18.906, Spring 2020, §24, p. 80, the pullback over a characteristic disk and the relative homeomorphism before the computation of the first page.
