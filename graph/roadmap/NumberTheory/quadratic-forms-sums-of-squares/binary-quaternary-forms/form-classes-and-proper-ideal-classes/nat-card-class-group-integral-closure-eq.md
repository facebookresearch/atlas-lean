# The class number of an imaginary quadratic field is the Gauss class number $h(D)$

Let
$K$ be a number field with a ring homomorphism $\sigma : K \to \mathbb{C}$, let $D < 0$ be an
integer and $\delta \in K$ with $\delta^2 = D$ and $\sigma(\delta) = i\sqrt{|D|}$, and suppose that
the ring of integers (`integralClosure ℤ K`) is
$\mathcal{O}_K = \mathbb{Z} + \mathbb{Z}\,\frac{D + \delta}{2}$. Then the class group of
$\mathcal{O}_K$ has $h(D)$ elements, $h$ being the Gauss class number
`MetaMathlibExt.gaussClassNumber`.

This is the case $f = 1$ of
`NumberField.natCard_classGroup_orderOfConductor_eq_gaussClassNumber`, via
`NumberField.orderOfConductor_one`; as there, the hypothesis $[K : \mathbb{Q}] = 2$ is not needed
and is dropped.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT, Fall 2023, Lecture 17, Corollary 17.11 (p. 5): "The ideal class group cl(O) is the group of invertible fractional O-ideals modulo its subgroup of principal fractional O-ideals", and Theorem 17.18 (p. 9), applied to the maximal order.
