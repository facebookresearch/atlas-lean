# A basis for the zero eigenspace of a beam with two free ends

Let $L>0$. The real zero eigenspace $E_0$ of a beam with two free ends consists of all real $C^4$ functions $X$ on $[0,L]$ satisfying $X^{(4)}=0$ on $(0,L)$ and $X''=X^{(3)}=0$ at both ends. It includes the zero function. Derivatives at the endpoints are one-sided, and equality of functions means equality on $[0,L]$.

The ordered pair of functions $e_0(x)=1$ and $e_1(x)=x$ is a basis of $E_0$ over $\mathbb R$. Equivalently, each $X\in E_0$ has a unique expression $X=Ae_0+Be_1$ with $A,B\in\mathbb R$. Thus zero is a spatial eigenvalue of geometric multiplicity $\dim_{\mathbb R}E_0=2$.

## Depends on

- [The affine kernel of a beam with two free ends](free-end-conditions-at-zero-spatial-eigenvalue.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Expansion

Verify that the affine description gives both membership and spanning. Check independence by evaluating a vanishing linear combination at the two distinct endpoints. The argument must account for the positive length assumption.

## Sources

This result is derived here using the conventions of the [spatial beam problem](spatial-modes-with-like-beam-ends.md). The [references for the affine kernel](free-end-conditions-at-zero-spatial-eigenvalue.md#sources) are for comparison only.
