# One annihilator witness forces equality of the cut parameters

Let $R$ be a finite commutative local ring with maximal ideal $\mathfrak m$, with $\mathfrak m^2\ne0$. Suppose that there is an $x\in\mathfrak m$ such that

$$\operatorname{ann}(x)=\operatorname{ann}(\mathfrak m).$$

Then $\alpha_R=\kappa_R=\lambda_R=\delta_R$. The witness is an element of the maximal ideal, and equality is asserted for the two annihilator ideals, not merely containment.

## Depends on

- [The annihilator count for a finite local ring](common-annihilator.md)
- [Counting the neighbors of a zero divisor by its annihilator](degree-from-an-annihilator.md)
- [Cut sizes and minimum degree for a zero-divisor graph](cut-parameters.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [The common-annihilator lower bound on vertex connectivity](local-connectivity-bounds.md)
- [Counting the neighbors of a zero divisor by its annihilator](degree-from-an-annihilator.md)
- [The annihilator count for a finite local ring](common-annihilator.md)
- [Common annihilators lie in every separating vertex cut](vertices-required-in-a-cut.md)

## Expansion

For such a witness, $x^2=0$ would put $x$ in the common annihilator and force the maximal ideal to have square zero. With $x^2$ nonzero, count its neighbors to bound the minimum degree from above by the common-annihilator count.

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §3, condition (2) and Proposition 3.2, p. 418.
