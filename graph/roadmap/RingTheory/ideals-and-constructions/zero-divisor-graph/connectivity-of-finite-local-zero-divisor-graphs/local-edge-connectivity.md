# Edge connectivity equals minimum degree in the local case

For a finite commutative local ring $R$ with maximal ideal $\mathfrak m$ satisfying $\mathfrak m^2\ne0$, one has

$$\lambda_R=\delta_R.$$

Unlike the annihilator-witness criterion for equality of all the parameters, this edge-connectivity equality does not require an element $x$ with $\operatorname{ann}(x)=\operatorname{ann}(\mathfrak m)$.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [The annihilator count for a finite local ring](common-annihilator.md)
- [Cut sizes and minimum degree for a zero-divisor graph](cut-parameters.md)

## Proof depends on

- [Common annihilators lie in every separating vertex cut](vertices-required-in-a-cut.md)
- [Minimum edge cuts in a graph with a dominant vertex](edge-cuts-at-a-dominant-vertex.md)
- [Nonzero common annihilators are dominant vertices](common-annihilators-are-dominant.md)

## Expansion


Use [Nonzero common annihilators are dominant vertices](common-annihilators-are-dominant.md) to choose a dominant vertex of the zero-divisor graph $\Gamma_R$. The remaining applicability check is to derive that $\Gamma_R$ has at least two vertices from $\mathfrak m^2\ne 0$, as needed for the minimum over disconnecting edge sets (Akhtar and Lee, §2, p. 417, and §3, p. 418). Then [Minimum edge cuts in a graph with a dominant vertex](edge-cuts-at-a-dominant-vertex.md) applied to $\Gamma_R$ gives $\lambda_R=\delta_R$.

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §3, Corollary 3.5, p. 418, following Proposition 3.4.
