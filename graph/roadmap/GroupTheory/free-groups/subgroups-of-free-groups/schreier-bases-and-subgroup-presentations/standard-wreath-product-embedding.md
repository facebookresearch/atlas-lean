# The standard wreath-product embedding

Let $H\le G$ be groups, let $\Sigma=H\backslash G$ be the set of [right cosets](../../../characters-of-finite-groups/brauer-s-splitting-field-theorem/right-cosets.md) of $H$, and fix a right transversal $T$ for $H$ in $G$. Write $t_{Hx}\in T$ for the representative of $Hx$. Let $\rho:G\to S_\Sigma$ be the associated permutation representation, given by $\rho(g)(Hx)=Hxg$, where $S_\Sigma$ is the permutation group of $\Sigma$.

Products of permutations are read from left to right: $\sigma\tau$ is first $\sigma$, then $\tau$. So $S_\Sigma$ acts on $\Sigma$ on the right, and $\rho$ is a homomorphism. For a group $A$ and a group $K$ that acts on $\Sigma$ on the right, the *permutational wreath product* $A\wr K$ is the [semidirect product](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) $A^\Sigma\rtimes K$ in which $k\in K$ sends a function $f:\Sigma\to A$ to $k\cdot f$, where $(k\cdot f)(s)=f(sk)$. Its multiplication is

$$
(f,k)(f',k')=\bigl(f\,(k\cdot f'),\,kk'\bigr).
$$

The set $\Sigma$ may be infinite.

The wreath products are taken with respect to the right action of $\rho(G)$ on $\Sigma$; their underlying [semidirect products](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) are $H^\Sigma\rtimes\rho(G)$ and $H^\Sigma\rtimes\rho(H)$; here $H^\Sigma$ is the group of functions $\Sigma\to H$ under pointwise multiplication. The map

$$
\varphi:G\longrightarrow H\wr\rho(G),
\qquad
\varphi(g)=(f_g,\rho(g)),
\qquad
f_g(Hx)=t_{Hx}g\,t_{Hxg}^{-1}
$$

is an injective group homomorphism, and

$$
\varphi(H)\le H\wr\rho(H).
$$

## Depends on

- [Semidirect product of groups](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Right Cosets](../../../characters-of-finite-groups/brauer-s-splitting-field-theorem/right-cosets.md)

## Proof depends on

None.

## Related results

- [Permutational wreath product](../../../permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/permutational-wreath-product.md): the construction in left-action notation. A right action gives the left action $k\cdot s=sk^{-1}$.

## Sources

Source: L. Ribes and B. Steinberg, [*A wreath product approach to classical subgroup theorems*](https://ems.press/content/serial-article-files/44207), *L’Enseignement Mathématique* 56 (2010), 49–72, doi:10.4171/LEM/56-1-2, §2.3, Theorem 2.3.1; arXiv:0812.0027v2, pp. 4–5.
