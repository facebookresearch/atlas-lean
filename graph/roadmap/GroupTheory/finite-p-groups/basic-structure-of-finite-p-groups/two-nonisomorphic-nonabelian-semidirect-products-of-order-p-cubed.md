# Two nonisomorphic nonabelian semidirect products of order p³

Fix an odd prime $p$ and write $C_n$ for a cyclic group of order $n$.

- Let $M_p=C_{p^2}\rtimes C_p$ with generators $a$ for $C_{p^2}$ and $b$ for $C_p$, where $b$ acts by $a\mapsto a^{1+p}$. Its presentation is

    $$
    \langle a,b\mid a^{p^2}=b^p=1,\ bab^{-1}=a^{1+p}\rangle.
    $$

- Let $H_p=(C_p\times C_p)\rtimes C_p$ with generators $a,b$ of the two normal cyclic factors and $c$ of the acting cyclic group. The action of $c$ sends $a$ to $ab$ and fixes $b$. Its presentation is

    $$
    \langle a,b,c\mid a^p=b^p=c^p=1,\ ab=ba,\ cac^{-1}=ab,\ cbc^{-1}=b\rangle.
    $$

Both groups are nonabelian of order $p^3$. They are not isomorphic: $M_p$ has an element of order $p^2$, whereas each nonidentity element of $H_p$ has order $p$.

## Depends on

- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for the factors $C_n$
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), for $C_p\times C_p$
- [Semidirect product of groups](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Abelian group](../../group-basics/abelian-group.md), for nonabelian groups
- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md), for the action defining $M_p$
- [Power of a product in a group of class at most two](power-of-a-product-in-class-at-most-two.md), for the exponent of $H_p$
- [Order of the image of an element divides its order](../../orders-and-spectra/element-orders/order-of-the-image-of-an-element-divides-its-order.md), for the isomorphism invariant

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), Examples 3.14 and 3.15, p. 48, and the paragraph after them, p. 49; Example 1.16, p. 13, for the notation $C_n$.
