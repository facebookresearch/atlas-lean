# Residue counts in each prefix of a discrete valuation ordering

Let $R$ be a discrete valuation domain with maximal ideal $M$, residue field of size $q$ and normalized additive valuation $v$, where $v(0)=\infty$. Let $(a_i)_{i\ge0}$ be an $M$-ordering of $R$: at step $j$ choose $a_j$ to minimize $v(\prod_{i<j}(x-a_i))$ over $x\in R$.

For every $j\ge0$ and $h\ge1$, each class modulo $M^h$ occurs among $a_0,\ldots,a_{j-1}$ either $\lfloor j/q^h\rfloor$ or $\lceil j/q^h\rceil$ times. The class of $a_j$ occurs $\lfloor j/q^h\rfloor$ times in this prefix. In particular

$$
v\left(\prod_{i<j}(a_j-a_i)\right)=\sum_{h\ge1}\left\lfloor\frac{j}{q^h}\right\rfloor.
$$

The first $q^t$ terms therefore represent each class modulo $M^t$ once for every $t\ge1$.

## Depends on

- [Discrete valuation rings](../../../valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [Rank-one discrete valuations and normalization](../../../valuation-rings/discrete-valuation-rings/discrete-valuations.md) in additive notation.
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Bhargava p-ordering](../is-pordering.md) gives the sequence condition for the set $R$, and [Prefix-product valuation](../p-ordering-valuation.md) gives the valuation minimized at each step.

## Proof depends on

- Each class modulo $M^h$ splits into $q$ classes modulo $M^{h+1}$: multiplication by a uniformizer to the power $h$ identifies $R/M$ with $M^h/M^{h+1}$ as additive groups.
- For $x,a\in R$, the valuation of $x-a$ counts the positive integers $h$ with $x\equiv a\pmod{M^h}$, including the infinite case $x=a$.
- [Minimality of a p-ordering](../min-le.md) compares the chosen term with an element attaining all the lower counts at once.

## Expansion

Check the ordering convention in the source. Induct on the prefix length, following nested classes of least count only until an empty class is reached.

## Sources

- Sophie Frisch, Sarah Nakato and Roswitha Rissner, *Split absolutely irreducible integer-valued polynomials over discrete valuation domains*, DOI 10.1016/j.jalgebra.2022.03.006, for the setting of ordering products.
