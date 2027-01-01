# Two elements have the same order exactly when the same exponents give the identity

Let $M$ and $N$ be monoids with identities $1_M$ and $1_N$, and let $x\in M$ and $y\in N$. Write $o(z)$ for the [order](../../../orders-and-spectra/element-orders/order-of-an-element.md) of a monoid element $z$, the least positive exponent giving the identity, or $0$ if there is no such exponent. Then

$$
o(x)=o(y)\quad\Longleftrightarrow\quad
\text{for every integer } n\ge 0,\quad (x^n=1_M\ \Longleftrightarrow\ y^n=1_N).
$$

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`orderOf_eq_orderOf_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L348-L350 "orderOf_eq_orderOf_iff"), in `Mathlib.GroupTheory.OrderOfElement`.
