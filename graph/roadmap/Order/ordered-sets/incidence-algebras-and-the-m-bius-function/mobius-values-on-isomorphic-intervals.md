# Möbius values on isomorphic intervals

Let $P$ and $Q$ be locally finite partially ordered sets, so that every closed interval is
finite. Write $\mu_P$ and $\mu_Q$ for their integer-valued Möbius functions. For example,
$\mu_P(x,x)=1$ and $\mu_P(x,y)=-\sum_{x\le z<y}\mu_P(x,z)$ for $x<y$.

Suppose $a\le b$ in $P$ and $c\le d$ in $Q$, and let $F:[a,b]\to[c,d]$ be a bijection
preserving and reflecting the order. Then for all $a\le x\le y\le b$,

$$
\mu_P(x,y)=\mu_Q(F(x),F(y)).
$$

In particular $\mu_P(a,b)=\mu_Q(c,d)$, including the case of singleton intervals. No map
between the ambient posets is required.

## Depends on

- [Partial order](../preorders-partial-orders-and-bounds/partial-order.md)
- The Möbius recurrence on finite intervals, with the diagonal value $1$.

## Proof depends on

- [Philip Hall's theorem](mu-eq-sum-chain-count.md)
- [Number of chains of a given length](chain-count.md)

## Expansion

Check the restriction to each subinterval and the length-zero term in the alternating
chain count.

## Sources

Derived here from the linked alternating chain formula. The recurrence uses Mathlib's
`IncidenceAlgebra.mu_apply` convention, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean#L383-L389.
