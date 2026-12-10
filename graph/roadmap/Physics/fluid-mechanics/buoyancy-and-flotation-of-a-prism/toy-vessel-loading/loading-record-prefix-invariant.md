# What the loading fold has counted after each entry

Stop the loading calculation after any number of payloads. Its two accumulators must represent the same prefix of the record: one sums masses and the other sums their signed vertical moments.

Let a loading record have hull mass $M_h>0$ at height $z_h$ and a list of $n\ge 0$ entries $(m_i,z_i)$ with $m_i\ge 0$. Use signed real heights measured from a common datum. Write $(M_k,S_k)$ for the pair returned after exactly $k$ payload steps of the fold. For every integer $0\le k\le n$,

$$
(M_k,S_k)=\left(M_h+\sum_{i=1}^k m_i,\ M_hz_h+\sum_{i=1}^k m_i z_i\right).
$$

In particular $M_k\ge M_h>0$, even for the empty prefix; no convention for division by zero is needed when computing a height from this pair.

## Why it works

At $k=0$ the hull initializes both accumulators and both payload sums are empty. Passing from $k$ to $k+1$ adds the next mass to the first coordinate and that mass times its own height to the second. These are exactly the two new summands. This also explains why permuting whole entries leaves the final answer unchanged, while permuting heights without their masses need not.

For example, start with a 2 kg hull at height 0 cm. The entries (1 kg, 3 cm) and (2 kg, −1 cm) produce the successive pairs $(2,0)$, $(3,3)$ and $(5,1)$ in kg and kg·cm. Swapping both entries still ends at $(5,1)$; exchanging just their heights ends at $(5,5)$.

## Depends on

- [Total mass and first vertical moment of a loading record](loading-record-mass-and-moment.md)

## Proof depends on

- [Total mass and first vertical moment of a loading record](loading-record-mass-and-moment.md)

## Sources

- S. Ling, J. Sanny and W. Moebs, *University Physics Volume 1*, [§9.6, “Center of Mass,” Eqs. (9.19) and (9.32)](https://openstax.org/books/university-physics-volume-1/pages/9-6-center-of-mass). The two coordinates are the total mass and the numerator of the vertical center-of-mass formula, applied to the hull and the first $k$ payloads. The induction checks that the list calculation returns those sums.
