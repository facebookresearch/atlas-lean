# Decomposition step for a finite monoid that is not a group

For a finite nonempty set $P$ let $\overline P$ be the transformation monoid on $P$ consisting of the identity and all constant maps, and for a finite monoid $M$ let $M^\sharp$ be the transformation monoid on $M$ consisting of all right translations and all constant maps, as in [Decomposing transformation monoids with resets](transformation-monoids-with-resets.md).

Let $M$ be a finite monoid that is not a group. Then there are a submonoid $N\ne M$ of $M$ and an element $c\in M$ that is not invertible such that, with $Y=\{1\}\cup Mc$ and the [local divisor](local-divisors-of-a-monoid.md) $M_c$,

$$
M^\sharp\quad\text{divides}\quad M_c^\sharp\circ\overline Y\circ\overline{\{0,1\}}\circ N^\sharp ,
$$

in the sense of [division of transformation semigroups](division-of-transformation-semigroups.md). Both $N$ and $M_c$ have fewer elements than $M$.

## Depends on

- [Semidirect and wreath products of transformation semigroups](wreath-products-of-transformation-semigroups.md)
- [Division of transformation semigroups is compatible with wreath products](division-of-transformation-semigroups.md)
- [Local divisors of a monoid](local-divisors-of-a-monoid.md)
- [Decomposing transformation monoids with resets](transformation-monoids-with-resets.md)

## Expansion

Find the locator in the paper of Diekert, Kufleitner and Steinberg and compare the statement with it. The listed prerequisites suffice for the proof.

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77 (not read; unverified), for the induction over local divisors.
- The statement in this form is derived here.
