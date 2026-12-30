# Well-foundedness of the first-coordinate relation on names

Work in ZF. Let $M$ be a transitive set. If $x\in M$ and the Kuratowski pair $(y,u)$ belongs to $x$, then $y,u\in M$. The relation on $M$ defined by

$$
y\mathrel R x\quad\Longleftrightarrow\quad \exists u\ ((y,u)\in x)
$$

is well founded: every nonempty subset of $M$ has an $R$-minimal element. There is no restriction on the second coordinates and no requirement that all elements of $x$ be ordered pairs.

## Depends on

- [Zermelo–Fraenkel set theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)
- [Transitive set](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/transitive-set.md)
- [Ordered pair of sets](../../axiomatic-set-theory/ordered-pair.md)

## Proof depends on

- [The cumulative hierarchy in ZF](../../axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)
- [Foundation holds if and only if every set lies in the cumulative hierarchy](../../axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/foundation-iff-every-set-in-cumulative-hierarchy.md)

## Expansion

Express the rank decrease using the least stage containing each set. Include pairs with equal coordinates.

## Sources

Derived here in ZF. For the forcing convention, see Peter Koepke, *Models of Set Theory I*, University of Bonn, summer semester 2013, §8, Definition 44, and §9, Definition 53.
