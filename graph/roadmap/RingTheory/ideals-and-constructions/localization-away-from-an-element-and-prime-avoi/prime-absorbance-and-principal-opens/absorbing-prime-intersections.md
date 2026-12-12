# Prime absorbance for arbitrary families

Let $R$ be a commutative ring with $1\ne0$. It has **prime absorbance** (it is *properly zipped*) if for every prime ideal $\mathfrak p$ and every family of prime ideals $(\mathfrak q_i)_{i\in I}$,

$$\bigcap_{i\in I}\mathfrak q_i\subseteq\mathfrak p\quad\Longrightarrow\quad \mathfrak q_i\subseteq\mathfrak p\text{ for some }i\in I.$$

The individual prime on the right of the initial containment is fixed. The intersection may have infinitely many terms; testing only finite families is not the definition.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../../../commutative-rings/products-and-powers-of-ideals/radical-intersection-primes.md), for prime ideals and the intersection of an empty family of ideals.

## Proof depends on

None; this is a definition.

## Expansion

Use containment between ideals of the ring. Quantify over the whole family before choosing a member, and treat an empty intersection as the unit ideal.

## Sources

- A. Tarizadeh and J. Chen, [*Avoidance and absorbance*](https://arxiv.org/pdf/2006.12332v1), arXiv:2006.12332v1 (22 June 2020), §4, opening definition, p. 6; the global ring convention is on p. 2. Published in *Journal of Algebra* 582 (2021), 88–99.
