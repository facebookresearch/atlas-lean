# The Goldbach–Euler series equals the double series of reciprocal powers

Let $P=\{a^b:a,b\in\mathbb N,\ a\ge2,\ b\ge2\}$, interpreted as a set. As
series of nonnegative terms,

$$
\sum_{m\in P}\frac1{m-1}=\sum_{n\ge2}\sum_{k\ge2}\frac1{n^k}:
$$

one side converges if and only if the other does, and then the two sums are
equal.

Proof: for $m\in P$, $1/(m-1)=\sum_{j\ge1}m^{-j}$. Write each $m\in P$ as
$a^k$ with $a$ not a perfect power and $k\ge2$, so that the left side is
$\sum_{k\ge2}\sum_{a}\sum_{j\ge1}a^{-jk}$, the middle sum over the integers
$a\ge2$ that are not perfect powers. As $a$ runs over these integers and $j$
over the integers $j\ge1$, $n=a^j$ runs once over all integers $n\ge2$, and
$a^{-jk}=n^{-k}$. Series of nonnegative terms may be rearranged and regrouped
freely.

## Depends on

None.

## Proof depends on

- [Every integer at least 2 is a power of a unique non-perfect power](power-of-a-unique-non-perfect-power.md)

## Sources

- Pelegrí Viader, Lluís Bibiloni and Jaume Paradís, *On a Series of Goldbach
  and Euler*, American Mathematical Monthly 113 (2006), 206–220,
  <https://doi.org/10.2307/27641889>, read in the authors' version
  <https://econ-papers.upf.edu/papers/776.pdf>, §5.1, the first three
  equalities of the displayed chain: the sum over perfect powers, the sum over
  exponents and nonpower bases, its geometric expansion, and the regrouping
  into the double series over $n\ge2$ and $k\ge2$.
