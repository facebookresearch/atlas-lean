# A minimal prime inside a given prime

Let $I$ be an ideal of a commutative semiring $R$ with identity, and let $\mathfrak q$ be a prime ideal of $R$ containing $I$. There is a prime ideal $\mathfrak p$ with

$$
I \subseteq \mathfrak p \subseteq \mathfrak q
$$

such that no prime ideal strictly contained in $\mathfrak p$ contains $I$. In particular, $\mathfrak p$ may equal $\mathfrak q$.

## Sources

- Mathlib, [`Ideal.exists_minimalPrimes_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Basic.lean#L72-L88).
