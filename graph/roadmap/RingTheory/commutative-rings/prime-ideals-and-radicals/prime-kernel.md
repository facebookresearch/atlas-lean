# Prime kernel of a map to a semiring without zero divisors

Let $R$ and $S$ be unital semirings, not necessarily commutative. Suppose $0\ne 1$ in $S$ and $uv=0$ implies $u=0$ or $v=0$ in $S$. For any unital semiring homomorphism $h:R\to S$, the kernel $K=\{r\in R:h(r)=0\}$ is a prime ideal in the following sense: $K$ is a proper left ideal and for all $x,y\in R$,

$$xy\in K\quad\Longrightarrow\quad x\in K\ \text{or}\ y\in K.$$

There is no surjectivity hypothesis.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`RingHom.ker_isPrime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L846-L849), with the product condition in [`Ideal.IsPrime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Prime.lean#L40-L44).
