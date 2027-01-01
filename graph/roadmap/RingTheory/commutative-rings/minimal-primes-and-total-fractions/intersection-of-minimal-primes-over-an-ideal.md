# The radical as an intersection of minimal primes over an ideal

Let $I$ be an ideal of a commutative semiring $R$ with identity. Write $\operatorname{Min}_R(I)$
for the prime ideals minimal under inclusion among those containing $I$. Then

$$
\bigcap_{\mathfrak p\in\operatorname{Min}_R(I)}\mathfrak p=\sqrt{I}.
$$

Here $x\in\sqrt I$ means $x^n\in I$ for some integer $n\ge 0$. An empty intersection means the whole
semiring, in particular when $I=R$.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Ideal.sInf_minimalPrimes`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Basic.lean#L113-L123 "Ideal.sInf_minimalPrimes"), with [`Ideal.IsMinimalPrime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Basic.lean#L37 "Ideal.IsMinimalPrime") and [`Ideal.minimalPrimes`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Basic.lean#L54-L55 "Ideal.minimalPrimes") for the indexing condition, and [`Ideal.radical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L794-L799 "Ideal.radical") for the power convention.
