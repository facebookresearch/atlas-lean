# One counter simulates several counters on padded words

Let $\mathcal A$ be a [real-time Büchi $k$-counter automaton](real-time-buchi-one-counter-automata.md), $k\ge1$, over a finite alphabet $\Sigma$ that does not contain the letter $0$. Let $C=p_1p_2\cdots p_k$ be the product of the first $k$ primes and $K=C^2$. For an infinite word $x=x_1x_2x_3\cdots$ over $\Sigma$ put

$$
h_K(x)=x_1\,0^{K}\,x_2\,0^{K^2}\,x_3\,0^{K^3}\cdots,
$$

so that the letter $x_n$ is followed by $K^n$ letters $0$.

One can compute from $\mathcal A$ a real-time Büchi one-counter automaton $\mathcal B$ over $\Sigma\cup\{0\}$ such that for every $x\in\Sigma^\omega$

$$
h_K(x)\in L(\mathcal B)\iff x\in L(\mathcal A).
$$

Nothing is asserted about words over $\Sigma\cup\{0\}$ that are not of the form $h_K(x)$.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md), also for Büchi automata with several counters.

## Proof depends on

- [Euclid's lemma: a prime dividing a product of integers divides one of the factors](../../../../NumberTheory/primes-primality/divisibility-factorization/integer-division-parity-and-units/euclid-lemma.md), for $p_i\mid p_1^{c_1}\cdots p_k^{c_k}$ exactly when $c_i\ge1$, the $p_j$ being distinct primes.
- A product of distinct primes each dividing $v$ divides $v$ (plain text; Mathlib, `Finset.prod_primes_dvd`), and for $p_i\mid C$ one has $p_i\mid v$ exactly when $p_i\mid(v\bmod C)$ (plain text; Mathlib, `Nat.dvd_mod_iff`). A subproduct of the $p_j^{c_j}$ divides the full product (Mathlib, `Finset.prod_dvd_prod_of_subset`), a product of powers is the power of the product (Mathlib, `Finset.prod_pow`), and $(Cv)\bmod C^2=C\,(v\bmod C)$ (Lean core, `Nat.mul_mod_mul_left`).
- Exact division: $aC/b$, $KCb/a$ and $av/b$ are integers with $(av/b)\,b=av$ when $b\mid C$, $a\mid C$ and $b\mid v$ (plain text; Mathlib, `Nat.div_mul_cancel`).
- The power bounds $v_n\le C^n$ and $C^{n+1}\le C^{2n}$ for $n\ge1$ (plain text; Mathlib, `Finset.prod_le_prod`, `pow_le_pow_right₀`).
- A finite automaton can count modulo a fixed integer and compose finitely many such counts with its states (plain text).

## Expansion

- Formalize the statement.

## Sources

- Olivier Finkel, "Highly Undecidable Problems For Infinite Computations", *RAIRO - Theoretical Informatics and Applications* 43(2), 2009, pp. 339–364, doi:[10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001), in the numbering of arXiv:0901.0373v1, Lemma 3.8 (not read; unverified), for a simulation of eight counters by one counter with the product of the first eight primes. The statement and the constant $K=C^2$ are derived here.
