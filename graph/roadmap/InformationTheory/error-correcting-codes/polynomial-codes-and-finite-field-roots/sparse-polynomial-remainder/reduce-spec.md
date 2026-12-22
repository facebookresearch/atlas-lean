# Remainder, gcd, and cost bound

Let $f$ be monic of positive degree over a field and
let a list of $t$ entries represent $h$, with each stored exponent at most $D$. The output
$R$ equals the monic remainder of $h$, satisfies $\deg R\lt \deg f$, and replacing $h$ by $R$
preserves Euclid's gcd with $f$ as the first argument. At most $2t\lceil\log_2(D+1)\rceil$
modular multiplications are used. The exponent bound concerns stored entries, even if terms cancel.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, Appendix D, §D.7.3, Lemma D.7.5, p. 538. The source gives polynomial time in deg(f), sparsity and log D. Here a monic modulus and exponents bounded per stored entry yield at most 2t⌈log₂(D+1)⌉ modular multiplications; this is not a bit-time bound.
