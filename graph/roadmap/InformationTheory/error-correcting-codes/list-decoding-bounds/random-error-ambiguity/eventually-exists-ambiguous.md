# Uniform ball errors above list-decoding capacity

Fix a finite additive alphabet of
size $q\ge2$, $0\le\rho<1-1/q$, and a rate gap $\gamma>0$. For all sufficiently large $n$,
every nonempty code of base-$q$ rate at least $1-H_q(\rho)+\gamma$ has a codeword at which the
unambiguous fraction is at most $q^{-\gamma n/2}$. Here $H_q$ is normalized by $\log q$;
errors are uniform on the **closed ball** of radius $\lfloor\rho n\rfloor$, not on its outer
shell. All remaining error patterns give at least two distinct radius-compatible codewords.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.24(1), p. 159; The exercise asks for some codeword with overwhelmingly ambiguous random errors when the rate exceeds 1−H_q(ρ) by γ>0. Here for fixed q, ρ<1−1/q and sufficiently large n, uniform errors on the closed radius-⌊ρn⌋ ball leave a unique candidate with probability at most q^(−γn/2), using base-q entropy.
