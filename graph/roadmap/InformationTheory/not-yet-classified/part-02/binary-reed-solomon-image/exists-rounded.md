# Rounding an arbitrary target rate

For $t≥1$ and real $0≤R≤1$, take the field of
$Q=2^t$ elements and let $k=\lceil RQ\rceil$. There is a binary basis and full field
enumeration producing a binary Reed–Solomon image of length $tQ$ with actual rate $k/Q$
in $[R,R+1/Q)$. Distinct binary words disagree on a fraction bounded below by
$(1-R)/\log_2(tQ)$, where $R$ here is the requested rate, not the rounded rate.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.1, p. 195; the exercise phrases the target as rate R. Here k=⌈RQ⌉ gives actual rate k/Q in [R,R+1/Q), with the relative-distance bound still expressed using the target R.
