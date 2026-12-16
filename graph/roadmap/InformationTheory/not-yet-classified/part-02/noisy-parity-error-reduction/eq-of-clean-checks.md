# Exact recovery with intact checks

Take finite bit and check sets with every data bit in
$D\ge8$ parity checks. Suppose each set $S$ of at most $K$ data bits has at least $3D|S|/4$
checks touching it exactly once. If the observed checks are the true parity labels and $a$
initial data bits are wrong with $a(D+1)\le K$, every run that flips strict-majority
violations until none remain recovers the true data.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §18.2, Algorithm 18.2.1 and Lemma 18.2.1, pp. 374–375. For the book’s code family the noisy-check estimate gives recovery when check errors vanish. Here that consequence is proved for any finite incidence family satisfying the stated D, K and unique-neighbor conditions.
