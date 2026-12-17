# Worst-input recovery from an approximate truth table

Let $E$ encode Boolean functions
on inputs $I$ as Boolean words on a finite coordinate set $J$. For each input and seed in a
finite set $R$, a decoder tree has depth at most $q$. Assume that for every table $f$ and
received word differing from $E(f)$ on at most one tenth of $J$, the trees recover $f(i)$ on
at least two thirds of the seeds for each $i$. Let $A$ have deterministic answer bits with
this accuracy for the particular $f$ and cost at most $K$ per call. For each requested input,
the simulation succeeds on at least two thirds of the seeds and costs at most $1+q(K+1)$
steps for every seed. The probability interpretation uses nonempty uniform seed and coordinate
sets; the count inequalities themselves require no division.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.4, Lemma 24.4.6, pp. 473–474. With a polylogarithmic local decoder and at most one tenth error in the encoded truth table, the source obtains success at least two thirds on each input. Here a finite seed count and the bound 1+q(K+1) are proved for the supplied cost model.
