# Mean error over random checks on the iid erasure channel

Let $q$ be the size of a finite
field and $n>0$. The mask erases symbols independently with probability $p\in[0,1]$ with real
cutoff $r>p$. Under
uniform $h$-row checks the mean error probability on the zero kernel word is at most
$\exp(-2n(r-p)^2)+q^{rn-h}$. For each fixed matrix this is the same error probability as for
every other kernel word. The real threshold $rn$ need not be integral.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.7(3), p. 130, asks for exponentially small average error of random generators below capacity. The explicit finite bound $\exp(-2n(r-p)^2)+q^{rn-h}$ is derived here for random checks, with the same error on every kernel word.
