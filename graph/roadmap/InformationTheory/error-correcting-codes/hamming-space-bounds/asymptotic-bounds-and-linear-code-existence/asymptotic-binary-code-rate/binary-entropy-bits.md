# Binary entropy in bits

For a real number $p$,

$$H(p)=-p\log_2p-(1-p)\log_2(1-p),\qquad 0\log_20=0.$$

For $0\le p\le1$ this is the entropy in bits of a random bit that equals $1$ with probability $p$.
It is `Real.binEntropy`, which is in nats, divided by $\ln 2$. Outside $[0,1]$ the formula reads
$\log_2x$ as $\log_2|x|$ and has no meaning as an entropy.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §3.3, Definition 3.3.1 with $q=2$, p. 61.
