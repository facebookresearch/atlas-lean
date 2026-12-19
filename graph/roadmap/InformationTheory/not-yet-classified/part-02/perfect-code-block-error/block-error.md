# Block error for a fixed transmitted word

At length $n$, independently flip each bit
with probability $p\in[0,1]$. For a deterministic word decoder $D$ and a transmitted binary
word $c$, this is the probability that the whole output word differs from $c$. It is not the
expected fraction of incorrect output bits.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS defines the memoryless binary channel with per-bit crossover probability. The finite event
measuring that the entire decoded word differs is defined here.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). The statement and proof here are this formalization's own.
