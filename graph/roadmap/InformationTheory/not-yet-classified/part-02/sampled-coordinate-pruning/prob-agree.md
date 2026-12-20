# Chance that a fixed word matches every draw

For two length-$N$ words $c,y$ over any alphabet with decidable equality, where $N>0$, sampling
$t$ independent uniform coordinates gives agreement at all draws with probability
$(1-\Delta(c,y)/N)^t$. Here $\Delta$ counts positions, not scalar components inside symbols.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(2), p. 368, uses the agreement probability of a nearby candidate. Here the exact probability (1−Δ(c,y)/N)^t is proved for any two words and uniform independent coordinate draws.
