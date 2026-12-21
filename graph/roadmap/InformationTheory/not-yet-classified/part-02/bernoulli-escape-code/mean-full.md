# Full dictionary and fair-source endpoint

At threshold $r=n$ every $n$-bit word belongs to the dictionary. The encoder spends one tag
and exactly $n$ index bits, so its mean length is $n+1$ for every Bernoulli probability $p$.
For $p=1/2$ this gives limiting rate one, rather than an entropy target below one.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(2), p. 130, writes $H_2(p+\varepsilon)$, not $H_2(p)+\varepsilon$. For fair bits the formal construction instead has exact length $n+1$ with full dictionary, and rate tending to one.
