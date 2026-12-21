# Exact count of pairs with bounded exceptional support

Fix a binary word $u$ of length $n$ and a budget $s$. The ordered pairs $(v,w)$ with at most $s$
exceptional coordinates number $\sum_{j=0}^s\binom nj3^j$. Coincident words are allowed in this
count. At each exception there are three possible ordered bit pairs other than $(u_i,u_i)$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.10(2), p. 91, asks for an upper bound on triangles. Here the sum of binomial terms counts a larger envelope of ordered pairs exactly; it includes coincident words and is not itself the triangle count.
