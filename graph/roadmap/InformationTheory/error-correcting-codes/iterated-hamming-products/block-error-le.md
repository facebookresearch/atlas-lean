# Doubly exponential error envelope

For any schedule correcting one bit at each constituent and BSC flip probability $p_1$,
put $c=4^5\,21p_1^2$. At rank $i=t+3$, every message has block-error probability at most
$c^{2^t}/4^{i+2}$. This decays doubly exponentially whenever $c<1$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. The exercise asks for reliability and suggests squaring the previous error bound. The displayed doubly exponential envelope with c=4^5·21p₁² is derived here.
