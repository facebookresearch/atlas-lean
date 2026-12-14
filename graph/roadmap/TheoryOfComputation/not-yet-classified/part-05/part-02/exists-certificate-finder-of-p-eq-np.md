# Finding certificates under the assumption that P equals NP

Fix a polynomial $p$ and
a polynomial-time verifier for a binary language $L$: an input $x$ belongs to $L$ exactly when
it has an accepting certificate of length $p(|x|)$. If $\mathsf P=\mathsf{NP}$, some total
polynomial-time function returns such a certificate on every yes input. Its output on a no
input is unrestricted.

## Sources

- S. Arora and B. Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007, §2.5, Theorem 2.19, pp. 55–56 (exact-length certificates).
