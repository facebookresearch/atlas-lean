# Bounded iteration of a polynomial-time function is polynomial-time

Let $\beta$ be a type
with a canonical bitstring encoding $e$, let $f : \beta \to \beta$ be polynomial-time computable,
and let $c \in \mathbb{N}$ be such that $|e(f(b))| \le |e(b)| + c$ for every $b \in \beta$. Then
the map sending $b \in \beta$ to $f^{n+1}(b)$, where $n$ is the length of $e(b)$, is
polynomial-time computable.

## Sources

- derived here.
