# Bounded iteration of a polynomial-time TM2 computation

Let $h$ be a polynomial-time TM2
computation of $f : \beta \to \beta$ with respect to an encoding $e$ of $\beta$ as lists over an
alphabet, used for both its input and its output, and let $c \in \mathbb{N}$ be such that
$|e(f(b))| \le |e(b)| + c$ for every $b \in \beta$. This is the polynomial-time TM2
computation, with respect to $e$ for both input and output, of the map sending $b \in \beta$ to
$f^{n+1}(b)$, where $n$ is the length of $e(b)$. Its machine is the iterated machine of the
machine $M$ of $h$: it copies its input symbol by symbol onto a counter, restoring the input
through a scratch stack, then runs $M$ once more than the length of the counter, moving each output
of $M$ but the last back onto the input stack of $M$, with output symbols translated into input
symbols through the alphabet bijections of $h$. Its input and output alphabet bijections are those
of $h$, and its time bound is the polynomial
$4X + 2 + (X + 1)(T \circ L + 4L + 3)$, where $T$ is the time bound of $h$ and
$L = X + (X + 1)c$.

## Sources

- derived here.
