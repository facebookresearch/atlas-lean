# An increment matches at most one later decrement

Consider a labeled infinite data word satisfying the [two-position counter-instruction rules](two-position-counter-instructions.md). Fix a counter $c_k$, where $k$ is one of the two data variables $x,y$, and an instruction position $i$ labeled by an increment of $c_k$. There is **at most one** later instruction position $j$ labeled by a decrement of $c_k$ at which $k$ has the same value as at $i$. The assertion does not require a matching decrement to exist.

**Proof.** The decrement rule makes the principal value at a decrement final: neither $x$ nor $y$ can carry it at any strictly later position. Thus once a decrement has matched the increment, no later decrement can match it again.

## Depends on

- [Two-position encoding of counter instructions](two-position-counter-instructions.md)

## Proof depends on

- [The decrement clause of the two-position encoding](two-position-counter-instructions.md)

## Sources

- D. Figueira, A. Majumdar and M. Praveen, [“Playing with Repetitions in Data Words Using Energy Games”](https://arxiv.org/pdf/1802.07435v7), *Logical Methods in Computer Science* 16(3):1 (2020), §6, p. 1:25: explanation of the third rule and the paragraph beginning “From these rules”; p. 1:28 for the decrement formula.
