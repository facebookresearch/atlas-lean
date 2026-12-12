# Regular words and the regular syndrome decoding problem

Fix natural numbers $w$ (the number of chunks) and $m$ (the chunk size). A binary word of length $n = wm$ is indexed by pairs $(j, i)$ of a chunk $j \in \{1, \dots, w\}$ and a position $i \in \{1, \dots, m\}$ in that chunk. Such a word $x$ is **regular** if each of its $w$ chunks has exactly one nonzero coordinate: for every $j$ there is exactly one $i$ with $x_{(j, i)} \ne 0$. With $w = 0$ the empty word is regular, and with $w > 0$ and $m = 0$ no word is.

Let $H$ be a binary matrix whose columns are indexed by the $n$ pairs $(j, i)$ and whose rows are indexed by an arbitrary set, and let $y$ be a binary vector indexed by the rows. The **regular syndrome solutions** of $(H, y)$ are the regular words $x$ whose [syndrome](../linear-codes/syndrome.md) $Hx$ equals $y$. The **regular syndrome decoding problem** asks, given $H$ and $y$, for one of these solutions; nothing promises that one exists.

## Remarks

The source's claims beyond the statement above.

- A word is regular exactly when [each chunk has Hamming weight one](is-regular-word-iff-hamming-norm-chunks.md), and [a regular word has Hamming weight $w$](hamming-norm-eq.md).
- Placing a $1$ at one chosen position in each chunk is [a bijection from the choices of one position per chunk onto the regular words](bij-on-regular-word-of-positions.md).
- At syndrome $0$ the solutions are [the regular words of the code with parity-check matrix $H$](regular-syndrome-solutions-zero.md).

## Context

Graduate. Regular syndrome decoding is the hardness assumption behind the code-based hash functions of Augot, Finiasz and Sendrier and behind code-based signatures built in the syndrome-decoding-in-the-head paradigm.

## Sources

- D. Augot, M. Finiasz and N. Sendrier, "A Family of Fast Syndrome Based Cryptographic Hash Functions", Mycrypt 2005, Lecture Notes in Computer Science 3715, 2005.
- T. Feneuil, A. Joux and M. Rivain, "Syndrome Decoding in the Head: Shorter Signatures from Zero-Knowledge Proofs", Advances in Cryptology (CRYPTO 2022), 2022.
- E. Carozza, G. Couteau and A. Joux, "Short Signatures from Regular Syndrome Decoding in the Head", Advances in Cryptology (EUROCRYPT 2023), 2023.
