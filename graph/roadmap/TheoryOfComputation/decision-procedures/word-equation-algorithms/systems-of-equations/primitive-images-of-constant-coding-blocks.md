# Nonperiodic images of the constant-coding blocks are primitive

Every nonperiodic morphism maps the blocks $A_0, \dots, A_{k+1}$ and $B$ over two letters, from which the words coding constants are built, to primitive words.

Let $k \ge 1$ and let $a \neq b$ be letters. Define

$$
A_i = a^i\, b^2\, a^{k - i + 1} \quad (0 \le i \le k + 1), \qquad B = A_k^2\, A_{k+1}^2\, A_k^2 .
$$

Let $\Sigma$ be an alphabet and let $\beta : \{a, b\}^* \to \Sigma^*$ be a morphism with $\beta(ab) \neq \beta(ba)$. Then the words $\beta(A_0), \dots, \beta(A_{k+1})$ and $\beta(B)$ are [primitive](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md).

## Depends on

- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)

## Proof depends on

- [Nonperiodic morphisms preserve primitivity of binary words](nonperiodic-morphisms-preserve-primitivity-of-binary-words.md)
- [Nonperiodic morphisms of a binary alphabet are injective](nonperiodic-binary-morphisms-are-injective.md)

## Expansion

Each $A_i$ has $k + 1 \ge 2$ occurrences of $a$ and exactly two of $b$, which are adjacent, and $A_i$ is primitive: if $A_i = w^m$ with $m \ge 2$, then $m$ divides the number $2$ of occurrences of $b$, so $m = 2$ and $w$ contains exactly one $b$; the two occurrences of $b$ in $w^2$ are adjacent only if $w = b$, whereas $A_i$ contains $a$. So $\beta(A_i)$ is primitive by the theorem on nonperiodic images of binary primitive words, applied to $W = A_i$ and $\alpha = \beta$ with $y = a$, $z = b$.

Let $\gamma : \{0, 1\}^* \to \Sigma^*$ be the morphism with $\gamma(0) = \beta(A_k)$ and $\gamma(1) = \beta(A_{k+1})$, so that $\beta(B) = \gamma(001100)$. The word $001100$ has four occurrences of $0$ and two of $1$, and it is primitive: a power $w^m$ with $m \ge 2$ would need $m$ to divide $4$ and $2$, so $m = 2$, but $001 \neq 100$. The words $A_k A_{k+1} = a^k b^2 a^{k+2} b^2$ and $A_{k+1} A_k = a^{k+1} b^2 a^k b^2 a$ differ, at position $k + 1$, so $\gamma(01) = \beta(A_k A_{k+1}) \neq \beta(A_{k+1} A_k) = \gamma(10)$ because $\beta$ is injective. The same theorem, applied to $W = 001100$ and $\alpha = \gamma$ with $y = 0$, $z = 1$, shows that $\beta(B)$ is primitive.

## Sources

- Aleksi Saarela, "Hardness Results for Constant-Free Pattern Languages and Word Equations", ICALP 2020, LIPIcs 168, Article 140 (2020), https://doi.org/10.4230/LIPIcs.ICALP.2020.140, Lemma 15, item 1, and its proof (Section 5, "Noncommuting satisfiability"), with Theorem 7 and Theorem 1, item 4 (Section 2)
