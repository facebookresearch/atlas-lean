# Powers of regular sequences

Let $R$ be a ring, let $M$ be an $R$-module, and let $r \geq 0$ be an integer.
Let $f_1,\ldots,f_r \in R$, and let $e_1,\ldots,e_r$ be positive integers.
Then $f_1,\ldots,f_r$ is an
[$M$-regular sequence](../../regular-sequence.md) if and only if
$f_1^{e_1},\ldots,f_r^{e_r}$ is an
[$M$-regular sequence](../../regular-sequence.md).

## Expansion

Proof inputs:
- Prove that in a short exact sequence of $R$-modules $0 \to M' \to M \to M'' \to 0$, a sequence regular on $M'$ and on $M''$ is regular on $M$, using the snake lemma (cited in the proof of Stacks Lemma 10.68.9).
- Prove the case of length one and complete the induction on $r$ in the proof of Stacks Lemma 10.68.9.

## Depends on

- [Regular sequence on a module](../../regular-sequence.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.68 (Regular sequences), Lemma 10.68.9.
