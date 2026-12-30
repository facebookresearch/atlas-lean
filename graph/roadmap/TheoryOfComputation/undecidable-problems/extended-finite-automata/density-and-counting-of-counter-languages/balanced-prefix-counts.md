# Counting balanced prefixes around a fixed word

Fix a nonempty word $w$ over a finite alphabet $\Sigma$. Let $a,b,1$ be distinct letters outside $\Sigma$, and let $|x|_c$ count the occurrences of $c$ in $x$. Consider the language

$$
C_w=\{xw1^n : x\in\{a,b\}^+,\ n\ge 1,\ |x|_a=|x|_b=n\}.
$$

**Lemma.** For every positive integer $n$, the number of distinct words of length $|w|+3n$ in $C_w$ is $\binom{2n}{n}$. The prefix is required to be nonempty.

## Depends on

- [Count At Length](../count-at-length.md)

## Proof depends on

- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md)

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, *On counting functions and slenderness of languages*, Theoretical Computer Science 777 (2019), 356–378; [arXiv:1903.03504v1](https://arxiv.org/pdf/1903.03504v1), §6, proof of Theorem 27, p. 17, description of the intersection for a fixed middle word and the count immediately before the generating function; proof of Theorem 29, p. 18, test 1 and the halting case.
