# Counting-regularity in the two cases of the history test

Let $\Sigma$ be a finite alphabet, $a,b,1$ three distinct letters outside it, and $A=\Sigma\cup\{a,b,1\}$. Suppose $C\subseteq A^*$ has one of the two forms considered in the reduction:

- $C=\varnothing$;
- for a single fixed $w\in\Sigma^+$, $C$ consists of the words $xw1^n$ where $x$ is a nonempty word over $\{a,b\}$ containing exactly $n$ copies of each letter, with $n\ge 1$.

**Lemma.** In the first case both $C$ and $A^*\setminus C$ are counting-regular. In the second case neither is counting-regular.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 27 (p. 17) the authors assert that the length generating function $F(z)$ of the fixed-word language in the second case is not rational. For $s=|A|$, the proof of Theorem 29 (p. 19) gives the length generating function of its complement as $1/(1-sz)-F(z)$ and uses the necessity of rationality for counting-regularity.

## Depends on

- [Counting-regularity](../../counting-regular-languages/is-counting-regular.md)

## Proof depends on

- [Regular languages are counting-regular](../../counting-regular-languages/is-counting-regular-of-is-regular.md)
- [Counting balanced prefixes around a fixed word](balanced-prefix-counts.md)
- [Length generating functions of accepted words](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/rational-and-meromorphic-asymptotics/walks-and-transfer-matrices/accepted-word-length-resolvent.md)

## Expansion

Supply a checked proof or a source for the series calculation establishing nonrationality with a nonempty prefix. In particular, verify the coefficients at $|w|$ and at $|w|+3n$ for positive $n$ before using a closed form.

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, *On counting functions and slenderness of languages*, Theoretical Computer Science 777 (2019), 356–378; [arXiv:1903.03504v1](https://arxiv.org/pdf/1903.03504v1), §3, p. 8, text before Theorem 8 and proof of part 4 (rationality test); §6, proofs of Theorems 27 and 28, p. 17 (fixed middle word and complement argument), and Theorem 29, pp. 18–19 (both cases for the counter machine).
