# A one-counter machine for errors in padded histories

Let $Z$ and $\Sigma$ be as in the [padded history encoding](padded-halting-histories.md). Take three distinct new letters $a,b,1$ and set $A=\Sigma\cup\{a,b,1\}$. Write $|x|_c$ for the number of occurrences of $c$ in $x$.

**Lemma.** From $Z$ one can construct a real-time $\mathrm{NCM}(1,1)$ machine $M$ over $A$ whose rejected words are exactly

$$
A^*\setminus L(M)=\{xw1^n : x\in\{a,b\}^+,\ n\ge 1,\ |x|_a=|x|_b=n,\ w\in H_{\mathrm{odd}}(Z)\cap H_{\mathrm{even}}(Z)\}.
$$

Here $L(M)$ is the language accepted by $M$. The machine is nondeterministic, reads one symbol per move and has one counter with at most one reversal.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 29 (p. 18), $M$ accepts the union of two error languages. The first machine checks the $a$ count and odd steps; the second checks the $b$ count and even steps. Each chooses nondeterministically which error to look for:

- the word is not of the form $xw1^n$ with $x\in\{a,b\}^+$, $w\in\Sigma^+$ and $n\ge 1$;
- the chosen letter occurs in $x$ a number of times different from $n$;
- the middle word does not have the required configuration and separator format;
- two configuration lengths differ, or the initial or halting configuration test fails;
- a step of the chosen parity has an incorrect successor.

## Depends on

- [Padded halting histories with alternate step checks](padded-halting-histories.md)
- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)

## Proof depends on

None.

## Expansion

Separate the error tests into one-reversal constructions. In particular, account for unequal numbers of blocks on opposite sides of the separator. For the successor test, specify how to locate the corresponding positions in the two halves on equal-width inputs, for both parities, without accepting a valid history. The detailed counter operations for these comparisons still need a source.

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, *On counting functions and slenderness of languages*, Theoretical Computer Science 777 (2019), 356–378; [arXiv:1903.03504v1](https://arxiv.org/pdf/1903.03504v1), §2, pp. 3–4 (notation and counters), §6, proof of Theorem 27, p. 17 (the two letter counts), and proof of Theorem 29, p. 18 (tests 1–5, the second machine, their union and its complement).
