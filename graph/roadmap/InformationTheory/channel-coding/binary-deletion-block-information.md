# Finite-block mutual information for binary deletions

Let $n\ge 1$ be an integer and $d\in[0,1]$. Draw $X$ from a probability distribution $P$
on $\{0,1\}^n$. Conditional on $X=x$, let $Y$ have the law of a single deletion trace of $x$
at probability $d$. The possible output alphabet is taken to be the finite set
$\bigcup_{k=0}^n\{0,1\}^k$, where length zero contributes the empty word.

The normalized block information maximum is

$$
C_n(d)=\frac{1}{n}\max_{P} I(X;Y).
$$

Mutual information is measured in bits. The maximization allows all input probability
vectors on the $2^n$ words, not just uniform distributions on codebooks. The normalization
uses the input length $n$ even though the output length is random.

## Depends on

- [Binary deletion experiment and trace sample budgets](trace-reconstruction/deletion-experiment.md): the one-trace law.
- [Mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

None. This is a definition.

## Sources

- M. Cheraghchi and J. Ribeiro, [*An Overview of Capacity Results for Synchronization Channels*](https://arxiv.org/pdf/1910.07199v2), §1.1, p. 2, §1.3, pp. 4–5 and §2, equation (6), p. 6.
