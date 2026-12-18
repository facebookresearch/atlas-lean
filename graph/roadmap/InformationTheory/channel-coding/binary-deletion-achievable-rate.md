# Achievable rates for independent binary deletions

Fix $d\in[0,1]$. Measure the rate in bits per input bit, not per surviving bit.
A real number $R\ge 0$ is **achievable** at deletion probability $d$ if there is a sequence
of tolerances $\lambda_n\in[0,1]$ with $\lambda_n\to 0$ as $n\to\infty$ such that for every
sufficiently large positive integer $n$ there is a length-$n$ code $(\mathcal C_n,D_n)$ with

$$
|\mathcal C_n|=\left\lceil 2^{nR}\right\rceil,
\qquad
\Pr[D_n(Y_x)=x]\ge 1-\lambda_n \quad (x\in\mathcal C_n).
$$

Here $Y_x$ is the single received subsequence of $x$. The same tolerance applies to all
codewords at a given length. The quantifier over lengths is not restricted to a subsequence.

## Depends on

- [Codes for one use of a binary deletion block](binary-deletion-block-code.md)

## Proof depends on

None. This is a definition.

## Sources

- M. Cheraghchi and J. Ribeiro, [*An Overview of Capacity Results for Synchronization Channels*](https://arxiv.org/pdf/1910.07199v2), §1.3, p. 4 (units) and §2, Definition 1, p. 5, with input alphabet $\{0,1\}$ and the deletion law of §1.1, p. 2.
