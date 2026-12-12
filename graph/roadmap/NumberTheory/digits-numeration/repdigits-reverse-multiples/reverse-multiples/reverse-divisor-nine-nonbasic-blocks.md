# Outer blocks of non-basic reverse divisors with quotient $9$

Let $n$ be a positive
integer whose decimal reversal is $9n$ and which is not basic, meaning that $n \ne S_r$ for
every $r \ge 0$. Then $n$ begins and ends with the same decimal block
$S_r = 1\,0\,9^r\,8\,9 = 11(10^{r+2}-1)$ for some $r$. For every such $r$, if $r=0$, then
$(11n)^*$ begins with $97$ and ends with $11$; if $r\ge 1$, then $((10^{r+1}+1)n)^*$
(the multiplier has digits $1\,0^r\,1$) begins with $9\,8\,9^{r-1}\,8 = 99 \cdot 10^r - 2$
and ends with $0^r\,1\,1$. Here $x^*$ denotes decimal reversal, and powers of a digit in a
block denote repetition.

The hypothesis that $n$ is not basic is not needed: `reverseDivisor_nine_blocks` proves the
conclusion without it.

## Sources

- Mohamed Ayad and Rachid Bouchenna, “Which Integer Divides the Reverse of Any of Its Multiples?”, INTEGERS 25 (2025), A37, Lemma 3. The printed lemma specifies no quotient; its use in the proof of Proposition 4 is for quotient $9$. A number $x$ begins with $p$ if $x = p \cdot 10^t + m$ for some natural numbers $t,m$ with $m < 10^t$. The final digits are specified by the remainder modulo the corresponding power of $10$.
