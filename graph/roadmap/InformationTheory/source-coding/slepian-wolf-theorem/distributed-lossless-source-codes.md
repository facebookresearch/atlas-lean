# Distributed lossless source codes and achievable rate pairs

Let $\mathcal{X}$ and $\mathcal{Y}$ be finite sets and let $p$ be a probability mass function on
$\mathcal{X} \times \mathcal{Y}$, the joint law of a pair $(X, Y)$. For $n \ge 1$ let
$(X_1, Y_1), \dots, (X_n, Y_n)$ be independent pairs, each with law $p$, and write
$X^n = (X_1, \dots, X_n)$ and $Y^n = (Y_1, \dots, Y_n)$.

For real numbers $R_1, R_2$ and an integer $n \ge 1$, a distributed source code of block length $n$
with rates $(R_1, R_2)$ consists of:

- integers $M_1, M_2 \ge 1$ with $M_1 \le 2^{n R_1}$ and $M_2 \le 2^{n R_2}$;
- an encoder $f_1 : \mathcal{X}^n \to \{1, \dots, M_1\}$, which sees only the first block;
- an encoder $f_2 : \mathcal{Y}^n \to \{1, \dots, M_2\}$, which sees only the second block;
- a decoder $g : \{1, \dots, M_1\} \times \{1, \dots, M_2\} \to \mathcal{X}^n \times \mathcal{Y}^n$.

Its error probability is

$$P_e^{(n)} = \Pr\big[g(f_1(X^n), f_2(Y^n)) \ne (X^n, Y^n)\big].$$

A rate pair $(R_1, R_2)$ is achievable for $p$ if there are codes $C_n$, one for each $n \ge 1$, with
$C_n$ of block length $n$ and rates $(R_1, R_2)$, whose error probabilities tend to $0$ as
$n \to \infty$. Since $M_1, M_2 \ge 1$, a code exists only when $R_1 \ge 0$ and $R_2 \ge 0$, so no pair
with a negative rate is achievable.

## Remarks

The source's claims beyond the statement above. El Gamal and Kim write the index sets as
$[1 : 2^{nR_1})$ and $[1 : 2^{nR_2})$ and also let the decoder declare an error; here the index sets
are $\{1, \dots, M_i\}$ with $M_i \le 2^{nR_i}$ and the decoder always outputs a pair (this page's
convention). They call the closure of the set of achievable rate pairs the optimal rate region
(p. 11-3).

## Depends on

None.

## Proof depends on

None.

## Sources

- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010),
  Lecture Notes 11, "Problem Setup", pp. 11-2 and 11-3. <https://arxiv.org/pdf/1001.3404v4> The arXiv listing (v5) states that the
  notes were converted into the book A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge
  University Press, 2011 (not read; unverified).
