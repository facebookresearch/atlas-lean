# Real numbers as fast rational sequences

Use the following codes in $\mathsf{RCA}_0$. Represent an integer $m-n$ by the least
numerical pair code $\langle m,n\rangle$ for this difference: $\langle m,n\rangle$ and
$\langle i,j\rangle$ represent the same difference when $m+j=n+i$. For a rational
$a/b$, use the least pair code of integer codes $a,b$ with $b>0$ representing that
fraction, where $(a,b)$ and $(c,d)$ with positive denominators agree when $ad=bc$.
Rational arithmetic and order are those of the represented fractions.

A real code $x$ is a function graph $\mathbb N\to\mathbb Q$ with values $q_i$ satisfying

$$
\forall m\,\forall n\ge m\quad |q_m-q_n|\le 2^{-m}.
$$

For $y$ with values $r_i$, put $x\le_{\mathbb R} y$ when
$\forall k\,(q_k\le r_k+2^{1-k})$. Strict comparison $x<_{\mathbb R}y$ means
$\neg(y\le_{\mathbb R}x)$. A rational used as a real denotes the constant sequence.
In particular $x\in[0,1]$ means $0\le_{\mathbb R}x\le_{\mathbb R}1$.
These conventions specify the codes and comparisons for interval covers, without
selecting a unique code for each real.

## Depends on

- [Recursive comprehension: RCA₀](rca.md)
- [Pairs, functions and finite sequences](sequence-codes.md)

## Proof depends on

None.

## Sources

- J. M. Barrett, [*The reverse mathematics of Cousin’s lemma*](https://arxiv.org/abs/2011.13060v1),
  honours thesis, Victoria University of Wellington, 2020, Definitions 5.1.1–5.1.6 and
  the order convention on p. 26. The rate bound here is non-strict as in Definition 5.1.5.
- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, §I.4, pp. 10–12
  (integer and rational representatives), and Definition I.8.1 (the related **strict**
  rate convention).
