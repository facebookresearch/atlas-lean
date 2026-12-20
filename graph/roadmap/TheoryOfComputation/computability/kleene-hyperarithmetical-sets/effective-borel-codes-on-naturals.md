# Effective Borel codes for sets of natural numbers

Use Moschovakis's numbering $e\mapsto\varphi_e$ of unary partial computable
functions and his [finite-sequence codes](moschovakis-finite-sequence-coding.md).
The code value $b(c)$ of a natural number $c$ is given by the least partial
function $b:\mathbb N\rightharpoonup\mathcal P(\mathbb N)$ with these rules:

1. $b(\langle 1,t\rangle)=\{t\}$ for every $t\in\mathbb N$.
2. If $b(y)$ is defined, then $b(\langle 2,y\rangle)=\mathbb N\setminus b(y)$.
3. If $\varphi_e$ is total and every $b(\varphi_e(i))$ is defined, then
   $b(\langle 3,e\rangle)=\bigcup_{i\in\mathbb N} b(\varphi_e(i))$.

The effective Borel subsets of $\mathbb N$ are the values of this partial
function. The tags $1,2,3$ are the first coordinates of sequence codes, not
case labels outside the code. Unlike the ordinal limit rule for $S_1$, the
union rule tests $\varphi_e$ on all ordinary natural numbers $i$.

## Depends on

- [Moschovakis's finite-sequence coding](moschovakis-finite-sequence-coding.md)

## Sources

- Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer, 2017, pp. 187–208. [Author's 9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), §3B, equation (25) and the three clauses preceding it, and Appendices 4–5.
