# The S-one presentation of hyperarithmetical codes

Fix the standard numbering $e\mapsto\varphi_e$ of unary partial computable
functions. The notation system $S_1$ is the domain of the least partial
ordinal assignment on $\mathbb N$ given by $|1|=0$, $|2^a|=|a|+1$ for a valid
$a$, and $|3\cdot5^e|=\sup_i|\varphi_e(i)|$ when $\varphi_e$ is total, all its
values are valid, and their **ordinal denotations** are strictly increasing.
This is the $S_1$ convention, not the rule using the notation order $<_O$.

For $a\in S_1$ define $K_a\subseteq\mathbb N$ by recursion on $|a|$:
$K_1=\mathbb N$, $K_{2^d}=K_d'$ (the Turing jump), and
$K_{3\cdot5^e}=\{\langle x,i\rangle:x\in K_{\varphi_e(i)}\}$, using a fixed
effective pairing. An $S_1$ hyperarithmetical code is a pair $(a,e)$ with
$a\in S_1$ for which the $e$-th oracle program is total with oracle $K_a$.
It denotes the set of inputs on which that program returns $1$.

## Depends on

- [The Turing jump](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/jump.md)
- [Evaluation of oracle codes](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/oracle-eval.md)

## Sources

- Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer, 2017, pp. 187–208. [Author's 9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), §2A, §2B (H1–H3), and §3A, equation (24). Here $K_a$ names that source's $H_a$ to distinguish the base convention.
