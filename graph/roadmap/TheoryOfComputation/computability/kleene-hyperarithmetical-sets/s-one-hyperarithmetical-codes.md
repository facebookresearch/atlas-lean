# The S-one presentation of hyperarithmetical codes

Use Moschovakis's enumeration $e\mapsto\{e\}$ of partial computable
functions. Define $0_O=1$, $(t+1)_O=2^{t_O}$, and $e_t=\{e\}(t_O)$ when it
is defined. The notation system $S_1$ is the domain of the least partial
ordinal assignment on $\mathbb N$ with these rules:

1. $|1|=0$.
2. If $|b|$ is defined, then $|2^b|=|b|+1$.
3. If $|e_t|$ is defined for every $t\in\mathbb N$ and
   $|e_t|<|e_{t+1}|$ for every $t$, then $|3\cdot5^e|=\sup_t|e_t|$.

The limit rule tests $\{e\}$ on the finite-ordinal notations $t_O$, not on
all natural-number inputs, and does not require $\{e\}$ to be total.

For $a\in S_1$ define $K_a\subseteq\mathbb N$ by recursion on $|a|$:
$K_1=\mathbb N$, $K_{2^b}=K_b'$ (the Turing jump using Moschovakis's
oracle numbering), and, for $a=3\cdot5^e$,

$$
x\in K_a\quad\Longleftrightarrow\quad (x)_0\in K_{e_{(x)_1}}.
$$

The coordinate functions are those of [Moschovakis's finite-sequence coding](moschovakis-finite-sequence-coding.md).
An $S_1$ hyperarithmetical code is the sequence code $\langle a,e\rangle$
with $a\in S_1$ and $\{e\}^{K_a}$ total. The oracle in $\{e\}^{K_a}$ is
the characteristic function of $K_a$, as in Appendix 6. The code denotes
the set of inputs $x$ for which $\{e\}^{K_a}(x)=1$.

## Depends on

- [Moschovakis's finite-sequence coding](moschovakis-finite-sequence-coding.md)
- [The Turing jump](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/jump.md)
- [Evaluation of oracle codes](../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/oracle-eval.md)

## Sources

- Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer, 2017, pp. 187–208. [Author's 9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), §2A, §2B (H1–H3), §3A, equation (24), and Appendices 4–6. Here $K_a$ denotes the source's $H_a$.
