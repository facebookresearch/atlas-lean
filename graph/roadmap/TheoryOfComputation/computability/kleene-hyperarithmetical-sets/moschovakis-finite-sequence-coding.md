# Moschovakis's finite-sequence coding

Let $p_i$ be the $(i+1)$-st prime in increasing order. A sequence of natural
numbers $(u_0,\ldots,u_{n-1})$ has code

$$
\langle u_0,\ldots,u_{n-1}\rangle=\prod_{i<n}p_i^{u_i+1}.
$$

The empty sequence has code $1$. For a valid sequence code $x$ of length
$n$ and $i<n$, its coordinate $(x)_i$ is $u_i$. The jump definitions use
Moschovakis's recursive coordinate functions; Appendix 4 specifies their
values on valid codes and in-range indices. The brackets do not denote
an arbitrary pairing bijection.

## Sources

- Y. N. Moschovakis, *Hyperarithmetical Sets*, in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Springer, 2017, pp. 187–208. [Author's 9 November 2016 version](https://www.math.ucla.edu/~ynm/papers/hyp.pdf), Appendix 4, "Sequence coding in N".
