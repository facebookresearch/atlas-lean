# Alternating padding code for infinite words

Let $\Sigma$ be a finite alphabet and let $A,B,0$ be three distinct letters not in $\Sigma$. Write $\Gamma=\Sigma\cup\{A,B,0\}$. The code $h:\Sigma^\omega\to\Gamma^\omega$ replaces the $i$th letter $x_i$ ($i\ge1$) by the block $M_i0^i x_i$, where $M_i=A$ for odd $i$ and $M_i=B$ for even $i$. Thus

$$
h(x)=A0x_1\,B0^2x_2\,A0^3x_3\,B0^4x_4\cdots .
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), §4, the coding before Lemma 4.2.
