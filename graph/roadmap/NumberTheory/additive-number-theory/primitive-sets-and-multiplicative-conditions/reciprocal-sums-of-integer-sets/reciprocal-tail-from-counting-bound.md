# Reciprocal tails under a logarithmic counting bound

Let $A$ be a set of positive integers and put $A(t)=\#\{n\in A:n\le t\}$
for real $t\ge 0$. Let $k\ge 2$ be an integer, $C>0$ and $T>1$ real,
and $\log$ the natural logarithm. Suppose that

$$
A(t)\le \frac{Ct}{(\log t)^k}\qquad(t\ge T).
$$

Then $\sum_{n\in A}1/n$ converges, and for every real $x\ge T$,

$$
\frac{A(x)}{x}+\sum_{\substack{n\in A\\n>x}}\frac1n
\le \frac{C}{(k-1)(\log x)^{k-1}}.
$$

## Depends on

- [Counting function of a set](../../../../Combinatorics/additive-combinatorics/additive-bases/exact-additive-complements/counting-function.md) at $\lfloor t\rfloor$
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Abel summation with a differentiable weight](../../../arithmetic-functions/abel-summation-with-a-differentiable-weight/converting-a-weighted-sum-to-an-integral-of-part.md)

## Expansion

- The reciprocal-weight summation identity on $x<n\le y$ with both endpoint terms.
- The tail integral of $1/(t(\log t)^k)$ from $x>1$ to infinity.

## Sources

- Mathlib, [`Real.log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L44-L45), for the logarithm convention only. The convergence and tail bound are derived here.
