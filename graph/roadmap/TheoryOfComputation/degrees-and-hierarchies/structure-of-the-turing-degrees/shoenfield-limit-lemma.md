# Shoenfield limit lemma

A set is computable from the halting problem exactly when its characteristic function is the pointwise limit of a computable sequence of functions.

**Theorem (Shoenfield, 1959).** Let $K$ be the halting set and $\chi_A$ the characteristic function of $A \subseteq \mathbb{N}$. Then $A \le_T K$ if and only if there is a total computable $g : \mathbb{N} \times \mathbb{N} \to \{0,1\}$ such that for every $n$ the sequence $(g(n,s))_{s \in \mathbb{N}}$ is eventually constant with value $\chi_A(n)$.

$$
\chi_A(n) = \lim_{s \to \infty} g(n, s) \quad \text{for all } n \in \mathbb{N}.
$$

## Expansion

If $A = \Phi^K$, let $g(n,s)$ be the value of $\Phi^{K_s}(n)$ computed in $s$ steps from the stage-$s$ approximation $K_s$ (and $0$ if it has not converged); the use principle shows these values stabilize to $\chi_A(n)$. Conversely, if $g$ exists, then the modulus $m(n)$, the least stage after which $g(n,\cdot)$ is constant, is computable from $K$ by asking whether there is a later change, so $\chi_A(n) = g(n, m(n))$ is computable from $K$.

Key unstated prerequisites needed before this node is ready for formalization:

- A computable enumeration $(K_s)$ of the halting set
- The use principle for oracle computations
- Moduli of convergence of computable approximations

## Depends on

- [Halting set](../turing-reducibility/halting-set.md)
- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)

## Proof depends on

- [Halting set](../turing-reducibility/halting-set.md)
- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Post's theorem: $\Delta_{n+1}$ sets and the jump](../post-jump.md)

## Sources

- J. R. Shoenfield, "On degrees of unsolvability", *Annals of Mathematics* (2) 69 (1959), 644–653, [https://doi.org/10.2307/1970028](https://doi.org/10.2307/1970028) (the limit lemma).
