# Finite intersections for independent functions

Let $\mu$ be a measure on a measurable space $\Omega$. For each index
$i$ in a set $I$, let $f_i$ map $\Omega$ into a measurable space $E_i$.
Suppose the functions are mutually independent under $\mu$: their pullback
$\sigma$-algebras $\sigma(f_i)$ are independent, meaning that the product
formula below holds for every finite $J\subseteq I$, the empty set included,
and every choice of $A_i\in\sigma(f_i)$ for $i\in J$. The empty set gives
$\mu(\Omega)=1$, so $\mu$ is necessarily a probability measure.
Here $\sigma(f_i)$ consists of the inverse images under $f_i$ of measurable
subsets of $E_i$.

Let $J\subseteq I$ be finite and let $(A_i)_{i\in I}$ be subsets of
$\Omega$ with $A_i\in\sigma(f_i)$ for every $i\in J$. Then

$$
\mu\left(\bigcap_{i\in J} A_i\right)=\prod_{i\in J}\mu(A_i).
$$

For $J=\varnothing$ the intersection is $\Omega$ and the product is $1$.
No measurability of $f_i$ for the given $\sigma$-algebra on $\Omega$ is
required; $\mu$ on arbitrary subsets denotes its underlying outer measure.

## Sources

- [Mathlib, `ProbabilityTheory.iIndepFun_iff_iIndep`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Basic.lean#L231-L234) and [`ProbabilityTheory.iIndepFun.meas_biInter`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Basic.lean#L260-L262).
