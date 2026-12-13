# Superlinear Boolean Circuit Lower Bounds for Explicit Functions in NP

It is open whether some language in $\mathsf{NP}$ requires Boolean circuits over the full binary basis of size growing faster than every linear function of the input length; the best lower bounds for explicit functions are close to $3.1n$, although most Boolean functions need circuits of size about $2^n/n$.

A circuit over the basis $B_2$ is a directed acyclic graph whose inputs are the variables $x_1, \dots, x_n$ and whose gates have fan-in two and compute any of the $16$ Boolean functions of two arguments, with unbounded fan-out; its size is the number of gates. For $L \subseteq \{0, 1\}^*$ let $L_n : \{0, 1\}^n \to \{0, 1\}$ be the indicator of $L \cap \{0, 1\}^n$ and $C(L_n)$ the least size of a $B_2$ circuit computing it.

**Question.** Is there a language $L \in \mathsf{NP}$ with

$$\lim_{n \to \infty} \frac{C(L_n)}{n} = \infty\,?$$

The weaker infinitely-often version, $\limsup_{n \to \infty} C(L_n)/n = \infty$, is also open, as is the question for explicit functions with $O(n)$ output bits. The bound on the outputs matters: the $\binom n2$ products $x_i \wedge x_j$ with $i < j$ are distinct functions, so computing all of them needs $\Omega(n^2)$ gates. The restriction to $\mathsf{NP}$ matters: Kannan proved that for every $k$ some language in $\Sigma_2^p$ has no circuits of size $O(n^k)$.

## Depends on

- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

None.

## What would settle it

A positive answer is an explicit $L \in \mathsf{NP}$ and a proof that $C(L_n) \ge c(n) \cdot n$ with $c(n) \to \infty$. A negative answer means that for each $\mathsf{NP}$ language there is a constant $c$ such that $C(L_n) \le cn$ for infinitely many positive $n$. A linear bound at all lengths would suffice but is stronger.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Shannon's counting argument shows that most functions on $n$ bits need circuits of size about $2^n/n$ ([page](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)). For explicit functions, Find, Golovnev, Hirsch and Kulikov prove $(3 + \tfrac{1}{86})n - o(n)$, for affine dispersers, and Li and Yang prove $3.1n - o(n)$, both by gate elimination. Almost-everywhere and infinitely-often lower bounds are compared [here](../infinitely-often.md).

## Sources

- M. G. Find, A. Golovnev, E. A. Hirsch, A. S. Kulikov, "A better-than-3n lower bound for the circuit complexity of an explicit function", *FOCS 2016*, 89-98, [doi:10.1109/FOCS.2016.19](https://doi.org/10.1109/FOCS.2016.19).
- J. Li, T. Yang, "3.1n − o(n) circuit lower bounds for explicit functions", *STOC 2022*, 1180-1193, [doi:10.1145/3519935.3519976](https://doi.org/10.1145/3519935.3519976).
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), [doi:10.1007/978-3-642-24508-4](https://doi.org/10.1007/978-3-642-24508-4).
- R. Kannan, "Circuit-size lower bounds and non-reducibility to sparse sets", *Information and Control* (1982), [doi:10.1016/S0019-9958(82)90382-5](https://doi.org/10.1016/S0019-9958(82)90382-5).
