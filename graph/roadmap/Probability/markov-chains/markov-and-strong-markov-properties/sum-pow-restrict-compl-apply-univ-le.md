# Mean entrance time under a drift condition

Let $\kappa$ be a kernel on $S$, let
$A \subseteq S$ be measurable, and let $V : S \to \mathbb R$ be nonnegative and measurable with
$\int V \, d\kappa(x) \le V(x) - \delta$ (and $V$ integrable against $\kappa(x)$) for every
$x \notin A$, where $\delta > 0$. Then for $x \notin A$ and every $n$,

$$\sum_{k < n} \kappa_{A^c}^k(x, S) \le V(x) / \delta,$$

where $\kappa_{A^c}$ is `κ.restrict hA.compl`, the kernel $\kappa$ restricted to $A^c$.

When $\kappa$ is a Markov kernel, the term of index $k$ is the probability that the chain started
at $x$ stays outside $A$ at times $1, \dots, k$, so the left side is $\mathbb E_x[\min(\tau_A, n)]$
for the entrance time $\tau_A$ into $A$.

## Sources

- S. Meyn, *Representations and Foster–Lyapunov criteria for stability*, lecture notes, ECE 555, University of Florida (Fall 2008), Theorem 3.2 (Comparison Theorem), p. 14, which is stated there for chains on a countable state space and any stopping time; this is its case $f = \delta$ and $g = 0$ outside $A$, with the stopping time $\min(\tau_A, n)$. Derived here: the statement for a kernel on a measurable space, and its proof by induction on $n$.
