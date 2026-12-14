# Jockusch–Soare hyperimmune-free basis theorem

Every nonempty effectively closed subset of Cantor space contains a member of hyperimmune-free degree, whose computable-from functions are all dominated by computable functions.

**Theorem (Jockusch and Soare, 1972).** A set $\mathcal{P} \subseteq 2^{\mathbb{N}}$ is a $\Pi^0_1$ class if it is the set of infinite paths through a computable binary tree. A set $X$ has *hyperimmune-free degree* if for every total function $f \le_T X$ there is a total computable $g$ with $f(n) \le g(n)$ for all $n$. Every nonempty $\Pi^0_1$ class contains a member of hyperimmune-free degree.

## Expansion

Build a decreasing sequence of nonempty $\Pi^0_1$ classes $\mathcal{P} = \mathcal{P}_0 \supseteq \mathcal{P}_1 \supseteq \cdots$. At step $e$, consider the $\Pi^0_1$ classes $\{X \in \mathcal{P}_e : \Phi_e^X(n)\uparrow\}$ for each $n$. If one is nonempty, pass to it (so $\Phi_e^X$ is partial for every member). Otherwise, by compactness, for each $n$ there is a stage by which $\Phi_e^X(n)$ converges for all $X \in \mathcal{P}_e$, and the maximum of these values is a computable bound $g$ for $\Phi_e^X$ on all of $\mathcal{P}_e$. A member of the intersection then has hyperimmune-free degree.

Key unstated prerequisites needed before this node is ready for formalization:

- $\Pi^0_1$ classes as path sets of computable trees
- Compactness of Cantor space and König's lemma for computable trees
- Hyperimmune sets and domination by computable functions

## Depends on

- [Immune set](../productive-creative-simple-and-immune-sets/immune.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Proof depends on

- [Immune set](../productive-creative-simple-and-immune-sets/immune.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Sources

- C. G. Jockusch Jr. and R. I. Soare, "$\Pi^0_1$ classes and degrees of theories", *Transactions of the American Mathematical Society* 173 (1972), 33–56, [https://doi.org/10.1090/S0002-9947-1972-0316227-0](https://doi.org/10.1090/S0002-9947-1972-0316227-0) (the hyperimmune-free basis theorem).
