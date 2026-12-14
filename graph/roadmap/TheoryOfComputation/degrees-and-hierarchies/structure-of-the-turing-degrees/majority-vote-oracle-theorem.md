# Sacks's theorem on oracles of positive measure

A set computable from every oracle in a set of positive Lebesgue measure is already computable; equivalently, a noncomputable set has a null upper cone.

**Theorem (de Leeuw, Moore, Shannon and Shapiro, 1956; Sacks, 1963).** Let $\mu$ be the uniform (fair-coin) measure on Cantor space $2^{\mathbb{N}}$. For every set $A \subseteq \mathbb{N}$, if $\mu(\{X \in 2^{\mathbb{N}} : A \le_T X\}) > 0$, then $A$ is computable.

## Expansion

The cone $\{X : A \le_T X\}$ is a countable union of the measurable sets $\{X : \Phi_e^X = A\}$, so one of them has positive measure. By the Lebesgue density theorem there is a string $\sigma$ such that more than half of the measure of the basic open set $[\sigma]$ consists of oracles $X$ with $\Phi_e^X = A$. Then $A(n)$ is the unique value $v$ such that the measure of $\{X \succ \sigma : \Phi_e^X(n) = v\}$ exceeds half of $\mu([\sigma])$, which can be found by a computable search (majority vote) enumerating the open sets of oracles on which the computation converges.

Key unstated prerequisites needed before this node is ready for formalization:

- Lebesgue measure on Cantor space and the Lebesgue density theorem
- Measurability of the sets $\{X : \Phi_e^X = A\}$
- Enumerating the measure of $\Sigma^0_1$ classes from below

## Depends on

- [Turing reducibility of predicates](../turing-degrees-and-the-turing-jump/turing-reducible-pred.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Proof depends on

- [Turing reducibility of predicates](../turing-degrees-and-the-turing-jump/turing-reducible-pred.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Sources

- K. de Leeuw, E. F. Moore, C. E. Shannon and N. Shapiro, "Computability by probabilistic machines", in *Automata Studies*, Annals of Mathematics Studies 34, Princeton University Press, 1956, 183–212, [https://doi.org/10.1515/9781400882618-010](https://doi.org/10.1515/9781400882618-010) (main theorem, for probabilistic machines).
- G. E. Sacks, *Degrees of Unsolvability*, Annals of Mathematics Studies 55, Princeton University Press, 1963, [https://doi.org/10.1515/9781400881840](https://doi.org/10.1515/9781400881840) (measure of upper cones).
