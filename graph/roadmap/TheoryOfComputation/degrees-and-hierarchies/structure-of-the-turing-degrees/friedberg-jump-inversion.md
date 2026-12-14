# Friedberg jump inversion theorem

Every Turing degree above the halting problem is the jump of some degree, which can moreover be chosen so that its join with the halting problem equals its jump.

**Theorem (Friedberg, 1957).** Turing degrees are the $\equiv_T$-classes, ordered by $\le_T$, with least element $\mathbf{0}$ (the computable sets), join $\mathbf{a} \vee \mathbf{b}$ the degree of $A \oplus B = \{2n : n \in A\} \cup \{2n+1 : n \in B\}$, and $\mathbf{0}'$ the degree of the halting set $K$; a degree is c.e. if it contains a c.e. set. For every degree $\mathbf{b} \ge \mathbf{0}'$ there is a degree $\mathbf{a}$ with $\mathbf{a}' = \mathbf{a} \vee \mathbf{0}' = \mathbf{b}$.

## Expansion

Fix $B \in \mathbf{b}$ and build $A = \bigcup_s \sigma_s$ by finite extensions: at stage $2e$ decide the jump, extending $\sigma$ to force $\Phi_e^{A}(e)$ to converge if possible (a question $K$ can answer); at stage $2e+1$ append the bit $B(e)$. Then $A \le_T B$ and $A' \le_T A \oplus K$ because the sequence $(\sigma_s)$ is computable from $A \oplus K$, and $B \le_T A \oplus K$ since the coded bits can be read off once the stages are known. Hence $A' \equiv_T A \oplus K \equiv_T B$.

Key unstated prerequisites needed before this node is ready for formalization:

- Finite-extension (Kleene–Post) constructions
- Forcing the jump with the halting set as oracle
- The Turing jump of a set

## Depends on

- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Halting set](../turing-reducibility/halting-set.md)

## Proof depends on

- [The Turing jump](../turing-degrees-and-the-turing-jump/jump.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Halting set](../turing-reducibility/halting-set.md)

## Sources

- R. M. Friedberg, "A criterion for completeness of degrees of unsolvability", *Journal of Symbolic Logic* 22 (1957), 159–160, [https://doi.org/10.2307/2964177](https://doi.org/10.2307/2964177) (main theorem).
