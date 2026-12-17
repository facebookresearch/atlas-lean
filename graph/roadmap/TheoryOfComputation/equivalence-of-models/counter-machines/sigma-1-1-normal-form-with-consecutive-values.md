# A normal form for Σ¹₁ sets through consecutive values of a function

Every $\Sigma^1_1$ set of natural numbers consists of the $m$ for which some function $f : \mathbb{N} \to \mathbb{N}$ with $f(0) = 1$ has all its pairs of consecutive values in one fixed primitive recursive relation with $m$.

**Theorem.** Let $E \subseteq \mathbb{N}$ be a set in the class [$\Sigma^1_1$](../../degrees-and-hierarchies/analytical-class-sigma-1-1.md). Then there is a primitive recursive relation $R_1 \subseteq \mathbb{N}^3$ (one whose characteristic function is primitive recursive) such that for every $m \in \mathbb{N}$:

$$
m \in E \iff \text{there is } f : \mathbb{N} \to \mathbb{N} \text{ with } f(0) = 1 \text{ and } R_1(m, f(x), f(x + 1)) \text{ for every } x \in \mathbb{N}
$$

(Claim 1 of the Appendix of the source).

## Depends on

- [The analytical class $\Sigma^1_1$ and $\Sigma^1_1$-hardness under many-one reductions](../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

None.

## Expansion

This page becomes ready once:

- Kleene's normal form for $\Sigma^1_1$ sets, $m \in E \iff \exists f\, \forall x\, R(m, \bar{f}(x))$ with $R$ primitive recursive and $\bar{f}(x)$ a number coding the finite sequence $(f(0), \dots, f(x - 1))$, which the source cites to H. Rogers, Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967, Section 16.1, Corollary V, and from which its proof starts (proof prerequisite; not yet stated)

## Sources

- D. Harel, A. Pnueli and J. Stavi, "Propositional dynamic logic of nonregular programs", *Journal of Computer and System Sciences* 26(2):222–243, 1983, doi:[10.1016/0022-0000(83)90014-4](https://doi.org/10.1016/0022-0000(83)90014-4): Appendix, Claim 1 and its proof, pp. 241–242.
