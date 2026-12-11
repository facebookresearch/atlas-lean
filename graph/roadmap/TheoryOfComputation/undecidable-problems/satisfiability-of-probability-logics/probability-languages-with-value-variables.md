# Probability languages with value variables and summation

Let $\mathcal V$ be a countable set of random variables. For each $V\in\mathcal V$, take countably infinitely many constant symbols $C_V$ and countably infinitely many range variables $R_V$. Symbols for different random variables are distinct. Write $D_V=C_V\cup R_V$.

An observational base formula is built from atoms $V=d$ with $d\in D_V$, by negation and conjunction. An intervention description $\alpha$ is the empty intervention $\top$, a value assignment $V=d$, or a conjunction of assignments. A causal base formula is a Boolean combination of $[\alpha]\delta$, where $\delta$ is an observational base formula. Boolean combinations in both languages use negation and conjunction as primitives.

For $*\in\{\mathrm{prob},\mathrm{causal}\}$, form terms from $\mathbf P(\delta\mid\delta')$ for base formulas of the corresponding language, from constants and range variables, and by addition, multiplication, unary minus and $\sum_v t$. Here $v\in R_V$ for some $V$, and the summation binds $v$ in $t$. In particular, a value symbol can itself be a numerical term, not just part of an event.

The formulas of $\mathcal L_*$ are Boolean combinations of comparisons $t\succsim t'$ and equalities $d\equiv d'$ with $d,d'\in D_V$ for the same $V$. Range variables need not be bound. Write $\mathbf P(\delta)$ for $\mathbf P(\delta\mid\top)$ and $t\approx t'$ for the conjunction of the two opposite comparisons.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Ibeling, T. Icard and M. Mossé, [On probabilistic and causal reasoning with summation operators](https://doi.org/10.1093/logcom/exae068), *Journal of Logic and Computation* **35** (2025), no. 8, exae068; [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §§2.1.1–2.1.2, (6)–(7), and §2.1.4 (abbreviations).
