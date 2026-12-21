# Decay and entropy parameters for thin products

For naturals $L\ge10m$ and $t\le m$, put $D=4^m$, $K=\binom Lm$, $N_0=3^{L-m}$, $\rho=9m/(L-m+1)$, and $\alpha_d=\binom md9^d$. For reals $c>10$ and $0<\theta<0.9$, put $\rho_c=9/(c-1)$, $\gamma=\theta\log(1/\rho_c)/\log4$, $q=(H(\theta)+\theta\log9)/\log4$, where $H(x)=-x\log x-(1-x)\log(1-x)$. Set

$$
R_c(g)=\frac{\log 4}{c\log 10-\frac12 cH(1/c)-(c-1)\log3+g\log4},\qquad \varepsilon_*=\frac{\log4}{5\log10}.
$$

All logarithms here are natural.

## Remarks

The source is an unrefereed preprint; a Lean formalization states these definitions (cited at 11b6c7e3).

## Depends on

- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [A logarithm weighted by its argument](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-entropy-summand/a-logarithm-weighted-by-its-argument.md)
- [Entropy of two complementary probabilities](../../../../../InformationTheory/entropy-and-mutual-information/binary-entropy/entropy-of-two-complementary-probabilities.md)

## Proof depends on

- [Binary entropy as a sum of weighted logarithms](../../../../../InformationTheory/entropy-and-mutual-information/binary-entropy/binary-entropy-as-a-sum-of-weighted-logarithms.md): the identification of $H$ at $\theta$ and $1/c$.

## Expansion

- Decay estimates.
- Entropy estimates.
- Parameter choices satisfying the strict inequalities.
- A separate proof of the algorithm's correctness.

## Sources

- Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), arXiv:2610.06783v1 (2026), Section 2.3 ($D$, $K$, $N_0$), Section 2.4.3 ($\alpha_d$), Section 4.1 ($\varepsilon_*$), Section 4.3 ($\rho$) and Section 4.4 ($R_c$, Eq. (11); $\rho_c$, $\gamma$ and $q$ in Corollary 31).
- Lean formalization, anthropics/formal-math at commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, statement `rho`, `entropy`, `Rc`, `epsStar`, `rhoC`, `gammaOf` and `qOf`: [the parameter definitions](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L1973-L2032) (`3sum-apsp/PaperStatements.lean`, L1973–L2032).
