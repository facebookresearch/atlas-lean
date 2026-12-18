# The first nonpower multiples in the prime-characteristic induction

For every commutative $k$-algebra $A$ the following two equalities hold under the indicated base characteristic:

- In characteristic $2$, $\operatorname{IDer}_k(A;5)=\operatorname{IDer}_k(A;6)$.
- In prime characteristic $p\geq3$, $\operatorname{IDer}_k(A;2p-1)=\operatorname{IDer}_k(A;2p)$.

Each equality concerns first components; neither asserts that every prescribed sequence one term short can be used unchanged.

## Depends on

- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md)
- [A leap in the modules of integrable derivations](leaps.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)

## Proof depends on


- [Detecting leaps on a quotient by logarithmic integrability](leaps-on-a-quotient.md)
- [Finite higher derivations on a polynomial algebra extend indefinitely](polynomial-integrals.md)
- [Series maps and the group law for higher derivations](composition.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [The bivariate additivity defect of a Hasse–Schmidt derivation](bivariate-additivity-defect.md)
- [Mixed coefficients through the first unchecked degree](mixed-coefficients-modulo-an-ideal.md)
- [The stabilized base-p digit sum](stabilized-base-p-digit-sum.md)
- [Finite-field weights with zero sum of powers](finite-field-power-cancellation.md)

## Expansion

In characteristic two, the mixed-coefficient comparison gives $G^D_{2,4}=D_6$ modulo operators preserving the ideal. The remaining steps in Proposition 2.3 are to use the bivariate Hasse–Schmidt product rule and the vanishing of the positive-degree axis coefficients (Lemma 1.47) to show that the length-two sequence with positive components $G^D_{1,2}$ and $G^D_{2,4}-G^D_{1,1}\circ G^D_{1,3}$ is a Hasse–Schmidt derivation, then to space it by three and compose it with the original sequence so that the two copies of $D_6$ cancel without changing the first component.

For odd $p$, the digit-sum definition gives $T_p(2p)=2$. To apply Theorem 2.12, the remaining arithmetic step is the identity $a^n=a^{T_p(n)}$ for $a\in\mathbb F_p$ and $n\ge 1$ (Lemma 2.10). The remaining Hasse–Schmidt step is to compose the copies scaled by the finite-field weights, preserving the first component while canceling the multiple of $D_n$ and checking that all other terms through degree $n$ preserve the ideal. This gives the criterion used in Corollary 2.13; the intermediate components need not stay fixed.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §2, Proposition 2.3, p. 13, and Corollary 2.13 using Theorem 2.12, p. 15. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
