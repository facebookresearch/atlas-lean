# The two-sided propositional linear affine sequent calculus

Extend the formulas of the two-sided propositional MALL calculus by the unary connectives $!$ and $?$; both may apply to any formula of the extended language. Contexts remain finite multisets, possibly empty, and all MALL rule schemes now range over the extended formulas and contexts. The linear affine sequent calculus admits exactly those schemes and the additional rules below. Here $A$ is any formula, and $!\Gamma$ and $?\Delta$ are obtained by prefixing each occurrence in $\Gamma$ and $\Delta$ with $!$ and $?$ respectively, preserving multiplicities.

Weakening on either side is unrestricted:

$$
\frac{\Gamma\vdash\Delta}{\Gamma,A\vdash\Delta}\qquad
\frac{\Gamma\vdash\Delta}{\Gamma\vdash A,\Delta}.
$$

Contraction and dereliction apply in the following forms:

$$
\begin{aligned}
&\frac{\Gamma,!A,!A\vdash\Delta}{\Gamma,!A\vdash\Delta}\qquad
\frac{\Gamma\vdash ?A,?A,\Delta}{\Gamma\vdash ?A,\Delta}\\[4pt]
&\frac{\Gamma,A\vdash\Delta}{\Gamma,!A\vdash\Delta}\qquad
\frac{\Gamma\vdash A,\Delta}{\Gamma\vdash ?A,\Delta}.
\end{aligned}
$$

Promotion uses only the indicated modal contexts:

$$
\frac{!\Gamma\vdash A,?\Delta}{!\Gamma\vdash !A,?\Delta}\qquad
\frac{!\Gamma,A\vdash ?\Delta}{!\Gamma,?A\vdash ?\Delta}.
$$

## Depends on

- [The two-sided propositional MALL sequent calculus](mall-sequent-calculus.md)

## Proof depends on

None.

## Sources

- R. Di Cosmo and D. Miller, “Linear Logic,” Stanford Encyclopedia of Philosophy, substantive revision 16 September 2023, §2.1 (Exponential Rules) and §4 (linear affine logic), https://plato.stanford.edu/entries/logic-linear/.
