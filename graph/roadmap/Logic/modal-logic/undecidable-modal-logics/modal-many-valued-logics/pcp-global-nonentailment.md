# Post correspondence reduces to global modal nonconsequence

Let $\mathsf A$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound. For any numerical Post correspondence instance $P$ as in the encoding definition, the assignment $P\mapsto(\Gamma_P,\varphi_P)$ is computable and uses only the variables $x,y,z$. The following are equivalent:

1. $P$ has a nonempty solution.
2. $\Gamma_P\nvdash_{K_{\mathsf A}}\varphi_P$.
3. $\Gamma_P\nvdash_{\omega K_{\mathsf A}}\varphi_P$.
4. $\Gamma_P\nvdash_{\mathcal L_{\mathsf A}}\varphi_P$.

## Depends on

- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Finite successor-path frames](successor-path-frames.md)

## Proof depends on

- [A PCP solution gives a finite path countermodel](solution-gives-path-countermodel.md)
- [For the PCP encoding, a finite successor path suffices](path-countermodel.md)
- [Reading PCP word codes from a path countermodel](path-countermodel-reads-pcp-words.md)
- [Squared residuum between distinct powers](square-of-residuum-between-powers.md)
- [The three-variable modal encoding of Post correspondence is computable](pcp-modal-encoding-computable.md)
- [The $x$ and $y$ values in rooted PCP countermodels with positive first-coordinate codes are powers of the common parameter](pcp-countermodel-power-representation.md)
- [The two word variables agree at the root of a PCP countermodel with positive first-coordinate codes](pcp-countermodel-root-agreement.md)

## Expansion

The base-$s$ digit lengths and numerical exponents determine finite formula syntax. Every safe finite successor-path model is a safe finite-world model, and every safe finite-world model belongs to the unrestricted safe class, so (4) implies (3) and (3) implies (2). For instances with positive first-coordinate codes, finite root height gives the induction for power representation, which in turn gives root agreement. The statement does not impose positivity: if some $x_i=0$ under the numerical convention of Definition 2.7 (p. 1585), that tile contributes $z^{x_i}=1$ in clause (3) (p. 1586), so the finite-height proof used here does not cover it. The converse still needs either a justification that the stated reduction may assume positive first-coordinate codes or a separate argument for instances with a zero first-coordinate code. The other remaining steps are to construct the path countermodel from a solution and, in the converse direction, justify passage to a rooted tree, parameter constancy, restriction to a finite successor path preserving the premises and the failure at its root, and extraction of a nonempty sequence of matching tile indices.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, Theorem 3.2 (p. 1586) and its proof (pp. 1586–1591), with the algebra hypotheses and PCP convention on p. 1585.
