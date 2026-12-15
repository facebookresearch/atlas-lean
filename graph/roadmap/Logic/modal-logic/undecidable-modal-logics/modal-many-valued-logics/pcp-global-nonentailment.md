# Post correspondence reduces to global modal nonconsequence

Let $\mathsf A$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound. For any numerical Post correspondence instance $P$ as in the encoding definition, the assignment $P\mapsto(\Gamma_P,\varphi_P)$ is computable and uses only the variables $x,y,z$. The following are equivalent:

1. $P$ has a nonempty solution.
2. $\Gamma_P\nvdash_{K_{\mathsf A}}\varphi_P$.
3. $\Gamma_P\nvdash_{\omega K_{\mathsf A}}\varphi_P$.
4. $\Gamma_P\nvdash_{\mathcal L_{\mathsf A}}\varphi_P$.

## Depends on

- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Finite successor-path frames](successor-path-frames.md)

## Proof depends on

- [A PCP solution gives a finite path countermodel](solution-gives-path-countermodel.md)
- [For the PCP encoding, a finite successor path suffices](path-countermodel.md)
- [Reading PCP word codes from a path countermodel](path-countermodel-reads-pcp-words.md)
- [Squared residuum between distinct powers](square-of-residuum-between-powers.md)

## Expansion

Record the computability of the encoding as an explicit prerequisite: the base-$s$ lengths and numerical exponents must give an effective construction of the finite formula syntax. Record the inclusion of safe finite path models in the finite-world class and of that class in the unrestricted class for the two immediate implications. A good expansion establishes the power representation and root agreement used to read a solution from a countermodel (Corollaries 3.5 and 3.7) for the instances and models used in the reduction.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, Theorem 3.2 (p. 1586) and its proof (pp. 1586–1591), with the algebra hypotheses and PCP convention on p. 1585.
