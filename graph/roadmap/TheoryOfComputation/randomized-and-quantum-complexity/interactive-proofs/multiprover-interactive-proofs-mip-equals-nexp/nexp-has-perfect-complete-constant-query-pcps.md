# $\mathrm{NEXP}$ has perfect-complete constant-query PCPs

Every language $L\in\mathrm{NEXP}$ has a probabilistic polynomial-time oracle verifier that uses polynomially many random bits, reads only a constant number of proof bits, has perfect completeness, and has soundness bounded above by a constant strictly less than one. The proof oracle has length $\exp(\mathrm{poly}(n))$ on inputs of length $n$.

## Expansion

Break this result down along Meir's efficient-verifier construction:

- define super-fast assignment testers on succinct circuit representations and connect them to PCPPs and PCPs;
- develop the routing-based circuit decomposition, robustness and block access used by the composition;
- implement the tensor-product composition and Dinur amplification with universal circuits, reverse listers and controlled proof length;
- combine Theorem 2.16 with Corollary 2.13, then specialize Theorem 2.7 to admissible exponential time bounds to obtain the stated NEXP verifier.

Meir's Sections 1.2 and 3.1–3.5 give the overview of these steps, and Sections 4–8 carry out the construction and analysis.

## Depends on

- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Probabilistically checkable proofs](../../../complexity-classes/time-and-space-complexity-classes/pcp.md)

## Sources

- O. Meir, “Combinatorial PCPs with efficient verifiers”, *Proceedings of the 50th Annual IEEE Symposium on Foundations of Computer Science*, pp. 463–471, 2009; full version, ECCC TR11-104, Revision 3, Theorem 2.7, Corollary 2.13, Theorem 2.16 and its proof in Sections 4–8, [https://eccc.weizmann.ac.il/report/2011/104/revision/3](https://eccc.weizmann.ac.il/report/2011/104/revision/3).
