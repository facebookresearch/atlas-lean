# Global modal many-valued consequence is undecidable

Let $\mathsf A$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound, and let $\mathcal F$ be any class of frames containing the class $\mathcal L$ of finite successor-path frames. There is no algorithm that, given a finite set $\Gamma$ of many-valued modal formulas and a formula $\varphi$, decides whether $\Gamma\vdash_{\mathcal F_{\mathsf A}}\varphi$. This holds already when all the input formulas use only the same three variables. In particular it holds over all safe models $K_{\mathsf A}$ and over all finite-world safe models $\omega K_{\mathsf A}$.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Many-valued modal formula](modal-formula.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Finite successor-path frames](successor-path-frames.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Post correspondence reduces to global modal nonconsequence](pcp-global-nonentailment.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability is closed under complement](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/not.md)

## Expansion

Make the computable change of representation from word-based PCP to the base-$s$ numerical instances explicit, including the word and digit conventions. The path witness lies in every admissible frame class, and a countermodel in that class is also one over unrestricted frames. These two implications let the three-variable reduction decide PCP if the target relation is decidable.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, Theorem 3.1 (p. 1586), with the frame and algebra hypotheses on p. 1585.
