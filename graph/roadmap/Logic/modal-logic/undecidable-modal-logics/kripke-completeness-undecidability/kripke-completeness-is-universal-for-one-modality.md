# Every recursively enumerable set reduces to Kripke completeness of single-axiom normal unimodal logics

Let $\mathcal L_1$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $\{1\}$, with the one box $\Box_1$, and write $\mathbf K_1 \oplus \{\beta\}$ for the least normal modal logic in this signature that contains $\beta \in \mathcal L_1$. Let $B_1$ be the set of formulas $\beta \in \mathcal L_1$ such that $\mathbf K_1 \oplus \{\beta\}$ is [Kripke complete](kripke-completeness-of-polymodal-logics.md). Every recursively enumerable set $C$ of positive integers is [many-one reducible](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to $B_1$: there is a computable function $f$ from the positive integers to $\mathcal L_1$ such that, for every positive integer $n$, $n \in C$ if and only if $f(n) \in B_1$.

The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable. It assumes that a set of positive integers is *recursively enumerable* when, as a predicate on the positive integers, it is [recognizable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md), and that a function from the positive integers to $\mathcal L_1$ is *computable* when it is computed on codes by a multi-stack machine, as on [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md).

## Remarks

The source's claims beyond the statement above. In an Addendum dated August 25, 1978, the source reports that Robert E. Woodrow found a way to show that $B_1$ and $B_2$ are universal through a modification of the reduction procedure of its reference [7], and it gives a second proof that avoids such a modification (Thomason, pp. 344–345). The page states the claim for $B_1$, with $B_m$ as the source defines it on p. 343 and universality as on p. 342.

The page adds the coding of formulas and the readings of recursive enumerability and of recursive functions through multi-stack machines.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke completeness of a finitely axiomatized normal polymodal logic](kripke-completeness-of-polymodal-logics.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [A bimodal axiom and a computable sequence of formulas that code a recursively enumerable set](bimodal-coding-of-recursively-enumerable-sets.md)
- [Under the coding conditions, n ∈ C exactly when β ∧ ¬αₙ axiomatizes an inconsistent logic](coded-membership-is-inconsistency.md)
- [Some single-axiom normal unimodal logic is Kripke incomplete](kripke-incomplete-unimodal-logic.md)
- [A consistent axiom in the other modalities keeps a logic Kripke incomplete](consistent-axiom-keeps-incompleteness.md)
- [Connected, refined general frames determine a finitely axiomatized normal polymodal logic](connected-refined-frames-determine-the-logic.md)

## Expansion

The source's argument (pp. 344–345) uses, for $m = 3$, the formulas $\beta \wedge \neg\alpha_n \wedge \gamma \in \mathcal L_3$ of the proof of [the case $m \geq 3$](kripke-completeness-is-universal-for-three-modalities.md): $\mathbf K_3 \oplus \{\beta \wedge \neg\alpha_n \wedge \gamma\}$ is inconsistent when $n \in C$ and Kripke incomplete when $n \notin C$. It calls a formula $\beta \in \mathcal L_m$ *r-persistent* if $\mathbf W \models \beta$ whenever $(\mathbf W, P)$ is a [refined](refined-general-frame.md) general frame with $(\mathbf W, P) \models \beta$, and treats as evident that a formula axiomatizing an inconsistent logic is r-persistent and that an r-persistent formula axiomatizes a Kripke complete logic. The reduction procedure of Sections 2 and 3 of [7] gives, for $m \geq n \geq 1$, a formula $\delta \in \mathcal L_n$ and a computable $\varphi : \mathcal L_m \to \mathcal L_n$ such that $\mathbf K_n \oplus \{\delta \wedge \varphi(\beta)\}$ is incomplete whenever $\mathbf K_m \oplus \{\beta\}$ is (p. 344), and the source asserts without proof, calling it not difficult, that this procedure preserves r-persistence (p. 345). Applied with $m = 3$ and $n = 1$, it gives $\eta_n = \delta \wedge \varphi(\beta \wedge \neg\alpha_n \wedge \gamma)$ with $n \in C$ if and only if $\eta_n \in B_1$.

A good expansion gives pages to r-persistence and its two properties, and to a computable reduction from $\mathcal L_3$ to $\mathcal L_1$ that, together with a formula $\delta$, carries Kripke incompleteness of $\mathbf K_3 \oplus \{\beta\}$ to Kripke incompleteness of $\mathbf K_1 \oplus \{\delta \wedge \varphi(\beta)\}$ and preserves r-persistence. Thomason's [7], *Reduction of tense logic to modal logic II*, *Theoria* 41 (1975), 154–169, was not read, and no source read here proves that a reduction to one modality preserves r-persistence. Leads: [7]; M. Kracht and F. Wolter, "Normal monomodal logics can simulate all others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), whose authors' copy dated January 22, 1997 states for their simulation of bimodal by unimodal logics that it preserves R-persistence (Theorem 43, pp. 29–30) and that local and global Kripke completeness transfer under it in both directions (Theorem 54, p. 38), and sketches the generalization to $n$ modalities (§9, pp. 26–27).

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 342 (reducibility and universal sets), p. 343 (the sets $B_m$), p. 344 (the reduction procedure of [7]) and pp. 344–345 (the Addendum).
- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>; read in the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §9, pp. 26–27, Theorem 43, pp. 29–30, and Theorem 54, p. 38 (leads only).
