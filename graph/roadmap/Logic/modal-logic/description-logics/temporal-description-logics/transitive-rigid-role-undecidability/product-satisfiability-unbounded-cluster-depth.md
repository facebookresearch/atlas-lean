# Satisfiability for products of transitive frame classes of unbounded depth is undecidable

Let $\mathcal C_1$ and $\mathcal C_2$ be classes of transitive unimodal [Kripke frames](../../../kripke-semantics/kripke-model.md) (each frame $(W, R)$ has a nonempty set $W$ of worlds and a transitive relation $R \subseteq W \times W$). Assume that each of $\mathcal C_1$ and $\mathcal C_2$ contains frames of arbitrarily large finite or infinite [cluster-depth](../../../undecidable-modal-logics/products-of-modal-logics/products-and-commutators-of-modal-logics.md): for each $i \in \{1, 2\}$ and every $k \in \mathbb N$, some frame in $\mathcal C_i$ has cluster-depth at least $k$ (finite and at least $k$, or $\infty$). Let $\mathcal C_1 \times \mathcal C_2$ be the class of all [product frames](../../../undecidable-modal-logics/products-of-modal-logics/products-and-commutators-of-modal-logics.md) $\mathfrak F_1 \times \mathfrak F_2$ with $\mathfrak F_1 \in \mathcal C_1$ and $\mathfrak F_2 \in \mathcal C_2$, and let $\mathrm{Log}(\mathcal C_1 \times \mathcal C_2)$ be the set of bimodal formulas (built from a countably infinite set of propositional variables, $\top$, $\neg$, $\wedge$, $\Box_1$ and $\Box_2$) valid in every frame of $\mathcal C_1 \times \mathcal C_2$.

A bimodal formula $\varphi$ is *satisfiable with respect to $\mathcal C_1 \times \mathcal C_2$* when there is a frame $\mathfrak F \in \mathcal C_1 \times \mathcal C_2$, a valuation $V$ on $\mathfrak F$ and a world $w$ of $\mathfrak F$ such that $(\mathfrak F, V), w \models \varphi$; this holds if and only if $\neg\varphi \notin \mathrm{Log}(\mathcal C_1 \times \mathcal C_2)$. Then the satisfiability problem for $\mathrm{Log}(\mathcal C_1 \times \mathcal C_2)$ is undecidable: no [multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) decides, given a bimodal formula $\varphi$, whether $\varphi$ is satisfiable with respect to $\mathcal C_1 \times \mathcal C_2$.

## Depends on

- [Products and commutators of modal logics](../../../undecidable-modal-logics/products-of-modal-logics/products-and-commutators-of-modal-logics.md)
- [Kripke model](../../../kripke-semantics/kripke-model.md)
- [Satisfaction in a Kripke model](../../../kripke-semantics/satisfies.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability with unbounded cluster-depth in product frames](../../../undecidable-modal-logics/products-of-modal-logics/unbounded-cluster-depth-product-frames.md)
- [Soundness of K4 for transitive Kripke models](../../../soundness-and-completeness-of-normal-modal-logic/valid-k4.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Products of 'transitive' modal logics", *Journal of Symbolic Logic* 70(3):993-1021, 2005, doi:10.2178/jsl/1122038925 (not read; unverified); read as the [authors' copy](https://kuag19.github.io/homepage/prod.pdf), 31 pp., whose page numbers are used: §2, p. 3 (product frames and $\mathrm{Log}(\mathcal C_1 \times \mathcal C_2)$), and §3, Theorem 1, p. 5 (depth and undecidability of $\mathrm{Log}(\mathcal C_1 \times \mathcal C_2)$).
- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, "Lightweight Description Logics and Branching Time: A Troublesome Marriage", *Proceedings of the Fourteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2014)*, AAAI Press, 2014, pp. 278-287, [proceedings PDF](https://cdn.aaai.org/ocs/7802/7802-36876-1-PB.pdf); read with the [authors' long version](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), 27 pp.: Appendix A, p. 11 (product frames and models, satisfiability with respect to a class of frames, $\mathrm{Log}(\mathcal C_1 \times \mathcal C_2)$, the satisfiability problem, and Theorem 14).
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869-924, doi:10.1016/S1570-2464(07)80018-8 (not read; unverified); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., whose page numbers are used: §1, p. 3 ($\varphi \in L$ if and only if $\neg\varphi$ is not $L$-satisfiable), and §3.4, p. 33 (cluster-depth).
