# Undecidability of global K × K consequence

There is no algorithm that, given bimodal formulas $\varphi,\psi$ without a diagonal constant, decides $\varphi\models^*_{\mathbf K\times\mathbf K}\psi$. The question is whether $\psi$ is true throughout every model in which both $\varphi$ and every formula of $\mathbf K\times\mathbf K$ are true throughout.

## Proof

Global Kripke completeness over products gives the same consequence test on the class $\mathcal P$ of products of two arbitrary nonempty unimodal frames. Marx’s Corollary 2.5 uses the single test $\varphi\models^*_{\mathcal P}\bot$: its negation is global satisfiability on $\mathcal P$, which is undecidable by Theorem 2.4.

## Depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md)
- [Global consequence for bimodal logics and frame classes](global-consequence-for-bimodal-logics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Global Kripke completeness of K × K over products](global-kripke-completeness-of-k-times-k.md)
- [Global satisfiability is non-entailment of falsity](global-satisfiability-iff-not-entails-falsity.md)
- [Global satisfiability for K × K is undecidable](global-satisfiability-for-k-times-k-is-undecidable.md)

## Sources

- M. Marx, "Complexity of products of modal logics", *Journal of Logic and Computation* 9(2):197–214, 1999, doi:10.1093/logcom/9.2.197; [author's copy](https://staff.fnwi.uva.nl/m.j.marx/pub/products.pdf), §1, pp. 2–5 (notation and consequence problem), and §2.1, p. 10, Corollary 2.5 (the $\mathbf K^2$ case).
- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, doi:10.1007/s11225-015-9647-7; [authors’ open-access copy](https://kuag19.github.io/homepage/diagundec.pdf), §2, pp. 5–6 (logic-level consequence), and §3, p. 9 (proof of Corollary 1, global completeness and the quadrant-tiling reduction).
