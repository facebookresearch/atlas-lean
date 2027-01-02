# Modal many-valued logics

The [global consequence theorem](global-consequence-undecidable.md) concerns many-valued Kripke models on ordinary binary frames. Vidal uses a computable three-variable encoding of Post correspondence: truth values of $x$ and $y$ are powers recording word concatenations, and $z$ supplies the common base for the powers. The reduction works on arbitrary safe models, finite models and finite successor paths. The transitive case instead uses finite strict orders, not the immediate-successor frames of the main reduction.

Vidal's examples include the singleton classes of the standard Łukasiewicz (MV) and product algebras on $[0,1]$, and the class of finite MV chains $\{\mathrm{MV}_n:n\ge2\}$ (the standard examples are defined on pp. 1582–1583 and listed in §3, p. 1585). This is a result about finite-premise *global consequence*, not just tautologies. By contrast, standard Łukasiewicz modal local consequence and tautologies, nonmodal Łukasiewicz and product consequence, and classical modal $K$ are decidable (Vidal, pp. 1577 and 1593–1594 and §4–5, p. 1598). For stronger non-axiomatizability results, see [Global modal Łukasiewicz and product logics](../modal-lukasiewicz-and-product-logics/README.md).

## Results and definitions

- [Global modal many-valued consequence is undecidable](global-consequence-undecidable.md)
- [Post correspondence reduces to global modal nonconsequence](pcp-global-nonentailment.md)
- [Undecidability over transitive frame classes containing all finite strict orders](global-transitive-consequence-undecidable.md)
- [Bounded commutative integral residuated lattice](flew-algebra.md)
- [Weak saturation](weakly-saturated.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Many-valued modal formula](modal-formula.md)
- [Safe many-valued Kripke model](safe-kripke-model.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Local consequence in many-valued Kripke models](local-consequence.md)
- [Finite successor-path frames](successor-path-frames.md)
- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [A PCP solution gives a finite path countermodel](solution-gives-path-countermodel.md)
- [Directed many-valued Kripke model](directed-kripke-model.md)
- [Directed trees determine global consequence](rooted-tree-countermodel.md)
- [The PCP parameter is constant on a rooted countermodel](constant-z.md)
- [Squared residuum between distinct powers](square-of-residuum-between-powers.md)
- [For the PCP encoding, a finite successor path suffices](path-countermodel.md)
- [Reading PCP word codes from a path countermodel](path-countermodel-reads-pcp-words.md)
- [The three-variable modal encoding of Post correspondence is computable](pcp-modal-encoding-computable.md)
- [A rooted PCP countermodel with positive first-coordinate codes has finite root height](pcp-countermodel-finite-root-height.md)
- [The $x$ and $y$ values in rooted PCP countermodels with positive first-coordinate codes are powers of the common parameter](pcp-countermodel-power-representation.md)
- [The two word variables agree at the root of a PCP countermodel with positive first-coordinate codes](pcp-countermodel-root-agreement.md)

## Sources

A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §2, Definitions 2.1–2.5 and 2.7 (pp. 1581–1585); §3, Theorems 3.1–3.2, Lemmas 3.3–3.4 and 3.6, Corollaries 3.5 and 3.7, Lemmas 3.8–3.9, and Corollary 3.10 (pp. 1585–1591). See also the [author's preprint (version 2)](https://arxiv.org/abs/2101.08767v2); the article pages here use the published pagination and numbering.
