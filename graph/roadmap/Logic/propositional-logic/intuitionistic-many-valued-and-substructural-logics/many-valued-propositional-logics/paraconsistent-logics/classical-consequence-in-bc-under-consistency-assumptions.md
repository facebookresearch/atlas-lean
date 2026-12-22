# Derivability adjustment: classical consequence in bC under consistency assumptions

**Theorem (Carnielli and Marcos).** Let $\Gamma$ be a set of formulas and $A$ a formula of $\mathrm{For}$, the formulas of the [Hilbert calculus Cmin](the-hilbert-calculus-cmin.md), which do not contain $\circ$. Then $\Gamma\models_{\mathrm{CPL}}A$ if and only if there is a finite set $\Delta$ of formulas of $\mathrm{For}^{\circ}$ such that

$$
\circ(\Delta)\cup\Gamma\vdash_{\mathrm{bC}}A,\qquad\text{where }\circ(\Delta)=\{\circ B : B\in\Delta\}.
$$

Here $\vdash_{\mathrm{bC}}$ is derivability from premises in the [basic logic of (in)consistency bC](the-basic-logic-of-inconsistency-bc.md), and $\Gamma\models_{\mathrm{CPL}}A$ means that every assignment of the truth values true and false to the propositional variables under which every member of $\Gamma$ is true also makes $A$ true, each formula being evaluated by the classical truth tables of $\neg$, $\wedge$, $\vee$ and $\to$, as on the page [Eval](../../../../proof-theory/soundness-of-the-propositional-sequent-calculus/eval.md).

## Remarks

The source states this as Theorem 3.11, with $\Gamma\vdash_{\mathrm{CPL}}A$ on the left, $\circ(\Delta)=\{\circ B : B\in\Delta\}$ and $\Delta$ a finite set of formulas (§3.2, p. 51 of the copy read). Its printed proof, in paraphrase: a CPL derivation, in the axiomatization of its Theorem 3.9, is reproduced line by line in bC, and at each application of (tPS) one uses (bc1) instead, with $\circ C$ as an extra assumption, where $C$ is the antecedent of that instance of (tPS); it treats the converse as obvious (p. 51). The page reads $\Gamma\vdash_{\mathrm{CPL}}A$ as classical consequence, which that theorem identifies with derivability in $\mathrm{C_{min}}$ with (tPS) (page [Cmin with the explosion schema is sound and complete for classical propositional logic](cmin-with-explosion-axiomatizes-classical-logic.md)), and takes (bc1) as an axiom schema, as the page on bC does. It reads $\Delta$ existentially, as the scheme $\forall\Gamma\forall\gamma\exists\Delta(\Gamma\Vdash_1\gamma\text{ iff }\circ(\Delta),\Gamma\Vdash_2\gamma)$ of Carnielli, Coniglio and Marcos (2007, Remark 26, p. 23) does. The name follows Carnielli, Coniglio and Marcos (2007), who call results of this form derivability adjustment theorems (Remark 26, p. 23).

## Depends on

- [The Hilbert calculus Cmin](the-hilbert-calculus-cmin.md)
- [The basic logic of (in)consistency bC](the-basic-logic-of-inconsistency-bc.md)
- [Eval](../../../../proof-theory/soundness-of-the-propositional-sequent-calculus/eval.md)

## Proof depends on

- [Cmin with the explosion schema is sound and complete for classical propositional logic](cmin-with-explosion-axiomatizes-classical-logic.md)

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), reproduced as Chapter 1 of J. Marcos's doctoral thesis and paginated 15–108 there, §3.2, p. 51 (Theorem 3.11 and its proof).
- W. Carnielli, M. E. Coniglio and J. Marcos, "Logics of formal inconsistency", in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd edition, vol. 14, Springer, 2007, pp. 1–93, doi:[10.1007/978-1-4020-6324-4_1](https://doi.org/10.1007/978-1-4020-6324-4_1); authors' preprint [source text](https://sqigmath.tecnico.ulisboa.pt/pub/MarcosJ/03-CCM-lfi.pdf), paginated 1–93, Remark 26, p. 23 (derivability adjustment theorems).
