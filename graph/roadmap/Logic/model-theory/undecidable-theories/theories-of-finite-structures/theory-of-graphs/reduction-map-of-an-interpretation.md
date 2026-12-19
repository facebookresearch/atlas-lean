# Reduction map of an interpretation

Let $\mathcal{L}_0$ and $\mathcal{L}_1$ be finite first-order languages (with equality), and let $\delta(x_1, \dots, x_n)$ ($n \ge 1$) together with $\phi \mapsto \phi'$ on unnested atomic $\mathcal{L}_0$-formulas be the formula data of an [interpretation](uniform-interpretability-of-theories.md). Then $\phi \mapsto \phi'$ extends to a *reduction map* $\varphi \mapsto \varphi'$ from all $\mathcal{L}_0$-formulas to $\mathcal{L}_1$-formulas (sending each $\mathcal{L}_0$-formula $\varphi(y_1, \dots, y_m)$, including $m = 0$ for sentences, to an $\mathcal{L}_1$-formula $\varphi'(\bar x_1, \dots, \bar x_m)$ in disjoint $n$-tuples of variables), which is computable when the interpretation is recursive, such that:

1. $(\neg \varphi)' = \neg (\varphi')$ for every $\mathcal{L}_0$-formula $\varphi$;
2. for every nonempty $\mathcal{L}_1$-structure $A$, every nonempty $\mathcal{L}_0$-structure $B$, and every surjective $f : \delta(A^n) \to B$ witnessing that $(\delta, \phi \mapsto \phi', f)$ is an interpretation of $B$ in $A$, every $\mathcal{L}_0$-formula $\varphi(y_1, \dots, y_m)$ and all $\bar a_1, \dots, \bar a_m \in \delta(A^n)$ satisfy

$$
B \models \varphi(f(\bar a_1), \dots, f(\bar a_m)) \iff A \models \varphi'(\bar a_1, \dots, \bar a_m).
$$

In particular, for every $\mathcal{L}_0$-sentence $\varphi$, $B \models \varphi \iff A \models \varphi'$.

## Remarks

The source's claims beyond the statement above. Tyrrell states the extension of $\phi \mapsto \phi'$ to a reduction map $-' : \mathrm{Form}(\mathcal{L}_0) \to \mathrm{Form}(\mathcal{L}_1)$ satisfying the satisfaction equivalence, and its recursiveness for recursive interpretations, in Remark A.4 (p. 109), citing W. Hodges, *Model Theory*, 1993, Theorem 5.3.2 (not read; unverified); in the proof of Lemma A.13 (p. 113) he uses that $(\neg \varphi)' = \neg \varphi'$.

For finite languages the interpretation has an equivalent recursive presentation, even if its original choice of atomic translations is not computable. Fix one formula template for equality and one for each constant, function and relation symbol. Flatten nested terms effectively using fresh variables, then instantiate the templates by capture-free substitution.

## Depends on

- [Uniform interpretability of classes and theories](uniform-interpretability-of-theories.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023; read at <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A.1, Remark A.4, p. 109, and Appendix A.2, proof of Lemma A.13, p. 113.
- B. Tyrrell, "Finite Undecidability in Fields II: PAC, PRC & PpC Fields", [arXiv:2212.12918v2](https://arxiv.org/abs/2212.12918v2) (9 June 2023): Section 2, proof of Lemma 2.6, p. 3; published as *Finite undecidability in PAC and PRC fields*, *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465 (not read; unverified).
