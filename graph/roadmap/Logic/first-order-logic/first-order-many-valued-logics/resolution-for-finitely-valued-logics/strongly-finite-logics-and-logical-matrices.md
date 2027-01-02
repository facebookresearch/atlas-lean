# Strongly finite logics and logical matrices

A *logical matrix* over a propositional signature $\Sigma$ is a pair $\mathcal{M} = (A, D)$ consisting of a $\Sigma$-algebra $A$ of truth values and a subset $D \subseteq A$ of designated values. A structural propositional logic is *strongly finite* when its consequence relation coincides with that of a finite family of finite logical matrices.

Let $\mathrm{Form}(\Sigma)$ be the free $\Sigma$-algebra of formulas over a countably infinite set of propositional variables. A *valuation* into $A$ is a $\Sigma$-homomorphism $v : \mathrm{Form}(\Sigma) \to A$. The matrix $\mathcal{M} = (A, D)$ defines the semantic consequence relation $\Gamma \models_{\mathcal{M}} \varphi$ for $\Gamma \subseteq \mathrm{Form}(\Sigma)$ and $\varphi \in \mathrm{Form}(\Sigma)$ by

$$\Gamma \models_{\mathcal{M}} \varphi \iff \forall v : \mathrm{Form}(\Sigma) \to A,\;\bigl(v(\Gamma) \subseteq D \implies v(\varphi) \in D\bigr).$$

When $\Gamma = \emptyset$, $\emptyset \models_{\mathcal{M}} \varphi$ means $v(\varphi) \in D$ for all valuations $v$ (the tautologies of $\mathcal{M}$). With $D=A$ every entailment holds. With $D=\emptyset$ a nonempty set of premises entails every formula vacuously, whereas the empty set entails none. These two cases also describe every singleton carrier. Given a finite family $\mathfrak{M} = \{\mathcal{M}_1, \dots, \mathcal{M}_k\}$ of finite matrices over $\Sigma$ ($k \ge 1$, each carrier finite), the induced consequence relation is $\models_{\mathfrak{M}} = \bigcap_{i=1}^k \models_{\mathcal{M}_i}$, and any propositional logic whose consequence relation equals $\models_{\mathfrak{M}}$ for such a finite family is called *strongly finite*.

## Depends on

None.

## Proof depends on

None.

## Sources

- Z. Stachniak, *Resolution Proof Systems: An Algebraic Theory*, Kluwer Academic Publishers, 1996, [DOI 10.1007/978-94-015-8622-1](https://doi.org/10.1007/978-94-015-8622-1), Chapter 1.
- R. Hähnle, *Automated Deduction in Multiple-Valued Logics*, Oxford University Press, 1993, [Oxford University Press](https://global.oup.com/academic/product/automated-deduction-in-multiple-valued-logics-9780198539896), Chapter 2.
