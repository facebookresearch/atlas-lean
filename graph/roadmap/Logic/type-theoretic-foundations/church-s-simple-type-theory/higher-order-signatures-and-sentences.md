# Higher-order signatures and sentences

A signature for higher-order logic contains the logical constants for negation, disjunction and universal quantification at every type; its sentences are the closed formulae of type $o$.

**Signatures.** A signature $\Sigma$ for higher-order logic is a signature of [higher-order terms](higher-order-terms.md) that contains the logical constants $\neg_{o \to o}$, $\vee_{o \to o \to o}$ and, for every type $\alpha$, $\Pi^\alpha_{(\alpha \to o) \to o}$. Here it contains no primitive equality. All other constants of $\Sigma$ are *parameters*. Each set $\Sigma_\alpha$ of constants of type $\alpha$ is infinite, and all of them have one common cardinality $\aleph_s$; then $\mathrm{wff}_\alpha(\Sigma)$ and the set of parameters of type $\alpha$ also have cardinality $\aleph_s$.

**Sentences.** A formula of type $o$ is a *proposition*, and a closed proposition is a *sentence*. Disjunction is written infix, $A \vee B$. The connectives $A \wedge B$, $A \Rightarrow B$ and $A \Leftrightarrow B$ abbreviate $\neg((\neg A) \vee (\neg B))$, $(\neg A) \vee B$ and $(A \Rightarrow B) \wedge (B \Rightarrow A)$, and the quantifiers $\forall X_\alpha A$ and $\exists X_\alpha A$ abbreviate $\Pi^\alpha(\lambda X_\alpha A)$ and $\neg(\Pi^\alpha(\lambda X_\alpha \neg A))$.

## Depends on

- [Higher-order terms](higher-order-terms.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Section 2.2 (pp. 1029–1030, logical constants, parameters, propositions, sentences and the abbreviations; primitive equality is optional there and left out here) and Remark 3.16 (p. 1038, the assumptions on $\Sigma$).
