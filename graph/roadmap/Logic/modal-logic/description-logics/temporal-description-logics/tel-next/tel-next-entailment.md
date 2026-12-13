# Models and entailment in TEL◯

A (temporal) *knowledge base* is a pair $(\mathcal T, \mathcal A)$ of a [TEL◯-TBox](tel-next-tbox.md) $\mathcal T$ and a [temporal ABox](temporal-abox.md) $\mathcal A$. An [interpretation](tel-next-interpretation.md) $\mathfrak J$ is a *model*

- of a fact $A(a, n)$ if $a \in A^{\mathfrak J,n}$, and of a fact $r(a, b, n)$ if $(a, b) \in r^{\mathfrak J,n}$;
- of a concept inclusion $C \sqsubseteq D$ of one of the four forms of TEL◯-TBoxes if $C^{\mathfrak J,i} \subseteq D^{\mathfrak J,i}$ for every $i \in \mathbb Z$;
- of a temporal ABox $\mathcal A$ if it is a model of every fact of $\mathcal A$, of a TEL◯-TBox $\mathcal T$ if it is a model of every concept inclusion of $\mathcal T$, and of a knowledge base $(\mathcal T, \mathcal A)$ if it is a model of $\mathcal T$ and of $\mathcal A$.

One writes $\mathfrak J \models \alpha$ when $\mathfrak J$ is a model of $\alpha$. A TBox $\mathcal T$ *entails* a concept inclusion $\alpha$, written $\mathcal T \models \alpha$, if every model of $\mathcal T$ is a model of $\alpha$; a knowledge base $(\mathcal T, \mathcal A)$ *entails* a fact $\alpha$, written $(\mathcal T, \mathcal A) \models \alpha$, if every model of $(\mathcal T, \mathcal A)$ is a model of $\alpha$.

## Remarks

The source states: "A *(temporal) knowledge base (KB)* is a pair $(\mathcal T,\mathcal A)$." (Section 2.1, p. 2), "The interpretation $\mathfrak J$ is a *model* of a fact $A(a,n)$ (resp. $r(a,b,n)$) if $a\in A^{\mathfrak J,n}$ (resp. $(a,b)\in r^{\mathfrak J,n}$), and of a concept inclusion $C\sqsubseteq D$ if $C^{\mathfrak J,i}\subseteq D^{\mathfrak J,i}$ for every $i\in\mathbb Z$. It is a model of an ABox $\mathcal A$ (resp. a TBox $\mathcal T$) if it is a model of all facts in $\mathcal A$ (resp. all concept inclusions in $\mathcal T$), and of a KB $(\mathcal T,\mathcal A)$ if it is a model of $\mathcal T$ and $\mathcal A$." (p. 2), and "A TBox $\mathcal T$ *entails* a concept inclusion $\alpha$, written $\mathcal T\models\alpha$, if $\mathfrak J\models\mathcal T$ implies $\mathfrak J\models\alpha$, and a KB $(\mathcal T,\mathcal A)$ entails a fact $\alpha$, $(\mathcal T,\mathcal A)\models\alpha$, if $\mathfrak J\models(\mathcal T,\mathcal A)$ implies $\mathfrak J\models\alpha$." (p. 2).

## Depends on

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)
- [Temporal ABoxes](temporal-abox.md)
- [Interpretations of TEL◯](tel-next-interpretation.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 2.1, paragraphs "Syntax" and "Semantics", p. 2. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), gives the same definitions in Section 2, p. 8233.
