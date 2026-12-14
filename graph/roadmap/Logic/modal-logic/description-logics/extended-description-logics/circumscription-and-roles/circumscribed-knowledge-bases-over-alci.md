# Circumscribed knowledge bases over ALCI

A circumscribed knowledge base over ALCI is a circumscribed knowledge base whose TBox and ABox are formulated with ALCI concepts, so that their role restrictions may use inverse roles.

**ALCI TBoxes and ABoxes.** An ALCI *TBox* is a finite set of concept implications $C \sqsubseteq D$ between ALCI concepts $C$ and $D$. An ALCI *ABox* is a finite set of concept assertions $C(a)$, with $C$ an ALCI concept, and role assertions $r(a, b)$, with $r$ a role name, where $a$ and $b$ are individual names. An interpretation $\mathcal I$ is a model of a TBox if $C^{\mathcal I} \subseteq D^{\mathcal I}$ for each of its implications, and a model of an ABox if $a^{\mathcal I} \in C^{\mathcal I}$ for each of its concept assertions and $(a^{\mathcal I}, b^{\mathcal I}) \in r^{\mathcal I}$ for each of its role assertions.

**Circumscribed knowledge bases over ALCI.** A *circumscribed knowledge base* (cKB) *over ALCI* is an expression $\mathrm{Circ}_{CP}(\mathcal T, \mathcal A)$ with $\mathcal T$ an ALCI TBox, $\mathcal A$ an ALCI ABox and $CP = ({\prec}, M, F, V)$ a circumscription pattern such that $M$, $F$ and $V$ partition the predicates used in $\mathcal T$ and $\mathcal A$; circumscription patterns and their preference relation $<_{CP}$ are those of circumscribed description logic knowledge bases. An interpretation $\mathcal I$ is a *model* of the cKB if it is a model of $\mathcal T$ and $\mathcal A$ and no model $\mathcal I'$ of $\mathcal T$ and $\mathcal A$ satisfies $\mathcal I' <_{CP} \mathcal I$. An ALCI concept $C$ is *satisfiable* with respect to the cKB if some model $\mathcal I$ of it has $C^{\mathcal I} \neq \emptyset$, and an individual name $a$ is an *instance* of $C$ if $a^{\mathcal I} \in C^{\mathcal I}$ for every model $\mathcal I$ of it. The cKB is *role-minimizing* if $F$ contains no role names.

## Depends on

- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [ALCI concepts](alci-concepts.md)
- [Interpretation](../../../alc-description-logic/interpretation.md)

## Proof depends on

None.

## Remarks

**The source's version.** Bonatti, Lutz and Wolter name the fragments of $\mathcal{ALCQIO}$ (Section 2, p. 5 of the arXiv preprint):

> The basic such fragment allows only for negation, conjunction, disjunction, and universal and existential restrictions, and is called $\mathcal{ALC}$. The availability of additional constructors is indicated by concatenation of a corresponding letter: $Q$ stands for number restrictions, $\mathcal{I}$ stands for inverse roles, and $\mathcal{O}$ for nominals.

Their TBoxes and ABoxes (Section 2, p. 5):

> A (general) TBox is a finite set of concept implications (CIs) $C \sqsubseteq D$ where $C$ and $D$ are concepts. […] An ABox is a finite set of concept assertions $C(a)$ and role assertions $r(a, b)$, where $a, b$ are individual names, $r$ is a role name, and $C$ is a concept.

Definition 2 (Section 2.2, p. 9):

> A circumscribed knowledge base (cKB) is an expression $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$, where $\mathcal{T}$ is a TBox, $\mathcal{A}$ an ABox, and $\text{CP} = (\prec, M, F, V)$ a circumscription pattern such that $M, F, V$ partition the predicates used in $\mathcal{T}$ and $\mathcal{A}$. An interpretation $\mathcal{I}$ is a model of $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$ if it is a model of $\mathcal{T}$ and $\mathcal{A}$ and there exists no model $\mathcal{I}'$ of $\mathcal{T}$ and $\mathcal{A}$ such that $\mathcal{I}' <_{\text{CP}} \mathcal{I}$.

The logics for which they pose the reasoning problems (Section 2.2, p. 9):

> Throughout this and the following section, $\mathcal{DL}$ denotes the set of DLs introduced in the previous section; i.e., $ALC, ALCI, ALCO, ALCQ, ALCQI, ALCIO, ALCQO$, and $ALCQIO$.

and, from Definition 3 (p. 10):

> A concept $C$ is satisfiable w.r.t. a cKB $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$ if some model $\mathcal{I}$ of $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$ satisfies $C^{\mathcal{I}} \neq \emptyset$. Let $\mathcal{L} \in \mathcal{DL}$. The satisfiability problem w.r.t. cKBs in $\mathcal{L}$ is defined as follows: given a concept $C$ in $\mathcal{L}$ and a cKB $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$ in $\mathcal{L}$, decide whether $C$ is satisfiable w.r.t. $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$.

> An individual name $a$ is an instance of a concept $C$ w.r.t. a cKB $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$, in symbols $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A}) \models C(a)$, if $a^{\mathcal{I}} \in C^{\mathcal{I}}$ for all models $\mathcal{I}$ of $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$.

Definition 23 (Section 6, p. 747 of the journal version):

> A cKB $\mathrm{Circ}_{\mathrm{CP}}(\mathcal{T}, \mathcal{A})$ with $\mathrm{CP} = (\prec, M, F, V)$ is called role-minimizing if $F$ contains no role names.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, "The complexity of circumscription in DLs", *Journal of Artificial Intelligence Research* 35:717–773, 2009, <https://doi.org/10.1613/jair.2763>; read as arXiv:1401.3476v1, <https://arxiv.org/abs/1401.3476v1>: Section 2 (the fragments of $\mathcal{ALCQIO}$, TBoxes and ABoxes, p. 5) and Section 2.2 (Definitions 2 and 3, pp. 9–10); Definition 23 is read in the journal version, <https://jair.org/index.php/jair/article/download/10620/25399>, p. 747.
