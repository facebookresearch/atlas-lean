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

**The source's version.** Bonatti, Lutz and Wolter (Section 2, p. 5 of the arXiv preprint) start from $\mathcal{ALC}$, whose concepts are built with negation, conjunction and disjunction together with universal and existential restrictions, and name larger fragments of $\mathcal{ALCQIO}$ by appending letters: $Q$ adds number restrictions, $\mathcal{I}$ inverse roles, $\mathcal{O}$ nominals.

On the same page, TBoxes (in the general sense) are finite sets of concept implications (CIs) $C \sqsubseteq D$, $C$ and $D$ being concepts, while ABoxes are finite sets whose members are concept assertions $C(a)$ or role assertions $r(a, b)$ ($a, b$ individual names, $r$ a role name, $C$ a concept).

Definition 2 (Section 2.2, p. 9): given a TBox $\mathcal{T}$, an ABox $\mathcal{A}$ and a circumscription pattern $\text{CP} = (\prec, M, F, V)$ whose components $M, F, V$ split the predicates of $\mathcal{T}$ and $\mathcal{A}$ into three disjoint parts, $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$ is a circumscribed knowledge base (cKB). An interpretation $\mathcal{I}$ is one of its models when $\mathcal{I}$ models $\mathcal{T}$ and $\mathcal{A}$ and is minimal for $<_{\text{CP}}$ among such models: no model $\mathcal{I}'$ of $\mathcal{T}$ and $\mathcal{A}$ satisfies $\mathcal{I}' <_{\text{CP}} \mathcal{I}$.

The reasoning problems (Section 2.2, p. 9) are posed for the eight DLs of the previous section, collected as $\mathcal{DL}$: $ALC, ALCI, ALCO, ALCQ, ALCQI, ALCIO, ALCQO$ and $ALCQIO$.

Definition 3 (p. 10) calls a concept $C$ satisfiable with respect to $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$ if $C^{\mathcal{I}} \neq \emptyset$ in at least one model $\mathcal{I}$ of that cKB; for $\mathcal{L} \in \mathcal{DL}$, the corresponding satisfiability problem receives $C$ and $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$, both expressed in $\mathcal{L}$, and must decide this.

It also says that an individual name $a$ is an instance of $C$ with respect to $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A})$, written $\text{Circ}_{\text{CP}}(\mathcal{T}, \mathcal{A}) \models C(a)$, if every model $\mathcal{I}$ of the cKB has $a^{\mathcal{I}} \in C^{\mathcal{I}}$.

Definition 23 (Section 6, p. 747 of the journal version) calls a cKB $\mathrm{Circ}_{\mathrm{CP}}(\mathcal{T}, \mathcal{A})$, with $\mathrm{CP} = (\prec, M, F, V)$, role-minimizing when $F$ has no role names among its members.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, "The complexity of circumscription in DLs", *Journal of Artificial Intelligence Research* 35:717–773, 2009, <https://doi.org/10.1613/jair.2763>; read as arXiv:1401.3476v1, <https://arxiv.org/abs/1401.3476v1>: Section 2 (the fragments of $\mathcal{ALCQIO}$, TBoxes and ABoxes, p. 5) and Section 2.2 (Definitions 2 and 3, pp. 9–10); Definition 23 is read in the journal version, <https://jair.org/index.php/jair/article/download/10620/25399>, p. 747.
