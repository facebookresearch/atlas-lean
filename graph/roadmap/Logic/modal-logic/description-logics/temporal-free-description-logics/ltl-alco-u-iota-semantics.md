# Values, extensions and satisfaction in a partial trace

Let $\mathfrak M = ((\mathbb N, <), \Delta, \mathcal I)$ be a [partial trace](partial-and-total-traces.md) and $t \in \mathbb N$ an instant. The value $\tau^{\mathcal I_t}$ of a term and the extension $C^{\mathcal I_t} \subseteq \Delta$ of a concept of [LTL over ALCO with the universal role and definite descriptions](ltl-alco-u-iota-concepts-and-formulas.md) are defined together, by induction on terms and concepts:

- for an individual name $a$, the value $a^{\mathcal I_t}$ is the one given by $\mathcal I_t$, if any; $(\iota C)^{\mathcal I_t} = d$ if $C^{\mathcal I_t} = \{d\}$ for some $d \in \Delta$, and $(\iota C)^{\mathcal I_t}$ is undefined otherwise; a term $\tau$ denotes at $t$ if $\tau^{\mathcal I_t}$ is defined;
- $A^{\mathcal I_t}$ is the one given by $\mathcal I_t$, $(\neg C)^{\mathcal I_t} = \Delta \setminus C^{\mathcal I_t}$, $(C \sqcap D)^{\mathcal I_t} = C^{\mathcal I_t} \cap D^{\mathcal I_t}$, and, for $s$ a role name or $u$, $(\exists s.C)^{\mathcal I_t} = \{\, d \in \Delta \mid (d, e) \in s^{\mathcal I_t} \text{ for some } e \in C^{\mathcal I_t} \,\}$;
- $\{\tau\}^{\mathcal I_t} = \{\tau^{\mathcal I_t}\}$ if $\tau$ denotes at $t$, and $\{\tau\}^{\mathcal I_t} = \emptyset$ otherwise;
- $(C \mathbin{\mathcal U} D)^{\mathcal I_t}$ is the set of $d \in \Delta$ for which there is an instant $t' > t$ with $d \in D^{\mathcal I_{t'}}$ and $d \in C^{\mathcal I_v}$ for every instant $v$ with $t < v < t'$.

Satisfaction $\mathfrak M, t \models \varphi$ of a formula $\varphi$ at $t$ is defined by induction on formulas:

- $\mathfrak M, t \models C \sqsubseteq D$ if and only if $C^{\mathcal I_t} \subseteq D^{\mathcal I_t}$;
- $\mathfrak M, t \models C(\tau)$ if and only if $\tau$ denotes at $t$ and $\tau^{\mathcal I_t} \in C^{\mathcal I_t}$;
- $\mathfrak M, t \models r(\tau_1, \tau_2)$ if and only if $\tau_1$ and $\tau_2$ denote at $t$ and $(\tau_1^{\mathcal I_t}, \tau_2^{\mathcal I_t}) \in r^{\mathcal I_t}$;
- $\mathfrak M, t \models \neg\varphi$ if and only if not $\mathfrak M, t \models \varphi$, and $\mathfrak M, t \models \varphi \wedge \psi$ if and only if $\mathfrak M, t \models \varphi$ and $\mathfrak M, t \models \psi$;
- $\mathfrak M, t \models \varphi \mathbin{\mathcal U} \psi$ if and only if there is an instant $t' > t$ with $\mathfrak M, t' \models \psi$ and $\mathfrak M, v \models \varphi$ for every instant $v$ with $t < v < t'$.

A formula $\varphi$ is partial satisfiable if $\mathfrak M, 0 \models \varphi$ for some partial trace $\mathfrak M$, and total satisfiable if $\mathfrak M, 0 \models \varphi$ for some total trace $\mathfrak M$.

## Remarks

The source defines the value of a term, the extension of a concept and the satisfaction of a formula at a world of an epistemic interpretation by the usual clauses together with those for individual names, definite descriptions, nominals, assertions and concept inclusions that the page gives, a term denoting in $\mathcal I_w$ when its value is defined (Section 2, p. 3). For traces it defines them in the same way, with clauses for $\mathcal U$ in place of those for the epistemic diamond, and calls a formula or a concept partial or total satisfiable when some partial or total trace, respectively, satisfies it at instant $0$ (Section 2, p. 3). The page writes the usual clauses for concept names, $\neg$, $\sqcap$ and $\exists s$ out, writes $t'$ for the instant that the source calls $u$, and reads $T$ as $\mathbb N$, the instants of the flow of time $(\mathbb N, <)$.

The source's claims beyond the statement above. The source notes that assertions add nothing to concept inclusions: $C(\tau)$ is expressed by the concept inclusions $\top \sqsubseteq \exists u.\{\tau\}$ and $\{\tau\} \sqsubseteq C$, and $r(\tau_1, \tau_2)$ by $\top \sqsubseteq \exists u.\{\tau_1\}$ and $\{\tau_1\} \sqsubseteq \exists r.\{\tau_2\}$ (Section 2, p. 3).

## Depends on

- [Concepts and formulas of LTL over ALCO with the universal role and definite descriptions](ltl-alco-u-iota-concepts-and-formulas.md)
- [Partial and total traces over the natural numbers](partial-and-total-traces.md)

## Proof depends on

None.

## Sources

- A. Artale and A. Mazzullo, "Non-Rigid Designators in Epistemic and Temporal Free Description Logics (Extended Abstract)", in O. Kutz, C. Lutz and A. Ozaki (eds.), *Proceedings of the 36th International Workshop on Description Logics (DL 2023)*, CEUR Workshop Proceedings 3515, 2023, paper 4 of the extended abstracts; read in the open-access PDF at <https://ceur-ws.org/Vol-3515/abstract-4.pdf>, which has 7 pages and no printed page numbers, counted here from its first page: Section 2, p. 3. The extended version, [arXiv:2308.08640v1](https://arxiv.org/abs/2308.08640v1), gives the same definitions in Sections 2.1 and 2.2, pp. 4–5.
