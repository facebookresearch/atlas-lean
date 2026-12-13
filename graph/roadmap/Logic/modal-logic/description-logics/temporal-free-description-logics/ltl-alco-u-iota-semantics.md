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

The source states: "we define the value $\tau^{\mathcal I_w}$ of a term $\tau$ in $w$ as $a^{\mathcal I_w}$, if $\tau = a$, and as follows, for $\tau = \iota C$: $(\iota C)^{\mathcal I_w} = d$, if $C^{\mathcal I_w} = \{d\}$, for some $d \in \Delta$; and undefined, otherwise. As for the extension of a concept $C$ in $w$, $C^{\mathcal I_w}$ is as usual with the following additions: [...] $\{\tau\}^{\mathcal I_w} = \{\tau^{\mathcal I_w}\}$, if $\tau$ denotes in $\mathcal I_w$, $\emptyset$, otherwise, where a term $\tau$ is said to denote in $\mathcal I_w$ if $\tau^{\mathcal I_w}$ is defined." and "$\mathfrak M, w \models C(\tau)$ iff $\tau$ denotes in $\mathcal I_w$ and $\tau^{\mathcal I_w} \in C^{\mathcal I_w}$, $\mathfrak M, w \models r(\tau_1, \tau_2)$ iff $\tau_1, \tau_2$ denotes in $\mathcal I_w$ and $(\tau_1^{\mathcal I_w}, \tau_2^{\mathcal I_w}) \in r^{\mathcal I_w}$, $\mathfrak M, w \models C \sqsubseteq D$ iff $C^{\mathcal I_w} \subseteq D^{\mathcal I_w}$, [...] together with the usual interpretation of Boolean operators." (Section 2, p. 3; the omitted clauses are those of the epistemic diamond), and "the value of an $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ term $\tau$ at $t$, the extension of an $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ concept $C$ at $t$, the satisfaction of a $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ formula $\varphi$ at $t$, are defined as for the modal case, by replacing the semantics of the $\Diamond$ modal operator with the following one for the $\mathcal U$ temporal operator: $(C \mathbin{\mathcal U} D)^{\mathcal I_t} = \{d \in \Delta \mid$ there is $u \in T$, $t < u$ : $d \in D^{\mathcal I_u}$ and, for all $v \in (t, u)$, $d \in C^{\mathcal I_v}\}$, $\mathfrak M, t \models \varphi \mathbin{\mathcal U} \psi$ iff there is $u \in T$, $t < u$ : $\mathfrak M, u \models \psi$ and, for all $v \in (t, u)$, $\mathfrak M, v \models \varphi$. An $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ formula $\varphi$ (respectively, a concept $C$) is (partial or total) satisfiable, respectively, if $\varphi$ (respectively, $C$) is satisfied at instant $0$ in some (partial or total) trace $\mathfrak M$, respectively." (Section 2, p. 3). The page writes the usual clauses for concept names, $\neg$, $\sqcap$ and $\exists s$ out, writes $t'$ for the instant that the source calls $u$, and reads $T$ as $\mathbb N$, the instants of the flow of time $(\mathbb N, <)$.

The source's claims beyond the statement above. "Assertions are syntactic sugar, since $C(\tau)$ and $r(\tau_1, \tau_2)$ are captured by the following CIs, respectively: $\top \sqsubseteq \exists u.\{\tau\}$, $\{\tau\} \sqsubseteq C$; and $\top \sqsubseteq \exists u.\{\tau_1\}$, $\{\tau_1\} \sqsubseteq \exists r.\{\tau_2\}$." (Section 2, p. 3).

## Depends on

- [Concepts and formulas of LTL over ALCO with the universal role and definite descriptions](ltl-alco-u-iota-concepts-and-formulas.md)
- [Partial and total traces over the natural numbers](partial-and-total-traces.md)

## Proof depends on

None.

## Sources

- A. Artale and A. Mazzullo, "Non-Rigid Designators in Epistemic and Temporal Free Description Logics (Extended Abstract)", in O. Kutz, C. Lutz and A. Ozaki (eds.), *Proceedings of the 36th International Workshop on Description Logics (DL 2023)*, CEUR Workshop Proceedings 3515, 2023, paper 4 of the extended abstracts; read in the open-access PDF at <https://ceur-ws.org/Vol-3515/abstract-4.pdf>, which has 7 pages and no printed page numbers, counted here from its first page: Section 2, p. 3. The extended version, [arXiv:2308.08640v1](https://arxiv.org/abs/2308.08640v1), gives the same definitions in Sections 2.1 and 2.2, pp. 4–5.
