# The n-frame and the frame formula of a finite simple relation algebra

Let $\mathfrak{A}$ be a finite simple [relation algebra](relation-algebras.md) and let $n \ge 3$. A triple $(t_0, t_1, t_2)$ of atoms of $\mathfrak{A}$ is *consistent* if $t_2^\smile \le t_0 ; t_1$. Let $T_{\mathfrak{A}}$ be the set of consistent triples, and write $t$ for the triple $(t_0, t_1, t_2)$. The *$n$-frame of $\mathfrak{A}$* is

$$
\mathcal{F}_{\mathfrak{A},n} = (T_{\mathfrak{A}}, R_0, R_1, \dots, R_{n-1}),
$$

where, for $t, t' \in T_{\mathfrak{A}}$, $t R_i t'$ if and only if $t_i = t'_i$ when $i < 3$, and $R_i$ is the identity relation on $T_{\mathfrak{A}}$ when $3 \le i < n$. Choose distinct propositional variables, one for each point of $T_{\mathfrak{A}}$ and denoted by that point. The *frame formula* $\varphi_{\mathfrak{A}}$ of $\mathfrak{A}$ is the Yankov–Fine frame formula of $\mathcal{F}_{\mathfrak{A},3}$, the $3$-modal formula

$$
\Box^+ \bigvee_{p \in T_{\mathfrak{A}}} \Bigl(p \wedge \neg \bigvee_{p' \in T_{\mathfrak{A}} \setminus \{p\}} p'\Bigr) \wedge \Box^+ \bigwedge_{\substack{i < 3,\ p, p' \in T_{\mathfrak{A}} \\ p R_i p'}} (p \to \Diamond_i p') \wedge \Box^+ \bigwedge_{\substack{i < 3,\ p, p' \in T_{\mathfrak{A}} \\ \text{not } p R_i p'}} (p \to \neg\Diamond_i p'),
$$

where $\Box_i^+ \psi$ abbreviates $\psi \wedge \Box_i \psi$ and $\Box^+ \psi$ abbreviates $\Box_0^+ \Box_1^+ \Box_2^+ \psi$. The relations $R_0, \dots, R_{n-1}$ are equivalence relations.

## Remarks

On p. 5, for a finite simple relation algebra $\mathfrak{A}$, the source calls a triple $(t_0, t_1, t_2)$ of atoms consistent if $t_2^\smile \le t_0 ; t_1$, and builds from these triples both the $n$-frame $\mathcal{F}_{\mathfrak{A},n}$ and the 3-modal formula $\varphi_{\mathfrak{A}}$. The points form the set $\mathcal{T}_{\mathfrak{A}}$, one point $t = t_0t_1t_2$ per consistent triple; two points are $R_i$-related, for $i < 3$, when they share their $i$-th atom, $t_i = t'_i$, and for $3 \le i < n$ the relation $R_i$ is the identity on $\mathcal{T}_{\mathfrak{A}}$. The source sets $\mathcal{F}_{\mathfrak{A},n} = (\mathcal{T}_{\mathfrak{A}}, R_0, R_1, R_2, \dots, R_{n-1})$, observes that it is finite with all $R_i$ equivalences, and takes $\varphi_{\mathfrak{A}}$ to be the Yankov–Fine frame formula of $\mathcal{F}_{\mathfrak{A},3}$, as described in its Section 2.

There (p. 3) each point $p$ of a finite frame $\mathcal{F}$ gets its own propositional variable, also named $p$, and $\varphi_{\mathcal{F}}$ is the Yankov–Fine frame formula of $\mathcal{F}$; after the conjuncts (2) to (4) the source uses $\Box_i^+ \psi$ for $\psi \wedge \Box_i \psi$ and $\Box^+ \psi$ for $\Box_0^+ \Box_1^+ \Box_2^+ \psi$. It also notes on p. 3 that $\mathcal{F}_{\mathfrak{A},n}$ and $\varphi_{\mathfrak{A}}$ are obtained recursively.

## Depends on

- [Relation algebras, simple relation algebras and their representations](relation-algebras.md)
- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)

## Proof depends on

None.

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 1, p. 3 (the frame and the formula are computed from the algebra), Section 2, p. 3 (the Yankov–Fine frame formula of a finite 3-frame, conjuncts (2) to (4)), and Section 3, p. 5 (consistent triples, $\mathcal{F}_{\mathfrak{A},n}$ and $\varphi_{\mathfrak{A}}$).
