# Intersecting a regular relation with the suffix or subword relation is undecidable

No algorithm decides whether a given regular relation contains a pair of words in which the first is a suffix of the second,
and none decides it for the subword (factor) relation.

For words $u, w$ write $u \preceq_{\mathrm{suff}} w$ if $w = w' u$ for some word $w'$, and $u \preceq w$ ($u$ is a *subword*,
or factor, of $w$) if $w = w' u w''$ for some words $w', w''$. Let the alphabet $\Sigma$ have at least two letters.

**Theorem.** Each of the following problems is undecidable: given a binary [regular relation](regular-relations.md)
$R \subseteq \Sigma^* \times \Sigma^*$, presented by a nondeterministic finite automaton over $\Sigma_\bot \times \Sigma_\bot$,

1. is $R \cap {\preceq_{\mathrm{suff}}} \neq \emptyset$, that is, is there $(w, w') \in R$ with $w \preceq_{\mathrm{suff}} w'$?
2. is $R \cap {\preceq} \neq \emptyset$, that is, is there $(w, w') \in R$ with $w \preceq w'$?

As a consequence, query evaluation is undecidable for extended conjunctive regular path queries over graph databases once the
suffix or the subword relation is added to them. By contrast, the intersection problem for the subsequence (scattered subword)
relation is decidable (Theorem 5.5 and the table of Section 7), with non-multiply-recursive complexity, and the problem is tractable for every rational relation when $R$ is
recognizable.



## Depends on

- [Regular relations](regular-relations.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of a linear bounded automaton on computable input slices is undecidable](../../../../undecidable-problems/emptiness-problem-for-linear-bounded-automata/exists-is-lba-not-computable-pred-forall.md)

## Expansion

- Prove that checking whether the language accepted by a given [linear bounded automaton](../../../context-sensitive-and-chomsky-hierarchy/linear-bounded-automata/linear-bounded-automaton.md) is nonempty is undecidable (stated without proof in Barceló, Figueira, and Libkin 2013, arXiv:1304.4150v2, Section 5, proof of Theorem 5.1, p. 13).
- Prove that for a linear bounded automaton $A$ with configuration encoding $w_C = \$ a_0 \dots a_{i-1} q a_i \dots a_n \$$, the immediate-successor relation $R_{\mathrm{imm}}^A = \{(w_C, w_{C'}) : C' \text{ is an immediate successor of } C\}$ is a regular relation (used without proof in Barceló, Figueira, and Libkin 2013, arXiv:1304.4150v2, Section 5, proof of Theorem 5.1, p. 13, citing Benedikt, Libkin, Schwentick, and Segoufin 2003, Blumensath and Grädel 2000, and Bruyère, Hansel, Michaux, and Villemaire 1994).
- Prove that for a linear bounded automaton $A$, the equal-length iterated successor relation $R_A = \{(w_{C_0} w_{C_1} \cdots w_{C_m}, w_{C_1'} \cdots w_{C_m'}) : |w_{C_0}| = \cdots = |w_{C_m}| = |w_{C_1'}| = \cdots = |w_{C_m'}|,\ C_{i+1}' \text{ is an immediate successor of } C_i \text{ for } i < m,\ C_0 \text{ initial},\ C_m \text{ final}\}$ is regular and effectively constructible from $A$ (Barceló, Figueira, and Libkin 2013, arXiv:1304.4150v2, Section 5, proof of Theorem 5.1, p. 13).
- Prove that the padded relation $R_A^{\mathrm{sub}} = \{(w_{C_0} \$ w_{C_1} \cdots w_{C_m} \$\$,\ \$\$ w_{C_1'} \cdots w_{C_m'} \$\$) : (w_{C_0} w_{C_1} \cdots w_{C_m}, w_{C_1'} \cdots w_{C_m'}) \in R_A\}$ is a regular relation effectively constructible from $A$ (Barceló, Figueira, and Libkin 2013, arXiv:1304.4150v2, Section 5, proof of Theorem 5.1, p. 14).
- Prove that for a fixed-length binary coding $h \colon \Sigma^* \to \{0, 1\}^*$ mapping every letter of $\Sigma$ to a distinct word of length $d = \lceil \log_2 |\Sigma| \rceil$, the image $(h \times h)(R)$ of any binary regular relation $R \subseteq \Sigma^* \times \Sigma^*$ is a binary regular relation over $\{0, 1\}$ (stated without proof in Barceló, Figueira, and Libkin 2013, arXiv:1304.4150v2, Section 5, proof of Theorem 5.1, p. 14).
- Prove that for a fixed-length binary coding $h \colon \Sigma^* \to \{0, 1\}^*$ of block length $d$, one has $u \preceq_{\mathrm{suff}} v$ if and only if $h(u) \preceq_{\mathrm{suff}} h(v)$ for all $u, v \in \Sigma^*$ (stated without proof in Barceló, Figueira, and Libkin 2013, arXiv:1304.4150v2, Section 5, proof of Theorem 5.1, p. 14).
- Prove that for words $u, v \in \Sigma^*$ in the $\$\$\$$-padded encoding language of $R_A^{\mathrm{sub}}$ and a fixed-length binary coding $h \colon \Sigma^* \to \{0, 1\}^*$ of block length $d$, one has $u \preceq v$ if and only if $h(u)$ occurs as a subword of $h(v)$ at a position divisible by $d$ (stated without proof in Barceló, Figueira, and Libkin 2013, arXiv:1304.4150v2, Section 5, proof of Theorem 5.1, p. 14).

## Sources

- P. Barceló, D. Figueira and L. Libkin, "Graph logics with rational relations", *Logical Methods in Computer Science* 9(3), paper 1, 2013, doi:10.2168/LMCS-9(3:1)2013; Section 5 of the version arXiv:1304.4150v2: Theorem 5.1 (the first theorem of the section), the corollary after it and their common proof, Theorem 5.5 (the subsequence relation), and the summary table of Section 7 (the subsequence relation).
