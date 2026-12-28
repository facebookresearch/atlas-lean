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
- [Linear bounded automaton](../../../context-sensitive-and-chomsky-hierarchy/linear-bounded-automata/linear-bounded-automaton.md)

## Expansion

The proof reduces emptiness of linear bounded automata. A configuration with tape $a_0 \cdots a_n$ (end markers included),
state $q$ and head on $a_i$ is encoded as $w_C = \# a_0 \cdots a_{i-1} q a_i \cdots a_n \#$; all configurations of a run have
encodings of the same length. Because of this, the relation of pairs
$(w_{C'_1} \cdots w_{C'_m},\ w_{C_0} w_{C_1} \cdots w_{C_m})$ in which each $C'_{i+1}$ is a successor of $C_i$, $C_0$ is initial and
$C_m$ is final, is regular: the two components stay a constant delay apart. A pair of this relation with its first component, the
shorter one, a suffix of the second forces $C'_i = C_i$ for every $i$, so the intersection with $\preceq_{\mathrm{suff}}$ is nonempty exactly
when the automaton has an accepting computation. Inserting blocks of $\#$ symbols makes the subword relation behave like the
suffix relation, and a uniform binary coding of the letters gives the result over a two-letter alphabet.

- Prove that checking whether the language accepted by a given [linear bounded automaton](../../../context-sensitive-and-chomsky-hierarchy/linear-bounded-automata/linear-bounded-automaton.md) is nonempty is undecidable (stated without proof in Barceló, Figueira and Libkin, 2013, LMCS 9(3:01), Section 5.1, proof of Theorem 5.1, p. 13).
- Find a source for the regularity of the immediate-successor relation $R_{\mathrm{imm}}^A = \{(w_C, w_{C'}) : C' \text{ is an immediate successor of } C\}$ on configuration encodings $w_C = \$ a_0 \dots a_{i-1} q a_i \dots a_n \$$ (the separator written $\#$ in the paragraph above) of a linear bounded automaton $A$ (Barceló, Figueira and Libkin, 2013, LMCS 9(3:01), p. 13, cite Benedikt et al., Blumensath–Grädel, and Bruyère et al.).
- Prove that for a linear bounded automaton $A$, the iterated successor relation $R_A = \{(w_{C_1'} \cdots w_{C_m'},\ w_{C_0} w_{C_1} \cdots w_{C_m}) : C_{i+1}' \text{ is an immediate successor of } C_i \text{ for } i < m,\ C_0 \text{ initial},\ C_m \text{ final}\}$ is regular and effectively constructible from $A$ (Barceló, Figueira and Libkin, 2013, LMCS 9(3:01), Section 5.1, proof of Theorem 5.1, p. 13, with the components ordered as the definition of $\preceq_{\mathrm{suff}}$, p. 12, requires).
- Prove that $R_A \cap {\preceq_{\mathrm{suff}}}$ is nonempty if and only if $A$ has an accepting computation (Barceló, Figueira and Libkin, 2013, LMCS 9(3:01), Section 5.1, proof of Theorem 5.1, pp. 13–14, with the components ordered as the definition of $\preceq_{\mathrm{suff}}$, p. 12, requires).
- Prove that inserting an extra $\$$ between $w_{C_0}$ and $w_{C_1}$ and two extra $\$$ after $w_{C_m}$ in the longer component, and two extra $\$$ before $w_{C_1'}$ and after $w_{C_m'}$ in the shorter component, preserves regularity (bounded delay $1$ or $2$) and reduces the subword test $\preceq$ to the suffix test via the two occurrences of $\$\$\$$ (Barceló, Figueira and Libkin, 2013, LMCS 9(3:01), Section 5.1, proof of Theorem 5.1, p. 14).
- Prove that replacing each letter of $\Sigma = \Gamma \sqcup Q \sqcup \{\$\}$ by a fixed-length binary code word of length $\lceil \log_2(|\Gamma| + |Q| + 1) \rceil$ over $\{0, 1\}$ preserves equal configuration-encoding length and carries the same suffix and subword undecidability proof over the two-letter alphabet $\{0, 1\}$ (stated without proof in Barceló, Figueira and Libkin, 2013, LMCS 9(3:01), Section 5.1, proof of Theorem 5.1, p. 14).

## Sources

- P. Barceló, D. Figueira and L. Libkin, "Graph logics with rational relations", *Logical Methods in Computer Science* 9(3), paper 1, 2013, doi:10.2168/LMCS-9(3:1)2013; Section 5 of the version arXiv:1304.4150v2: Theorem 5.1 (the first theorem of the section), the corollary after it and their common proof, Theorem 5.5 (the subsequence relation), and the summary table of Section 7 (the subsequence relation).
- Pablo Barceló, Diego Figueira and Leonid Libkin, "Graph logics with rational relations", [*Logical Methods in Computer Science* 9(3), Article 1, 2013, pp. 1–44](https://lmcs.episciences.org/664/pdf) (doi:10.2168/LMCS-9(3:1)2013; published LMCS PDF SHA-256 `57fd7fc67279ed0ad1522448fda872c2308fb8bc5bb22c83d63f8ce4fc925282`): Section 5.1, Theorem 5.1 and its proof, pp. 12–14.
