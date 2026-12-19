# Regularity of the surfaces of a context-free language of Dyck primes is undecidable

No algorithm decides, for a context-free language of Dyck primes, whether all its surfaces are regular.

An input is a pair $(A, G)$ of a nonempty finite set $A$ of opening tags, with closing tags $\bar A$, and a [context-free grammar](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) $G$ over $A \cup \bar A$ whose language $L(G)$ is contained in the set $D_A$ of [Dyck primes](dyck-primes.md) over $A$; pairs of a finite set of tags and a context-free grammar are identified with natural numbers through a computable coding.

**Theorem (Berstel and Boasson).** No [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) predicate $P$ on such pairs satisfies, for every input $(A, G)$: $P(A, G)$ holds if and only if the [surface](surfaces.md) $S_a(L(G))$ is a regular language for every $a \in A$.

## Remarks

The source states: "Corollary 5.4 Given a context-free subset of the Dyck set, it is undecidable whether its surfaces are regular." (Section 5, p. 15). The page restricts the inputs to grammars with $L(G) \subseteq D_A$ because the source's construction yields languages contained in $D_c \subseteq D_A$, so the proof gives undecidability whichever set "the Dyck set" denotes; the source calls $D_A$ "the set of Dyck primes over A" (Section 3, p. 6).

## Depends on

- [Context-free languages](../../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Dyck primes](dyck-primes.md)
- [Surfaces of a language over a set of tags](surfaces.md)
- [Kleene's theorem](../../../automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Expansion

The source's proof reuses the language $\hat L$ built from an instance of the Post correspondence problem in the proof that being an XML-language is undecidable: "With the notation of the proof of Proposition 5.3, the surface $S_c(\hat L)$ of the language $\hat L$ is the language L, and L is regular iff the associated PCP has no solution." (p. 15). Every tag of $A = \{a_1, \dots, a_n, a, b, c\}$ occurs in $\hat L$, and its surfaces at the tags other than $c$ are $\{\varepsilon\}$, and so regular. The step "L is regular iff the associated PCP has no solution" is the regularity criterion named in the expansion of [Whether a context-free language is an XML-language is undecidable](being-an-xml-language-is-undecidable.md); a good expansion links the page for that criterion here.

## Sources

- J. Berstel and L. Boasson, "Formal properties of XML grammars and languages", *Acta Informatica* 38(9) (2002), pp. 649–671, doi:10.1007/s00236-002-0085-4; read as arXiv:cs/0011011v1, <https://arxiv.org/abs/cs/0011011v1>: Section 3, p. 6 (the set of Dyck primes), and Section 5, Corollary 5.4 and its proof, p. 15, in the numbering of that version.
