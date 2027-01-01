# Equivalence of erasing pattern languages with length constraints is undecidable

No algorithm decides whether two patterns whose variables are subject to linear constraints on their substitution lengths generate the same
erasing pattern language, even for patterns without letters and constraints without disjunctions.

Use [pattern languages](erasing-language.md) over a finite alphabet $\Sigma$. A *length constraint* is a disjunction of systems of linear Diophantine inequalities over variables; a *pattern with length
constraints* is a pair $(\alpha, \ell_\alpha)$ of a pattern and a length constraint on variables of $\alpha$. A substitution $h$ is *$\ell_\alpha$-valid* if the lengths $|h(x)|$ satisfy $\ell_\alpha$, and the erasing and non-erasing languages
$L_E(\alpha, \ell_\alpha)$ and $L_{NE}(\alpha, \ell_\alpha)$ collect the words $h(\alpha)$ over $\ell_\alpha$-valid substitutions $h$, non-erasing ones for $L_{NE}$. Patterns may carry regular and length constraints together.

The inequalities have integer coefficients and their unknowns, one for each variable $x$ of the pattern, stand for the lengths $|h(x)| \in \mathbb{N}$; the alphabet $\Sigma$ is fixed, and an instance consists of the patterns with their constraints, regular constraints being given by finite automata.

**Theorem (Nowotka and Wiedenhöft).** For every alphabet $\Sigma$ with $|\Sigma| \ge 2$:

1. it is undecidable, given patterns with length constraints $(\alpha, \ell_\alpha)$ and $(\beta, \ell_\beta)$, whether $L_E(\alpha, \ell_\alpha) = L_E(\beta, \ell_\beta)$, even when $\alpha$ and $\beta$ are terminal-free and $\ell_\alpha, \ell_\beta$ contain no disjunction (Theorem 8 of the published version; the proof reduces emptiness of nondeterministic two-counter automata);
2. inclusion $L_{NE}(\alpha, \ell_\alpha) \subseteq L_{NE}(\beta, \ell_\beta)$ is undecidable for terminal-free patterns with length constraints, even without disjunctions (Theorem 12);
3. it is undecidable, given patterns with regular and length constraints, whether their non-erasing languages are equal, even for terminal-free patterns (Theorem 19).

Equivalence of erasing pattern languages without constraints is a long-standing open problem, while for non-erasing ones it is trivially decidable; item 1 shows that length constraints, like regular constraints, make the erasing
case undecidable. Membership stays NP-complete with length constraints.

## Depends on

- [Pattern](pattern.md)
- [Subst Word](subst-word.md)
- [Erasing Language](erasing-language.md)
- [Non Erasing Language](non-erasing-language.md)
- [Constrained Pattern](constrained-pattern.md)
- [Non Erasing Constrained Language](non-erasing-constrained-language.md)
- [Pattern languages with length constraints](pattern-languages-with-length-constraints.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Emptiness for nondeterministic two-counter automata without input](two-counter-automaton-emptiness.md) (items 1 and 3)
- [Saarela's theorem on terminal-free non-erasing inclusion over two letters](binary-terminal-free-non-erasing-inclusion.md) (item 2, binary case)
- [Eliminating terminals with regular and length constraints](eliminating-terminals-with-joint-constraints.md) (item 3)

## Informally uses

- [Undecidability of pattern-language inclusion](pattern-language-inclusion-undecidable.md), specifically the non-erasing case without constraints, where terminals are allowed. For item 2 over alphabets of at least three letters, Nowotka and Wiedenhöft adapt the universal Turing machine construction from Bremer and Freydenberger's proof.

## Expansion

The proofs still need pages for their reductions:

- Items 1 and 3: the construction of the two constrained patterns from a nondeterministic two-counter automaton without input, adapting the inclusion constructions of Jiang et al. and of Freydenberger and Reidenbach, so that one language contains the other and the two differ exactly on encodings of accepting computations (Appendix A of Nowotka and Wiedenhöft).
- Item 2 for alphabets of at least three letters: the universal Turing machine that the construction starts from, to be listed under Proof depends on, and the adaptation of the Bremer–Freydenberger construction to terminal-free patterns with length constraints (Appendix C of Nowotka and Wiedenhöft).

## Sources

- D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern languages with length constraints is undecidable", CPM 2025, LIPIcs 331, paper 4, doi:10.4230/LIPIcs.CPM.2025.4, arXiv:2411.06904v2, §2.1; §3, Theorems 6, 8 and 10, Corollary 11 and the discussion of Theorem 12; §4, Corollary 16 and the discussion of Theorem 19; Appendix A and the binary construction and its extension in Appendix C.
