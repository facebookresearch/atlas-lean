# The infinite PCP in a regular ω-language is Σ¹₁-complete

Deciding whether an instance of the infinite Post correspondence problem has an infinite solution in a given regular
ω-language is $\Sigma^1_1$-complete. Without the regular constraint, the problem on instances of nonempty words is
[$\Pi^0_1$-complete](infinite-pcp-is-pi01-complete.md).

**Theorem (Finkel).** The set of indices $\bar I$ of the instances of the
[infinite Post correspondence problem in a regular ω-language](omega-pcp-in-a-regular-omega-language.md) that have a
solution is [$\Sigma^1_1$-complete](../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma-complete.md): it
belongs to $\Sigma^1_1$, and every $\Sigma^1_1$ set of natural numbers is the inverse image of it under a total computable
injection.

## Remarks

The source's claims beyond the statement above. The problem lies beyond the arithmetical hierarchy and is highly
undecidable (abstract, p. 1; Section 1, p. 3). The source presents the theorem as a realization of
Harel's remark that $\Sigma^1_1$-complete versions of the Post correspondence problem can be defined (abstract, p. 1;
Section 1, p. 3). It recalls that without the automaton the infinite Post correspondence problem on such instances is
undecidable, by results of Ruohonen and of Gire (Theorem 3.2, p. 7), as is the finite
[Post correspondence problem](exists-not-tm2-decidable-pcp.md) (Theorem 3.1, p. 7). It applies the theorem to show that
[disjointness of infinitary rational relations is Π¹₁-complete](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/infinitary-rational-relations/disjointness-of-infinitary-rational-relations.md)
(Theorem 4.2, p. 10), that
[the existence of a continuity point of an ω-rational function is Σ¹₁-complete](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/infinitary-rational-relations/existence-of-a-continuity-point-of-an-omega.md)
(Theorem 4.6, p. 12) and that
[regularity of the continuity set of an ω-rational function is Π¹₁-complete](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/infinitary-rational-relations/omega-rational-continuity-regularity-complete.md)
(Theorem 4.9, p. 16).

## Depends on

- [The infinite Post correspondence problem in a regular ω-language](omega-pcp-in-a-regular-omega-language.md)
- [$\Sigma^1_n$-completeness under injective reductions](../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma-complete.md)

## Proof depends on

- [The infinite PCP in a regular ω-language is in Σ¹₁](omega-pcp-reg-is-in-sigma11.md)

## Expansion

A good expansion links a page, from a source that proves it, stating that the indices of nondeterministic Turing machines
with a recurring computation started on a blank tape, that is, an infinite computation that visits the initial state
infinitely often, form a $\Sigma^1_1$-complete set (the source cites this as Harel's theorem, Theorem 2.10), and adds a
page, from a source that proves it, for a total computable injective reduction from that set to the solvable instances.

## Sources

- O. Finkel, "Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language", *International Journal of Foundations of Computer Science* 23(7):1481–1497, 2012, doi:[10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606) (not read; unverified); read in arXiv:1107.5886v1: Theorem 3.3 (p. 7) and the membership half of its proof (pp. 7–8), with the 1-reductions and completeness of Section 2 (p. 6); the abstract and Section 1 (pp. 1 and 3), Theorems 3.1 and 3.2 (p. 7) and Theorems 4.2, 4.6 and 4.9 (pp. 10, 12 and 16) for the remarks.
