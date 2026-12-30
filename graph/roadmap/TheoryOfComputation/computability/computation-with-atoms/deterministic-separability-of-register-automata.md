# Decidability of deterministic separability for nondeterministic register automata

Given two nondeterministic register automata (without guessing) over equality atoms whose recognized data languages are disjoint, is it decidable whether there exists a deterministic register automaton whose language contains the first and is disjoint from the second?

A *register automaton* (without guessing) over a countable infinite set of equality atoms $\mathbb{A}$ is a finite-state automaton equipped with finitely many registers storing elements of $\mathbb{A}$; at each transition reading a data letter $a \in \mathbb{A}$, it compares $a$ for equality with register contents, optionally stores $a$ in a register, and updates its control state (without nondeterministically guessing unseen atoms into registers). Let NRA and DRA denote the classes of languages recognized by nondeterministic and deterministic register automata without guessing, respectively. Given disjoint languages $L_1, L_2 \in \mathrm{NRA}$, a *DRA separator* is a language $S \in \mathrm{DRA}$ with $L_1 \subseteq S$ and $S \cap L_2 = \emptyset$. When $L_1$ and $L_2$ are exact complements, a DRA separator always exists (Klin, Lasota, and Toruńczyk, FoSSaCS 2021, Theorem 1); for arbitrary disjoint NRA languages, a separator need not exist, and deciding its existence when the number of registers of the separator is not fixed in advance is open.

## Depends on

- [Equality atoms](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/without-guessing/equality-atoms.md)
- [Register automata without guessing](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/without-guessing/register-automaton.md) and [their languages](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/without-guessing/language.md)
- [NRA-recognizable languages](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/without-guessing/nra-recognizable.md)
- [Deterministic register automata](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/without-guessing/determinism.md) and [DRA-recognizable languages](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/without-guessing/dra-recognizable.md)

## Proof depends on

None.

## Expansion

Add settled pages for the correspondence between register automata without guessing and orbit-finite automata in the nondeterministic and unambiguous cases, and for the decidability of DRA separability when the number of registers of the separating automaton is fixed in advance (Clemente, Lasota, and Piórkowski, ICALP 2020). This page stays a question until a settling source resolves it.

## What would settle it

Either a terminating algorithm that, given any two nondeterministic register automata (without guessing) over equality atoms recognizing disjoint languages, decides whether some deterministic register automaton (with arbitrarily many registers) separates them, or a proof that this decision problem is undecidable. Deciding separability only for a fixed register bound $k$ on the separator, or restricting to complementing pairs $L_2 = \mathbb{A}^* \setminus L_1$, does not settle the general problem.

## Status

The cited FoSSaCS 2021 paper states that deterministic separability for disjoint NRA is decidable when the number of registers of the separating automaton is fixed (Clemente, Lasota, and Piórkowski, ICALP 2020) and remains open in general; this page does not certify its present status.

## Related results

The linked definitions use letters consisting of a label and an atom, and the language classes require a positive finite number of registers. The results below use a finite label set. A singleton label set gives the words in $\mathbb{A}^*$ used here.

- **Complementary languages.** [Theorem 1 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021)](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-08/nra-and-co-nra-imp-dra.md), [the equality of language classes](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-08/dra-recognizable-iff-nra-and-co-nra.md) and [elementary bounds on registers and configuration orbits](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-09/exists-dra-with-elementary-bounds.md).
- **Disjoint languages with three labels.** The [red and blue last-colour languages](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-04/last-color-lang.md) are [disjoint](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-04/disjoint-last-color-lang.md) and each is [recognized with one register](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-04/is-one-nrarecognizable-last-color-lang.md). This [pair](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-04/exists-disjoint-nra-not-dra-separable.md) has [no DRA separator](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-04/not-exists-dra-separator.md), but it has a [separator](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-09/exists-ura-separator-last-color-lang.md) recognized by an [unambiguous register automaton](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/without-guessing/unambiguity.md).
- **Search over equality atoms $\mathbb{N}$.** [Soundness of bounded search](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-06/separates-of-search-up-to-eq-some.md) and [eventual success when a separator exists](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-06/search-up-to-is-some-of-separator.md) give a semi-decision procedure, not a stopping criterion for negative instances.
- **Orbit-finiteness.** Myhill–Nerode characterizations for [deterministic register automata over equality atoms](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-03/dra-recognizable-iff-orbit-finite-nerode.md) and [orbit-finite deterministic automata](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-03/orbit-finite-myhill-nerode-abstract-form.md) on equivariant languages.

## Sources

- B. Klin, S. Lasota and S. Toruńczyk, "Nondeterministic and co-Nondeterministic Implies Deterministic, for Data Languages", *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, LNCS 12650, Springer, 2021, doi:10.1007/978-3-030-71995-1_19, author copy <https://www.cs.ox.ac.uk/people/bartek.klin/papers/fossacs21.pdf>: Abstract, Section 1 (register automata without guessing), and Section 9 (Final remarks, p. 19: non-extension to disjoint non-complementing pairs and open status of general DRA separability).
- L. Clemente, S. Lasota and R. Piórkowski, "Timed Games and Deterministic Separability", *ICALP 2020*, LIPIcs 168, Schloss Dagstuhl, 2020, pp. 121:1–121:16 (decidability for a fixed number of registers of the separator, cited in FoSSaCS 2021, Section 9).
