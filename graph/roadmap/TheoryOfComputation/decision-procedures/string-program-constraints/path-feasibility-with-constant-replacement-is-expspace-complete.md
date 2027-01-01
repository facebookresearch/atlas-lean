# Path feasibility with constant replacement, reverse and one-way transducers is EXPSPACE-complete

Path feasibility of loop-free string programs built from concatenation, replaceAll with a constant replacement word, reverse and one-way finite transducers, which need not be functional, with recognisable assertions, is complete for exponential space.

Use the fragments of [SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md). Path feasibility of $\mathrm{SL}[\circ, \mathrm{sreplaceAll}, \mathrm{reverse}, \mathrm{FT}]$ is [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)-complete.

## Remarks

The source's claims beyond the statement above. A replaceAll with a regular pattern $e$ and a constant replacement word $u$ can be written as a one-way transducer, by the 2018 replaceAll paper [18], but the transducer can be exponentially larger (Section 4.2). The lower bound in Theorem 5.6 is that of Lin and Barceló [42] for concatenation with one-way transducers (Section 5.2, after Theorem 5.6); see [straight-line satisfiability is EXPSPACE-hard with functional transducers](straight-line-transducer-expspace/functional-transducer-hardness.md).

## Depends on

- [Fragments of SL with one-way transducers](fragments-of-sl-with-one-way-transducers.md)
- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [Acyclic transducer constraints are PSPACE-complete](acyclic-transducer-constraints-are-pspace-complete.md)
- [Straight-line satisfiability is EXPSPACE-hard with functional transducers](straight-line-transducer-expspace/functional-transducer-hardness.md)
- [The copy translation preserves assignments after reassembly](straight-line-transducer-expspace/assignment-preserving-copy-translation.md)
- [Each chosen copy branch is an acyclic conjunction](straight-line-transducer-expspace/acyclic-copy-branches.md)
- [Straight-line replaceAll with regular patterns is in EXPSPACE](straight-line-replaceall-with-regular-patterns-is-in-expspace.md)
- [Savitch's theorem](../../complexity-classes/savitch.md)

## Expansion

This node still needs its proof broken down (Theorem 5.6 and the four-step procedure after it).

Upper bound. (1) Guess a disjunct of each recognisable assertion and split it into membership assertions. (2) Replace each $\mathrm{replaceAll}_e(x, u)$ by a one-way transducer $T_{e,u}$ that the source says is constructible in exponential time from $e$ and $u$, citing the 2018 paper; an expansion must build it, from the parsing automaton of that paper's Sections 7 and 8, and check that it reads one letter per transition. (3) Remove concatenation by splitting each variable into segments, by induction on the dependency graph from the input variables: the [copy translation](straight-line-transducer-expspace/assignment-preserving-copy-translation.md) does this for concatenation and transducers, reverse needs a further case, and choosing one branch leaves an [acyclic conjunction](straight-line-transducer-expspace/acyclic-copy-branches.md); the number of fresh variables depends only on the dependency graph, not on the transducers, so the result is exponential in the size after step (1). (4) Remove reverse: add a reversed copy $x^{(\pi)}$ of each variable, replace $y := \mathrm{reverse}(x)$ by $x^{(\pi)}$, and process the assignments in order, replacing a transducer $T$ by its reversal $T^\pi$ (transitions reversed, each emitted word reversed too, initial and final states swapped, which allows several initial states; or these merged into one fresh initial state that duplicates their outgoing transitions and is final exactly when one of them is, so that acceptance of the empty word is preserved) whenever the other copy of a variable has already been used, so that exactly one of $x$ and $x^{(\pi)}$ occurs; the automata of the assertions are reversed accordingly (Example 5.7). What remains is an exponential-size acyclic conjunction of transducers and regular constraints, decided in polynomial space in its size ([acyclic transducer constraints are PSPACE-complete](acyclic-transducer-constraints-are-pspace-complete.md)), hence nondeterministic exponential space overall and exponential space by Savitch's theorem. The source does not prove that steps (3) and (4) preserve path feasibility beyond the description given; an expansion states and proves each as its own result.

Lower bound. The source takes it from Lin and Barceló for concatenation with transducers. An expansion must check that the transducers of that reduction read exactly one letter per transition, as the FTs of the [fragments](fragments-of-sl-with-one-way-transducers.md) do, since Lin and Barceló's transducers may also consume the empty word, as their multi-track transducers do, and that the reduction for straight-line constraints gives path feasibility of programs.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 4.2 (sreplaceAll), Section 5.2, Theorem 5.6 and the four-step procedure after it, with Example 5.7.
