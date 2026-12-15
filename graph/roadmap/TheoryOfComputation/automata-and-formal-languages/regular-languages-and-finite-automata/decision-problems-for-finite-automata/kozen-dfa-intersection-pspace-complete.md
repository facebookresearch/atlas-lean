# Kozen: intersection nonemptiness for finite automata is PSPACE-complete

Deciding whether finitely many given deterministic finite automata accept a common word is complete for polynomial space.

**Theorem (Kozen, 1977).** The *DFA intersection nonemptiness problem* asks, given deterministic finite automata $\mathcal{A}_1, \dots, \mathcal{A}_k$ over a common finite alphabet $\Sigma$ (with $k$ part of the input), whether $L(\mathcal{A}_1) \cap \cdots \cap L(\mathcal{A}_k) \ne \emptyset$. This problem is PSPACE-complete under polynomial-time many-one reductions.

## Expansion

Membership in PSPACE: guess a common word letter by letter while storing only the current tuple of states (polynomial space), and use Savitch's theorem to remove nondeterminism; the length of a shortest witness is at most the product of the numbers of states. Hardness: encode the computation of a polynomial-space Turing machine on input $x$ with space bound $p(|x|)$ as a word listing successive configurations; for each tape cell position $i$, one DFA checks that the $i$-th symbols of consecutive configurations are consistent with the transition function, and further DFAs check the initial and accepting configurations. All checks are local and need automata of polynomial size.

Key unstated prerequisites needed before this node is ready for formalization:

- Savitch's theorem $\mathrm{NPSPACE} = \mathrm{PSPACE}$
- Encoding space-bounded Turing machine computations as words
- Product constructions for intersections of DFAs

## Depends on

- [Universality of nondeterministic finite automata is PSPACE-complete](universality-of-finite-automata-is-pspace-complete.md)
- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Universality of nondeterministic finite automata is PSPACE-complete](universality-of-finite-automata-is-pspace-complete.md)
- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- D. Kozen, "Lower bounds for natural proof systems", in *18th Annual Symposium on Foundations of Computer Science* (FOCS 1977), IEEE, 254–266, [https://doi.org/10.1109/SFCS.1977.16](https://doi.org/10.1109/SFCS.1977.16) (PSPACE-completeness of finite automata intersection).
