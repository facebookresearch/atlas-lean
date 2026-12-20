# Removing concatenation from extended straight-line constraints

Let $\Phi$ be an extended straight-line constraint of class $\mathrm{SL}_e$. A nondeterministic exponential-time transformation produces branches $\Psi\in\mathrm{SL}_r^e$. Then $\Phi$ is satisfiable if and only if at least one branch $\Psi$ is satisfiable. Each branch has explicit size at most exponential in a polynomial in $|\Phi|$.

Use the regular-constraint normalization and the concatenation-removal construction for the string part. It represents each original word by an ordered list of copies. Replace lengths, letter counts, and character terms by their translations on these copies, adding the position offset tests. A valid position determines a unique nonempty copy and its local index; conversely the in-copy guard and offset recover an original valid position carrying the same letter. This preserves the position conditions even for terms in negations or unused disjuncts. Guess the disjuncts from splitting the string constraints and the copies for the character terms. The string part of the selected branch then has no concatenation assignments. A solution of the original formula extends to a solution of some branch; a solution of a branch gives an original solution by reassembling the copies, retaining the values of the original integer variables.

## Depends on

- [Straight-line constraints extended with integer and character tests](extended-straight-line-string-constraints.md)

## Proof depends on

- [Straight-line transducer constraints are EXPSPACE-complete](../straight-line-transducer-constraints-are-expspace-complete.md) (the normalization, copy construction, and selection of disjuncts in its expansion, not the lower bound).
- [Translating length and character tests to word copies](translate-length-and-character-tests-to-copies.md)

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §4.2.1 Steps 1–3 and Lemmas 7–9 (string part), §5.1.1 (extended translation and reassembly), and the opening paragraph of §5.1.3 (time and output size).
