# Checking equality of successive counter lists without guessing

Let $\mathbb A$ be a countably infinite set of atoms with equality only. Use three distinct tags $X,D,E$ fixed by permutations of the atoms. A word over $\{X,D,E\}\times\mathbb A$ with tag sequence $X^m D X^n E$, where $m,n\ge 0$, gives two lists $L,L'$ of the atoms at the $X$ positions, in order. Ignore the atoms at $D$ and $E$.

Fix one of the following updates:

- **Keep:** $L'=L$.
- **Push:** $L'$ is obtained by putting one atom not in $L$ at the front of $L$.
- **Pop:** $L$ is nonempty and $L'$ is obtained by deleting its first entry.

For each update there is a nondeterministic non-guessing nominal automaton accepting exactly the words of this form in which either list has a repeated entry or the prescribed update fails. It reads from left to right with finite control and at most two stored atoms, initially none. Each stored atom is retained from the preceding state or taken from the current input. Distinctness is required within each list, not across the two lists.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Equality atoms](../../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/without-guessing/equality-atoms.md)
- [Least finite support of an element](../../../../ComputerScience/programming-language-semantics/nominal-sets/supp.md)

## Proof depends on

- [Nondeterministic automata on words](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)
- [Exists fin Perm fixing of inj On](../../../../ComputerScience/programming-language-semantics/nominal-sets/exists-fin-perm-fixing-of-inj-on.md): extending a matching of two tuples of distinct atoms.
- [Membership in the least support](../../../../ComputerScience/programming-language-semantics/nominal-sets/mem-supp-iff.md)

## Sources

The list checker is derived here from the linked definitions of equality atoms and nominal automata.
