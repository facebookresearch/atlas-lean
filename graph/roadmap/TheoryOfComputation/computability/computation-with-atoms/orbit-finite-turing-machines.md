# Turing machines over orbit-finite alphabets

A Turing machine with atoms reads finite words, but its alphabet and control states need only be finite up to renaming atoms. A step may compare equality without ever assigning natural-number codes to the atoms.

Fix a countably infinite set of equality atoms. The states $Q$, initial and accepting subsets, input alphabet $A$, work alphabet $B\supseteq A$ with a blank, and transition relation are legal orbit-finite sets with atoms. Legal means hereditarily finitely supported. Orbit-finiteness allows finitely many orbits under permutations fixing a common finite support pointwise; it need not mean finite cardinality. A transition is a tuple in

$$
Q\times B\times Q\times B\times\{-1,0,1\}.
$$

The head reads and writes one symbol and moves on an ordinary tape, not a tape indexed by atoms. A word is recognized if some finite run reaches an accepting state. A deterministic machine has a single initial state and a transition relation that is a partial function of the current state and scanned symbol. A machine may have a fixed finite support: only permutations fixing that support must preserve its behavior. Input length counts letters, not bits in an external encoding of the letters. For example, a machine with support $\{c\}$ can recognize precisely the words whose letters are pairwise distinct and different from the named atom $c$: remember the first unread atom, erase it, scan for a repetition, and repeat.

## Depends on

- [Nominal set](../../../ComputerScience/programming-language-semantics/nominal-sets/nominal-set.md)
- [Orbit Finite](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)
- [Nondeterministic nominal automaton](../../undecidable-problems/automata-over-data-and-structures/nominal-automata/nominal-automata-and-residual-nominal-automata.md)

## Proof depends on

None.

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, [Turing Machines with Atoms](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics13.pdf), LICS 2013, §II, “Turing machines,” Example II.1 and the resource conventions at the end of §II.
