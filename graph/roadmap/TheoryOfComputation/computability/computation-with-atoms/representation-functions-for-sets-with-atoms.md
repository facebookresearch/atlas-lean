# Representation functions for sets with atoms

As in the source, every set with atoms here is legal, that is, hereditarily finitely supported (see [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)). Take equality atoms and identify them with the natural numbers, so that a finite permutation of atoms, one that fixes all but finitely many atoms, is written as a finite list of pairs $a_1\mapsto b_1,\dots,a_k\mapsto b_k$ and hence as a bit string. A *representation function* of a set $X$ with atoms means an injective map $\mathrm{encode}:X\to\{0,1\}^*$ for which there is an algorithm that, given $\mathrm{encode}(x)$ for some $x\in X$ and a finite permutation $\pi$ of atoms, outputs $\mathrm{encode}(\pi(x))$ if $\pi(x)\in X$ and reports an error otherwise.

If $\mathrm{encode}$ is a representation function of an alphabet $A$, a word $a_1\cdots a_n\in A^*$ is represented by the string $\mathrm{encode}(a_1)\#\mathrm{encode}(a_2)\#\cdots\mathrm{encode}(a_n)\#$ over $\{0,1,\#\}$, in which the code of each letter is followed by $\#$, and the empty word by the empty string; this writes the source's list of letter codes as one string. For a language $L\subseteq A^*$, $\mathrm{encode}(L)$ is the set of representations of the words of $L$, a set of strings without atoms.

For a finitely supported language $L$ over a legal orbit-finite alphabet with equality atoms, [coding equivalence for nondeterministic Turing machines with atoms](coding-equivalence-for-nondeterministic-atom-machines.md) relates recognition of $L$ with atoms to recognition of $\mathrm{encode}(L)$ without them.

## Depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)

## Proof depends on

None.

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, *Turing Machines with Atoms*, LICS 2013, authors' extended version with appendices, https://rp2015.mimuw.edu.pl/PAPERS/lics13.pdf (§II for legal sets with atoms; §IV.A and §IV.B for representation functions and encodings of words).
