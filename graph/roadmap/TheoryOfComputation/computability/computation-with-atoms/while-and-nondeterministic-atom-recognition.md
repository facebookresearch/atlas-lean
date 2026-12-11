# While recognizers and nondeterministic atom machines accept the same languages

Let $A$ be a legal orbit-finite alphabet over a countably infinite set of equality atoms, and let $L\subseteq A^*$ be a finitely supported language of finite words. There is a while program with atoms recognizing $L$ if and only if there is a nondeterministic Turing machine with atoms recognizing $L$. Recognition compares the sets of accepted words, not the running times of the two models.

The two directions use different simulations. From a while recognizer, the authors pass first to recognition of the encoded language and then use the coding theorem to obtain an atom machine. The first step requires the word-input and acceptance convention: the atom-free evaluator takes a represented **valuation**, not a list of letter codes as such. In the reverse direction the authors pass through $N\lambda$: first recognize $L$ in the functional language, then interpret it in the while language.

## Depends on

- [Turing machines over orbit-finite alphabets](orbit-finite-turing-machines.md)
- [While programs over equality atoms](while-programs-over-equality-atoms.md)
- [From encoded words to while-program valuations](encoded-words-as-while-program-inputs.md)

## Proof depends on

- [Bit-string representations of orbit-finite sets with atoms](bit-string-representations-of-orbit-finite-sets.md)
- [From encoded words to while-program valuations](encoded-words-as-while-program-inputs.md)
- [Evaluating while programs with atoms on finite representations](evaluating-while-programs-on-representations.md)
- [Nondeterministic recognition of encoded atom words](nondeterministic-recognition-of-encoded-atom-words.md)
- [The functional route from atom machines to while programs](functional-route-from-atom-machines-to-while-programs.md)

## Sources

- Mikołaj Bojańczyk, Bartek Klin, Sławomir Lasota and Szymon Toruńczyk, [Turing Machines with Atoms](https://www.cs.ox.ac.uk/people/bartek.klin/papers/lics13.pdf), LICS 2013, §IV-B, Theorems IV.1–IV.2, in particular conditions (2) and (4); the authors’ [extended version](https://rp2015.mimuw.edu.pl/PAPERS/lics13.pdf), Appendix B-B, directions (4) to (1) and (2) to (3) to (4).
- Mikołaj Bojańczyk and Szymon Toruńczyk, [Imperative Programming in Sets with Atoms](https://doi.org/10.4230/LIPIcs.FSTTCS.2012.4), FSTTCS 2012, §2.1, Theorem 5.
