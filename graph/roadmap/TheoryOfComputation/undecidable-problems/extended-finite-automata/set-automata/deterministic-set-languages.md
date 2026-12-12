# Languages accepted by deterministic set automata

A language $L\subseteq\Sigma^*$ over a finite alphabet $\Sigma$ belongs to $\mathsf{DSA}$ if some deterministic set automaton over $\Sigma$ accepts precisely the words of $L$. Its finite control can append words to a work tape or use the tape word to insert, remove or test an element of a set. It must consume the input and its right endmarker and reach an accepting state.

In the definition of Kutrib, Malcher and Wendlandt, the transition table is a partial function of the state and the label. If an $\varepsilon$-move is defined at a state, **no** consuming transition is defined there, on an input letter or on the right endmarker. The work alphabet and the finite control of the witnessing machine are not prescribed by $L$.

## Depends on

- [Set automata](set-automata.md)

## Proof depends on

None.

## Sources

- M. Kutrib, A. Malcher and M. Wendlandt, “Deterministic set automata”, *Developments in Language Theory*, LNCS 8633 (2014), 303–314; [authors’ report 1402, Definition 1 and the ensuing definition of the accepted language](https://www.informatik.uni-giessen.de/reports/Report1402.pdf).
- M. Kutrib, A. Malcher and M. Wendlandt, [“Set automata”](https://doi.org/10.1142/S0129054116400062), *International Journal of Foundations of Computer Science* 27(2) (2016), 187–214.
