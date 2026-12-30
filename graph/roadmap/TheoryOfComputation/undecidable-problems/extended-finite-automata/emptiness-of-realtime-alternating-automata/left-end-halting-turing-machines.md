# Turing machines that halt on returning to the left end

A Turing machine in this form works only to the right of a left-end symbol that it never erases, and it halts exactly when its head first comes back to that symbol.

**Definition.** Let $M$ be a [single-tape Turing machine](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md) with a finite set of states and a finite tape alphabet that contains, besides the blank, a *left-end symbol* $\triangleright$. Number the tape cells by integers, with cell $0$ under the head in the initial configuration and numbers increasing to the right. A step of $M$ either writes a symbol in the cell under the head or moves the head by one cell, never both. Started on the *empty tape* means started in the start state with $\triangleright$ in cell $0$ and blanks in all other cells. The machine $M$ is *left-end halting* if its run from the empty tape has the following properties:

1. the head never moves to the left of cell $0$, and $M$ never writes $\triangleright$ and never replaces it, so that cell $0$ holds $\triangleright$ throughout and no other cell does;
2. $M$ has one state $q_f$, its halting state, in which it has no transition, and the start state is not $q_f$; the run halts, if at all, in state $q_f$, and it enters $q_f$ at the step that brings the head back to cell $0$ for the first time, and at no other step.

A left-end halting machine *halts after exactly $n$ steps* if its run from the empty tape enters $q_f$ at step $n$.

## Depends on

- [Halting of a single-tape machine](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering and pages of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): the proof of Theorem 2.1, p. 22:4 (the semi-infinite tape with cells numbered from $0$, the start symbol in cell $0$ that is never overwritten, and the final step as the first return of the head to cell $0$, in a unique halting state $q_f$). The source makes these assumptions on a deterministic machine without naming the form; the name, and the start of the head on cell $0$, are chosen here.
