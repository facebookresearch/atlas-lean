# Emptiness of a Turing machine’s accepted language is not recognizable

Let $E_{\mathrm{TM}}$ be the set of finite descriptions $\langle M\rangle$ of Turing machines for which $L(M)=\varnothing$. No Turing machine recognizes $E_{\mathrm{TM}}$: there is no algorithm that accepts exactly the descriptions of machines that accept no input word. Such a machine may reject or run forever on each input; the condition is not that it never halts.

## Proof idea

Given a machine $M$ and a word $w$, construct a machine that rejects every input other than $w$ and, on $w$, runs $M$ on $w$ and accepts if $M$ does. Its language is empty exactly when $M$ does not accept $w$. A recognizer for emptiness run on this effectively obtained description would therefore recognize nonacceptance.

## Depends on

- [Configurations of a one-tape Turing recognizer](configurations-of-a-turing-recognizer.md)

## Proof depends on

- [Nonacceptance by a Turing machine is not recognizable](nonacceptance-by-a-turing-machine.md)

## Sources

- F. Pfenning, [“Some Undecidable Problems”](https://www.cs.cmu.edu/~fp/courses/flac/lectures/lecture20.html), *Formal Languages, Automata, and Computation*, Lecture 20 (nonrecognizability of Turing-machine language emptiness).
- C. Pollett, [“Emptiness Testing for TMs”](https://www.cs.sjsu.edu/faculty/pollett/154.1.20s/Lec20200504.html), CS 154, May 4, 2020 (the mapping reduction).
- M. Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology, 2006, §5.1, proof of Theorem 5.2 (the effective construction), and §4.2, Corollary 4.23 (the source of nonrecognizability).
