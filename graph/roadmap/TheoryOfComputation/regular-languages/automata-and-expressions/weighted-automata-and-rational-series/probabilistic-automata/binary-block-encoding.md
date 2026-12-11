# The two-letter block encoding in Bell’s reduction

The proof obligation is to simulate the letter matrices $Y_0,\ldots,Y_t$ of Bell’s cut-point construction using two letters $y,z$. The source assigns to $y$ the block diagonal matrix with diagonal blocks $Y_0,\ldots,Y_t$, and to $z$ a cyclic permutation of these blocks. It encodes letter $i$ by $z^i y z^{t+1-i}$; the initial and final vectors are supported in the first block.

An expansion should track the first block on concatenations of these codewords to recover the original acceptance probability. It must also account for the polynomial bound on accepting paths and for the bounded expression that restricts the binary words. The two binary matrices are not required to commute.

## Depends on

- [Polynomial ambiguity of a probabilistic automaton](polynomial-ambiguity.md)
- [Bounded and letter monotonic input languages](bounded-and-letter-monotonic-inputs.md)

## Proof depends on

- [A Diophantine zero as a non-strict cut-point](diophantine-cut-point-encoding.md)
- [The strict cut-point step in Bell’s reduction](strict-cut-point-construction.md)

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, §3.1, “Binary alphabets and bounded languages,” at the end of the proof of Theorem 1. [Author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf).
