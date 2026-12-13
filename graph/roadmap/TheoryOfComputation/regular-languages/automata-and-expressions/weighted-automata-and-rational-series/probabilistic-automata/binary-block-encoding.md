# The two-letter block encoding in Bell’s reduction

Bell’s Diophantine construction reads the letter with matrix $Y_0$ exactly once, before it reads the variable letters with matrices $Y_1,\ldots,Y_t$. Absorb that first step into the initial distribution: if $u^{\mathsf T}$ was the initial row, use $\pi^{\mathsf T}=u^{\mathsf T}Y_0$. The binary encoding receives this row, the final indicator $v$, and **only** the remaining matrices, relabeled $A_i=Y_{i+1}$ for $0\le i<t$.

The proof obligation is to track the two-letter simulation of those $t$ matrices. The letter $y$ uses a block diagonal matrix with blocks $A_0,\ldots,A_{t-1}$; $z$ cyclically shifts the blocks. The initial row and final column are supported in the first block, where they equal $\pi^{\mathsf T}$ and $v$, respectively. The codeword $c_i=z^iyz^{t-i}$ selects block $i$ and returns to the first block. The input restriction is $c_0^*\cdots c_{t-1}^*$. Even when all repetitions are zero, the starting row includes $Y_0$: the empty binary word has acceptance probability $u^{\mathsf T}Y_0v$.

An expansion should account for acceptance probabilities on concatenated codewords and for polynomial ambiguity of the binary automaton. Pairwise commutation is not required of its two matrices.

## Depends on

- [Polynomial ambiguity of a probabilistic automaton](polynomial-ambiguity.md)
- [Bounded languages](../../../../np-completeness/strings-and-puzzles/grammars-and-regular-expressions/is-bounded.md)

## Proof depends on

- [A Diophantine zero as a non-strict cut-point](diophantine-cut-point-encoding.md)

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, §3.1, the replacement of the initial distribution after equation (12) and the cyclic block construction in “Binary alphabets and bounded languages,” pp. 20–22 of the [author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf).
