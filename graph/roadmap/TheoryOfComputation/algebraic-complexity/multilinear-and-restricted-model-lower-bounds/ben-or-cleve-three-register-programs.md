# Ben-Or–Cleve: formulas are computed with three registers

Ben-Or and Cleve showed that every arithmetic formula of depth d can be evaluated by a straight-line program with only three registers and at most 4 to the d instructions, so formulas and width-three algebraic branching programs are polynomially equivalent.

**Theorem (Ben-Or–Cleve, 1992).** Let $R$ be a commutative ring and $x_1, \ldots, x_n$ variables. A three-register straight-line program operates on registers $r_1, r_2, r_3$ holding elements of $R[x_1, \ldots, x_n]$ by a sequence of instructions of the forms $r_j \leftarrow r_j + r_i \cdot c$ and $r_j \leftarrow r_j - r_i \cdot c$ with $i \ne j$ and $c$ a variable or a constant of $R$. Then:

1. every polynomial computed by an arithmetic formula of depth $d$ over $R$ (gates $+$ and $\times$ of fan-in two, leaves variables or constants) is computed by a three-register straight-line program with at most $4^{d}$ instructions, in the sense that some register ends with the value of the formula added to its initial content;
2. consequently a family of polynomials has polynomial-size formulas if and only if it is computed by polynomial-length three-register straight-line programs (equivalently, by polynomial-size algebraic branching programs of width three).

## Expansion

By induction on depth, construct for each formula $f$ of depth $d$ a program $P_f$ that adds $f \cdot r_i$ to $r_j$ for prescribed $i \ne j$, using the third register as scratch and returning it to its initial value. Addition $f = g + h$ concatenates $P_g$ and $P_h$. Multiplication $f = g \cdot h$ uses the commutator-style sequence: add $g \cdot r_i$ to $r_k$, add $h \cdot r_k$ to $r_j$, subtract $g \cdot r_i$ from $r_k$, subtract $h \cdot r_k$ from $r_j$; the net effect adds $g h \cdot r_i$ to $r_j$. Each level multiplies the length by at most $4$. For part 2, Brent's depth reduction gives depth $O(\log s)$ for formulas of size $s$ over commutative rings, so the program length is polynomial in $s$; conversely, a product of $L$ matrices of size $3 \times 3$ is computed by a formula of size polynomial in $L$ by divide and conquer.

Key unstated prerequisites needed before this node is ready for formalization:

- Arithmetic formulas, their depth, and Brent's depth reduction for formulas.
- Register (straight-line) programs and their correspondence with constant-width algebraic branching programs.
- The commutator construction for multiplication with a scratch register.

## Depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)

## Proof depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)

## Sources

- M. Ben-Or and R. Cleve, "Computing algebraic formulas using a constant number of registers", SIAM Journal on Computing 21(1) (1992), 54–58, [doi:10.1137/0221006](https://doi.org/10.1137/0221006) (main theorem).
