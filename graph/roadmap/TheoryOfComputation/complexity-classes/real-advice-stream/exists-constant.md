# One real stores every word in an arbitrary advice family

For any sequence $a_0,a_1,\ldots$ of finite Boolean strings there is a single constant
$x\in[0,1]$ that recovers $a_n$ for every $n$ and every bound $m\ge |a_n|$. Reading costs at most
$4m(n+m+1)^2$ exact arithmetic operations and comparisons. The list loop and integer pairing
are separate from this arithmetic count; every address is below $(n+m+1)^2$.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 14.1, p. 255, and Remark 14.20, p. 263, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source encodes a circuit family's description in one real. The ragged advice encoding and this polynomial extraction bound are proved here. The real constant need not itself be computable.
