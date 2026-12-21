# Polynomial advice can be supplied by one exact real and an ordinary verifier

For any language in $\mathrm{P/poly}$ there are a polynomial advice budget $p$, one real constant
and a fixed polynomial-time bitstring algorithm $R$. On input $w$ of length $n$, reading the
row of $p(n)$ slots recovers an advice word for which $R$ gives the correct answer. The real
reader performs at most $4p(n)(n+p(n)+1)^2$ field operations and strict comparisons. The ordinary
verifier retains its own polynomial time bound; precision of real operations is not charged.

## Sources

- Arora and Barak, 8 January 2007 draft, Remark 14.20, p. 263, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text states that exact sign branching with a real constant permits polynomial-time simulation of $\mathrm{P/poly}$. This proves its advice simulation with a costed arithmetic reader and the library's polynomial-time verifier, not an identification of a hybrid model with a particular BSS tape machine.
