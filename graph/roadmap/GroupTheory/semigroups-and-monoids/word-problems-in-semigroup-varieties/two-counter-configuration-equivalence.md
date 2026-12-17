# Equivalence of two-counter machine configurations

A two-counter machine has a finite program on labels $0,1,\ldots,N$ with $N\ge 1$. A configuration $(i;m,n)$ specifies the current label and the two nonnegative integer counter values. Each command has a source label $i\in\{1,\ldots,N\}$, a destination label $j\in\{0,\ldots,N\}$, and a selected counter. It moves to label $j$ and either increments that counter, decrements it by one when positive, or tests that it is zero without changing it. The other counter is unchanged. Several commands may have the same source label, and no command has source label $0$. Two configurations are equivalent if there is a finite sequence from one to the other, possibly of length zero, in which each step is a permitted command execution or the reverse of one.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mark Sapir, "Minsky Machines and Algorithmic Problems", Fields of Logic and Computation II, LNCS 9300, Springer (2015), doi:10.1007/978-3-319-23534-9_17, arXiv:1504.07736v1, Sections 2.1–2.2, pp. 2–4.
