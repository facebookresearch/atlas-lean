# Finite integer arrays with total reads and fixed-length writes

A *finite integer array* is a pair $A=(n,a)$ consisting of a length $n\in\mathbb N$ and a total function $a:\mathbb Z\to\mathbb Z$. Its length is $|A|=n$, and its read at any integer index is $A[i]=a(i)$. Thus reads outside $0\le i<n$ are defined: their values are part of the total function, although a formula that does not constrain one leaves it arbitrary.

For $i,x\in\mathbb Z$, the write $A\{i\leftarrow x\}$ keeps the length $n$ and replaces the value of the total function at $i$ by $x$. Consequently, for every $j\in\mathbb Z$,

$$
|A\{i\leftarrow x\}|=|A|,
\qquad
A\{i\leftarrow x\}[j]=
\begin{cases}
x,&j=i,\\
A[j],&j\ne i.
\end{cases}
$$

Two such arrays are equal exactly when their lengths agree and all their reads agree. In particular, a write outside $0\le i<n$ does not extend the array: it changes the total value at $i$ and leaves the length fixed.

This is an explicit finite-length wrapper around SMT-LIB's total extensional arrays. The length component supplies the finite boundary used by an array fold, while `select` and `store` retain the SMT-LIB semantics at every integer index. This wrapper is the convention used by the adjacent array-folds-logic pages; it does not assert that the Array Folds Logic paper itself specified the previously unstated out-of-bounds cases.

## Depends on

- [Read-over-write reduction for the theory of arrays](../satisfiability-modulo-theories/read-over-write-reduction-for-the-theory-of.md)

## Sources

- SMT-LIB, [`ArraysEx`](https://smt-lib.org/theories-ArraysEx.shtml), version 2.7, release 2024-07-21: the `select` and `store` functions, the two read-over-write axioms, and extensionality for total functional arrays.
- P. Daca, T. A. Henzinger and A. Kupriyanov, "Array Folds Logic", in *Computer Aided Verification (CAV 2016)*, Lecture Notes in Computer Science, Springer, 2016, pp. 230–248, doi:[10.1007/978-3-319-41540-6_13](https://doi.org/10.1007/978-3-319-41540-6_13); arXiv:1603.06850v3, Section 2.2: array variables range over finite integer sequences, reads and writes use the standard quantifier-free theory of arrays, and a fold stops outside the finite length.
