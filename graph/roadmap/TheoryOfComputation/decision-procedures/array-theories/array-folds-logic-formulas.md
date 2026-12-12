# Array folds logic formulas and satisfiability

*Array folds logic* (AFL) extends quantifier-free linear integer arithmetic and the quantifier-free theory of integer arrays with [array fold programs](array-fold-programs.md). It has sorts for arrays, integers and Booleans, and, for every $m\ge1$, sorts for integer vectors of length $m$ and for fold programs acting on such vectors.

An array term is an array variable or a write $a\{i\leftarrow x\}$. An integer term is an integer constant, an integer variable, a sum, a read $a[i]$, or an array length $|a|$. Boolean terms are array equalities, equalities and strict inequalities between integer terms, Boolean combinations, and equalities of integer vectors. A vector term is an explicit vector of integer terms or the vector returned by running a fold program over an array from an initial vector. Subtraction, non-strict inequalities and similar operators are abbreviations in the underlying arithmetic.

An interpretation maps every integer variable to an integer and every array variable to a [finite integer array with total reads and fixed-length writes](finite-integer-arrays-with-total-reads.md). It evaluates arithmetic, reads, writes, lengths and array equality with those semantics, and evaluates a fold term by the operational semantics of its fold program. Every free variable is implicitly existentially quantified. An AFL formula is *satisfiable* when some interpretation makes it true.

The total read convention matters only for array terms outside folds: a fold checks $0\le i<|a|$ before it reads $a[i]$. A write never changes $|a|$.

## Depends on

- [Finite integer arrays with total reads and fixed-length writes](finite-integer-arrays-with-total-reads.md)
- [Array fold programs](array-fold-programs.md)

## Sources

- P. Daca, T. A. Henzinger and A. Kupriyanov, "Array Folds Logic", in *Computer Aided Verification (CAV 2016)*, Lecture Notes in Computer Science, Springer, 2016, pp. 230–248, doi:[10.1007/978-3-319-41540-6_13](https://doi.org/10.1007/978-3-319-41540-6_13); arXiv:1603.06850v3, Section 2.1 and Table 1 (the sorts and grammar), and Section 2.2 and Table 2 (interpretations, implicit existential quantification and evaluation).
- SMT-LIB, [`ArraysEx`](https://smt-lib.org/theories-ArraysEx.shtml), version 2.7, release 2024-07-21: the total `select` and `store` semantics used by the finite-array convention linked above.
