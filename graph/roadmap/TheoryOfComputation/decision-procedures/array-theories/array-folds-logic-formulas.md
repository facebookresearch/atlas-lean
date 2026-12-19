# Array folds logic formulas and satisfiability

*Array folds logic* (AFL) extends quantifier-free linear integer arithmetic and the quantifier-free theory of integer arrays with [array fold programs](array-fold-programs.md). It has sorts for arrays, integers and Booleans, and, for every $m\ge1$, sorts for integer vectors of length $m$ and for fold programs acting on such vectors.

Following Table 1 of the source, an array term is an array variable or a single write $a\{i\leftarrow x\}$, where $i$ and $x$ are integer terms. Because the write rule starts from an array variable rather than an array term, writes are not nested; reads $a[i]$, lengths $|a|$ and fold operands likewise refer to array variables. An integer term is an integer constant, an integer variable, a sum, a read or an array length. Boolean terms are array equalities, equalities and strict inequalities between integer terms, Boolean combinations, and equalities of integer vectors. A vector term is an explicit vector of integer terms or a fold $\mathsf{fold}\ a\ v\ f$, where $v$ is itself a vector term and $f$ is a fold program. Subtraction, non-strict inequalities and similar operators are abbreviations in the underlying arithmetic.

An interpretation maps every integer variable to an integer and every array variable to a finite integer sequence. It evaluates arithmetic, reads, writes, lengths and array equality using the standard quantifier-free array semantics to which the source refers, and evaluates a fold term by the operational semantics of its fold program. Array equalities partition the array variables into equivalence classes, and the remaining constraints are interpreted over one representative of each class. Every free variable is implicitly existentially quantified. An AFL formula is *satisfiable* when some interpretation makes it true.

The source does not say what a read or write does at an index outside $0\le i<|a|$. The choice changes satisfiability: $|a|=0\wedge a[0]=5$ is satisfiable if such a read is unconstrained and unsatisfiable if it returns $0$, while $|a|=0\wedge|b|=1\wedge b=a\{0\leftarrow1\}$ is satisfiable exactly when a write at the end extends the array. This page fixes no convention for either case. A fold checks its index before reading its current element, but reads in the surrounding formula or in an outer term used by a guard, and writes that constrain arrays, remain subject to this boundary gap.

## Expansion

This node covers the source's AFL grammar, interpretations and satisfiability semantics, following Sections 2.1 and 2.2 and Tables 1 and 2. It is held back until a settled source fixes out-of-bounds reads and writes together with read-over-write behavior for finite integer sequences. A good expansion cites that semantics and resolves whether write terms can occur in array equalities, since Table 1 writes equality as $a=b$ while separately introducing write terms. It also gives a source-backed account of how Lemma 2's fixed bound on folds per array is counted across array-variable equivalence classes from Section 2.2 and across arrays related by writes before adding the fixed-bound NP-completeness result.

## Depends on

- [Array fold programs](array-fold-programs.md)

## Sources

- P. Daca, T. A. Henzinger and A. Kupriyanov, "Array Folds Logic", in *Computer Aided Verification (CAV 2016)*, Lecture Notes in Computer Science, Springer, 2016, pp. 230–248, doi:[10.1007/978-3-319-41540-6_13](https://doi.org/10.1007/978-3-319-41540-6_13); arXiv:1603.06850v3, Section 2.1 and Table 1 (the sorts and grammar), and Section 2.2 and Table 2 (interpretations, implicit existential quantification, array equality classes and fold evaluation).
