# Alternation-trading proof

An **alternation-trading proof**, or **refutation**, is a derivation that starts and ends with no quantifiers and strictly decreases the final time exponent from the first line to the last. Speedups introduce quantifiers to save time; slowdowns remove them at a cost governed by a real parameter $c$.

In the application to SAT, $c > 1$ and the hypothesis is $\mathrm{SAT} \in \mathrm{DTS}(n^c)$, where $\mathrm{DTS}(n^t)$ denotes deterministic time $n^{t+o(1)}$ and space $n^{o(1)}$ on inputs of length $n$. The definition is syntactic: it acts on exponents, not on languages, and makes sense for every real $c$. Only the slowdown rule uses $c$.

A **line** consists of a finite list of blocks $[(a_1,b_2),\ldots,(a_k,b_{k+1})]$ in order from outermost to innermost, and a time exponent $t$. All these exponents are nonnegative reals. The leading superscript is $b_1=1$. The line represents the notation

$$
{}^1(Q_1 n^{a_1})^{b_2}\cdots (Q_k n^{a_k})^{b_{k+1}}\,\mathrm{DTS}(n^t),
$$

where $Q_i$ is $\exists$ for odd $i$ and $\forall$ for even $i$. The number of alternations is $k$. For $k=0$ the line is simply ${}^1\mathrm{DTS}(n^t)$.

Write $(P;t)$ for a line with block list $P$ and time exponent $t$, and use $P \mathbin{+\!+} S$ for list concatenation. A **step** is one of the following replacements of a line by another line:

- **R0, initial speedup.** From $([];t)$, choose $0<x\le t$ and pass to $([(x,\max\{x,1\}),(0,1)];t-x)$.
- **R1, speedup.** From $(P \mathbin{+\!+} [(a,b)];t)$, choose $0<x\le t$. Replace the last block by the two blocks $(\max\{x,a\},\max\{x,b\})$ and $(0,b)$ in that order, keeping $P$ and reducing the time exponent to $t-x$.
- **R2, slowdown.** From $(P \mathbin{+\!+} [(a,b)];t)$, drop the last block and pass to $(P;\max\{cd,ca,cb,ct\})$, where $d$ is the second exponent of the last block of $P$, or $1$ if $P$ is empty. As for every line, the new time exponent must be nonnegative.

R1 and R2 apply to either innermost quantifier, so these rules include their dual forms. A **derivation** is a finite list of lines in which each consecutive pair is a step for the same $c$, and every line strictly between the first and last has at least one block. The empty list and every singleton are derivations.

A derivation is a **refutation** exactly when it has first line $([];a)$ and last line $([];b)$ with $b<a$. Neither the empty list nor a singleton is a refutation.

## Sources

- Sam Buss and Ryan Williams, *Limits on alternation-trading proofs for time-space lower bounds*, Computational Complexity, 2015, doi:10.1007/s00037-015-0104-9 (authors' revised journal manuscript, Section 2.1, rules R0 to R2 and Definition 2.1) (not read; unverified).
