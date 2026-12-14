# Multiplicative complexity of rational functions (Ostrowski measure)

Let $K$ be a field and let $x_1, \dots, x_n$ be indeterminates. A *computation* in the field $K(x_1, \dots, x_n)$ of rational functions is a finite sequence $w_1, \dots, w_m$ of its elements, each of which is an input (a constant of $K$ or an indeterminate), a scalar multiple $\lambda w_j$ ($\lambda \in K$) of an earlier element, or $w_j \mathbin{\mathrm{op}} w_l$ for earlier elements $w_j, w_l$ and $\mathrm{op} \in \{+, -, \cdot, /\}$, with division only by a nonzero element. It *computes* a finite set $F \subseteq K(x_1, \dots, x_n)$ if every element of $F$ occurs in the sequence. Under the *Ostrowski measure* a step costs $0$ if it is an input, an element occurring earlier, a sum, a difference or a scalar multiple of earlier elements, and $1$ otherwise; the cost of a computation is the sum of the costs of its steps. The *multiplicative complexity* $C^*_/(F)$ is the least cost of a computation of $F$, and $C^*(F)$ is the least cost of a computation of $F$ that uses no division.

## Depends on

None.

## Sources

- M. Bläser, "Fast matrix multiplication", *Theory of Computing Library, Graduate Surveys* 5 (2013), 1–60, doi:[10.4086/toc.gs.2013.005](https://doi.org/10.4086/toc.gs.2013.005), <https://theoryofcomputing.org/articles/gs005/gs005.pdf>: Section 2, Definitions 2.2 (the computation structure induced by operations with costs), 2.4 (computations, what they compute and their cost) and 2.5 (complexity), Example 2.7 (the Ostrowski measure on $K(X_1, \dots, X_n)$, with $C^*_/$ and, without divisions, $C^*$), and footnote 2 ("We start with the constants from $K$ and the indeterminates").
