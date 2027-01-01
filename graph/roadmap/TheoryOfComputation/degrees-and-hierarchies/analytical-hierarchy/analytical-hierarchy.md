# Analytical hierarchy

The analytical hierarchy classifies sets of natural numbers by the function quantifiers in their definitions.
For $n\in\mathbb N$, the two classes at level $n$ are [$\Sigma^1_n$](is-analytical-sigma.md) and [$\Pi^1_n$](is-analytical-pi.md).
They [coincide at level zero](is-analytical-sigma-zero-iff-pi.md).
For reductions by total computable injections, see [$\Sigma^1_n$-hardness](is-analytical-sigma-hard.md),
[$\Pi^1_n$-hardness](is-analytical-pi-hard.md), [$\Sigma^1_n$-completeness](is-analytical-sigma-complete.md)
and [$\Pi^1_n$-completeness](is-analytical-pi-complete.md).

**Truth of a predicate form.** Let $m,k\in\mathbb N$. Evaluate a [prenex oracle formula](analytical-formula.md)
on a tuple of $m$ functions $\mathbb N\to\mathbb N$ and a tuple of $k$ natural numbers. Either tuple may be empty.

- An atom holds exactly when its [oracle matrix](oracle-matrix.md) on these tuples returns the atom's accepting bit.
- A number quantifier requires the inner formula to hold for some ($\exists$) or every ($\forall$) natural number
  prepended to the number tuple, leaving the functions fixed.
- A function quantifier works the same way, prepending a function $\mathbb N\to\mathbb N$ to the function tuple
  and leaving the numbers fixed.

Thus with no free functions and $l$ free numbers, the predicate form defines the set of tuples in $\mathbb N^l$
on which it holds. A set is called *analytical* if it is computable or given by such a form.
Sets of tuples, and sets of finite objects such as automata, are identified with sets of naturals through computable codings.

## Remarks

The source's claims beyond the statement above.

For each $n \ge 1$: $\Sigma^1_n \cup \Pi^1_n \subseteq \Sigma^1_{n+1} \cap \Pi^1_{n+1}$, a set is in $\Sigma^1_n$ iff its
complement is in $\Pi^1_n$, and both $\Sigma^1_n \setminus \Pi^1_n$ and $\Pi^1_n \setminus \Sigma^1_n$ are nonempty.
Adjacent quantifiers of the same kind and type merge, a number quantifier can be replaced by a function quantifier of the
same kind, and $\exists^0 \forall^1$ can be swapped to $\forall^1 \exists^0$ (dually $\forall^0 \exists^1$ to
$\exists^1 \forall^0$). Every arithmetical set, in particular every recursively enumerable set, lies in
$\Delta^1_1 = \Sigma^1_1 \cap \Pi^1_1$, so a $\Sigma^1_1$-hard or $\Pi^1_1$-hard set is not arithmetical and a fortiori
undecidable. A typical $\Sigma^1_1$-complete set (Harel) is the set of nondeterministic Turing machines that, started on the
blank tape, have an infinite computation entering the initial state infinitely often.

## Sources

- O. Finkel, "Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language", *International Journal of Foundations of Computer Science* 23(7):1481–1497, 2012, doi:[10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606). Numbering of arXiv:1107.5886v1: Definitions 2.2–2.5, Proposition 2.6, Theorems 2.7 and 2.8, the definitions of 1-reduction and completeness in Section 2, and Theorem 2.10 (Harel) (not read; unverified).
