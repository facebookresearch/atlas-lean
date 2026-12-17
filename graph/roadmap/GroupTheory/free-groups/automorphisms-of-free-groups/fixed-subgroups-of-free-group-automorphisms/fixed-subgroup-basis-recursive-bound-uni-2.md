# Negation of Kourovka Problem 14.23 in its rank-uniform form, as a statement

There is no computable function $f : \mathbb{N} \to \mathbb{N}$ such that for every $n$ and every
automorphism $\alpha$ of the free group $F_n$ on $x_0, \dots, x_{n-1}$, the fixed subgroup
$\mathrm{Fix}(\alpha)$ has a finite free basis all of whose elements have reduced word length at
most $f(\|\alpha\|)$, where $\|\alpha\|$ is the maximum of the reduced word lengths of
$\alpha(x_0), \dots, \alpha(x_{n-1})$ (and $0$ when $n = 0$).

Kharlampovich (Theorem 1) proves more: for every $r \ge 3$ there is an automorphism $\alpha_r$
of the free group of rank $2r - 1$ with $\|\alpha_r\| = 3$ such that every generating set of
$\mathrm{Fix}(\alpha_r)$ contains an element of length at least $r$, so no function at all,
computable or not, works for all ranks; the Kourovka Notebook (21st issue, arXiv:1401.0300v49) records this answer.

## Sources

- E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 14.23 (O. V. Bogopolski); O. Kharlampovich, Two observations on Problems 14.23 and 17.32 of the Kourovka Notebook, preprint (2026), Proposition 2 (each rank); O. Kharlampovich, A counterexample to the rank-uniform form of Kourovka Notebook Problem 14.23, preprint (2026), Theorem 1, the Kourovka Notebook (21st issue, arXiv:1401.0300v49) marks 14.23 solved: "No, this is not true if the function is required to work simultaneously for all ranks (…), but this is true for each given rank (…)", https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/08/kourovka_14_23_uniform_counterexample.pdf.
