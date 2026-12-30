# The problem ETR-INV

An instance $\Phi$ of ETR-INV consists of real variables $x_1, \dots, x_n$ and finitely many equations, each of one of the forms

$$
x = 1, \qquad x + y = z, \qquad x \cdot y = 1,
$$

where $x$, $y$ and $z$ are variables of $\Phi$, not necessarily distinct. A solution of $\Phi$ is a point $(x_1, \dots, x_n) \in [1/2, 2]^n$, that is, a choice of a real number in the closed interval $[1/2, 2]$ for each variable, that satisfies every equation of $\Phi$; the solutions form the set $S_\Phi \subseteq [1/2, 2]^n$. ETR-INV is the decision problem whose yes-instances are the instances with at least one solution.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:[10.1145/3486220](https://doi.org/10.1145/3486220) (not read; unverified), and in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868) (not read; unverified); read in the full version arXiv:1704.06969v4, whose numbering and pages are used: Definition 5 and the solution set $S_\Phi$, §3, p. 11; equations of the form $x + x = z$, with a repeated variable, occur in the reduction to ETR-INV on p. 14. <https://arxiv.org/abs/1704.06969v4>
