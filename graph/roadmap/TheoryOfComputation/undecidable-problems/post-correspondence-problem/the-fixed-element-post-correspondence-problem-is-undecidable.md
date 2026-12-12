# The fixed element Post correspondence problem is undecidable

No algorithm decides whether some product of pairs of words, chosen from a given finite set, reduces to the single letter $\star$ in both components when the other letters cancel as in a free group.

Let $\Gamma = \{a, b, a^{-1}, b^{-1}, \Delta, \Delta^{-1}, \star\}$. A word over $\Gamma$ is reduced by cancelling adjacent occurrences of a letter and its inverse, as in the free group on $a$, $b$ and $\Delta$; the letter $\star$ has no inverse in $\Gamma$ and is never cancelled. An instance of the *fixed element Post correspondence problem* (FEPCP) is a finite set $P = \{(u_1, v_1), \dots, (u_n, v_n)\}$ of pairs of words over $\Gamma$. It has a solution when some finite sequence of indices $s_1, \dots, s_k$ satisfies

$$
u_{s_1} u_{s_2} \cdots u_{s_k} = v_{s_1} v_{s_2} \cdots v_{s_k} = \star ,
$$

where both sides are compared after reduction.

**Theorem (Bell and Potapov).** No algorithm decides whether a given instance of the fixed element Post correspondence problem has a solution (Theorem 1 of the source). This holds already for instances of $14$ pairs.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable for Claus instances of size 7](pcp-is-undecidable-for-claus-instances-of-size-7.md)

## Sources

- P. C. Bell and I. Potapov, "Periodic and infinite traces in matrix semigroups", in *SOFSEM 2008: Theory and Practice of Computer Science*, Lecture Notes in Computer Science 4910, Springer, 2008, pp. 148–161, doi:[10.1007/978-3-540-77566-9_13](https://doi.org/10.1007/978-3-540-77566-9_13); read in the author copy <https://www.csc.liv.ac.uk/~igor/papers/sofsem2008.pdf>: Section 3, Problem 1 and Theorem 1 with its proof.
