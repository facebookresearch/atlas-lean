# Flattening turns a shallow rewrite system into a flat one

Replacing non-constant ground proper subterms of the rules by new constants, first in the left-hand sides and then in the right-hand sides, turns a finite shallow term rewriting system into a flat one after finitely many steps.

Let $R$ be a finite [shallow term rewriting system](shallow-term-rewriting-system.md) over a finite signature. Apply to $R$ step a) of [Replacing a non-constant ground proper subterm of left-hand sides by a new constant preserves termination](replacing-ground-subterms-of-left-hand-sides.md), each time with a new constant, as long as some left-hand side has a proper subterm that is ground and not a constant; then apply step b) of [Replacing a non-constant ground proper subterm of right-hand sides by a new constant preserves termination](replacing-ground-subterms-of-right-hand-sides.md), each time with a new constant, as long as some right-hand side has such a proper subterm. Every step, a) or b), decreases the total number of positions at depth greater than $1$ in the left-hand and right-hand sides of the rules, positions and depth being as on [Shallow term rewriting system](shallow-term-rewriting-system.md), so both phases stop after finitely many steps, and they end with a [flat term rewriting system](flat-term-rewriting-system.md) (Barguñó, Godoy, Huntingford and Tiwari, Section 3, pp. 5–6).

## Remarks

The source states: "In the case where $R$ is left-shallow, we will also assume that $R$ is, indeed, left-flat. If this was not the case, we proceed by applying several times the following transformation step a), until $R$ is left-flat." (p. 5), "We will also assume that all rules in $R$ are right-flat. If this was not the case, as before we proceed by applying several times the following transformation step b), until the obtained TRS is right-flat." (p. 6), and "Every step (a or b) decreases the total sum of the number of positions at depth more than one in all the left-hand and right-hand sides of $R$." (p. 6).

The source's claims beyond the statement above. "Moreover, also at every step, the total size of the TRS increases by at most the size of two constants. Hence, this process terminates in linear time and the size of the resulting flat TRS is within a constant factor of the size of the original shallow TRS." (p. 6).

## Depends on

- [Shallow term rewriting system](shallow-term-rewriting-system.md)
- [Flat term rewriting system](flat-term-rewriting-system.md)
- [Replacing a non-constant ground proper subterm of left-hand sides by a new constant preserves termination](replacing-ground-subterms-of-left-hand-sides.md)
- [Replacing a non-constant ground proper subterm of right-hand sides by a new constant preserves termination](replacing-ground-subterms-of-right-hand-sides.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 3, pp. 5–6 (steps a) and b), and the paragraph after step b) on the decrease, the running time and the size of the result).
