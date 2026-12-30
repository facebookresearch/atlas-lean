# Phase access and timing on the restricted word RAM

A hinted product instance of size $n\ge 1$ supplies $k$ blocks of words, one
per phase, with $k=3$ or $k=4$. The first block starts with the dimensions.
Write $\ell_s$ for the length of block $s$ and $d_s=\sum_{h=1}^{s-1}\ell_h$
for its starting address.

Before the first load every cell contains zero. Just before phase $s$, the
machine loads block $s$ into the $\ell_s$ consecutive cells starting at
$d_s$. These words overwrite any earlier contents. All other cells retain
their values, including any changes made by earlier programs.
No later block is available yet. Each phase starts its own fixed program and
must halt by accepting. The final memory must contain the prescribed output
in consecutive cells starting at $\sum_{s=1}^k\ell_s$.

For real exponents $a_2,\ldots,a_k$, a tuple of programs meets the phase bounds
if there are $b,p\in\mathbb N$ and a constant $C>0$ such that for every
positive integer $n$, every valid input and every word width
$W\ge b(\lfloor\log_2 n\rfloor+1)$, the run satisfies these requirements and
phase $s$ takes at most $C(n^{a_s}+1)$ steps, with $a_1=p$. Loading the
blocks costs no steps. The same $C$ applies to all phases.

## Depends on

- [Restricted integer word RAM](restricted-integer-word-ram.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

None.

## Expansion

Locate the clauses for block loading, memory persistence, acceptance and the
uniform time and word-width bounds in the phase definitions.

## Sources

- Lean formalization, anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`RunsPhases` and `Within`, `3sum-apsp/PaperStatements.lean`, lines 3384–3431](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3384-L3431) and [the three hint problems, lines 3621–3694](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3621-L3694).
