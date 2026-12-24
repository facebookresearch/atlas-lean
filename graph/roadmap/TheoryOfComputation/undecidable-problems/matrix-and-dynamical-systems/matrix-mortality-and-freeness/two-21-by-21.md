# Mortality is undecidable for two 21 × 21 integer matrices

**Theorem (Halava, Harju and Hirvensalo, Theorem 11).** No algorithm decides, given two distinct matrices $X,Y \in \mathbb Z^{21\times21}$, whether some nonempty product of factors from $\{X,Y\}$ is the zero matrix. Either factor may occur any number of times, including zero.

## Depends on

- [The matrix mortality problem](the-matrix-mortality-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mortality is undecidable for seven 3 × 3 integer matrices](seven-3-by-3.md)
- [Matrix mortality reduces to two generators](mortality-reduces-to-two-generators.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The required case of the dimension trade-off recalled by Halava, Harju and Hirvensalo (Section 4, p. 10 of the authors' copy, paragraph before Theorem 11) has seven input matrices of dimension $3$ and two output matrices of dimension $21$.

## See also

- [Mortality is undecidable for six 3 × 3 or two 18 × 18 integer matrices](mortality-is-undecidable-for-six-3-3-or-two-18-1.md)

## Sources

- V. Halava, T. Harju and M. Hirvensalo, "Undecidability Bounds for Integer Matrices Using Claus Instances", *International Journal of Foundations of Computer Science* 18(5) (2007), pp. 931–948, doi:10.1142/S0129054107005066; read in the authors' copy: Problem 2 (the morphism form of the Post correspondence problem), the definition of Claus instances and Lemma 1, Theorems 4, 5 and 6 (Claus instances of size 7) in Section 2, Theorem 10 (item 1) and Theorem 11 (item 2) in Section 4, Theorems 8, 12 and 14 (upper left entry, vector reachability, freeness), in the numbering of that copy.
