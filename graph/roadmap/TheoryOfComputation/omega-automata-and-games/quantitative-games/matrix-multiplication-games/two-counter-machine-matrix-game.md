# The matrix multiplication game of a two-counter machine

Let $M$ be a [two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) with at least one instruction, together with
an initial label $q_0$. Let $Q$ consist
of $q_0$ and of every label at which an instruction of $M$ starts or to which it moves; a label of
$Q$ without an instruction stops the program. Write $x$ and $y$ for the first and the second
register. The game uses square integer matrices of dimension $|Q|+5$ that act on row vectors by
$v\mapsto vB$. Their coordinates are indexed by the labels in $Q$, by $x$ and $y$, and by three
further names $\mathrm{One}$, $\mathrm{E}$ and $\mathrm{Neg}$. Each matrix $B$ below is given by how the
coordinates of $vB$ are computed from those of $v$; coordinates that are not mentioned keep their
value.

Eve's set $\mathcal E_M$ consists of exactly one matrix for each transition of $M$; here $c\in\{x,y\}$, and
moving $\mathrm{One}$ from $q$ to $q'$ means subtracting the coordinate $\mathrm{One}$ from
coordinate $q$ and then adding it to coordinate $q'$.

- An instruction at $q$ that increments $c$ and continues at $q'$ gives $I_{qq'c}$: move
  $\mathrm{One}$ from $q$ to $q'$ and add $\mathrm{One}$ to $c$.
- An instruction at $q$ that tests $c$, continues at $q'$ when $c$ is $0$, and otherwise decrements
  $c$ and continues at $q''$, gives two matrices: $K_{qq'c}$, which moves $\mathrm{One}$ from $q$ to
  $q'$ and replaces $c$ by $-c$, and $D_{qq''c}$, which moves $\mathrm{One}$ from $q$ to $q''$ and
  subtracts $\mathrm{One}$ from $c$.

Adam's set $\mathcal A_M$ consists of exactly the following matrices.

- $\mathrm{Init}$ sets coordinate $q_0$ and coordinate $\mathrm{One}$ to the value of $\mathrm{E}$,
  and the other labels, both counters and $\mathrm{Neg}$ to $0$.
- The identity matrix.
- For each label or counter $c$, the matrix $F_c$ copies coordinate $c$ into $\mathrm{Neg}$.
- The matrix $A$ adds $\mathrm{One}$ to $\mathrm{Neg}$.
- The matrix $P$ adds $\mathrm{Neg}$ to $\mathrm{E}$.

The game of $(M,q_0)$ is the [matrix multiplication game](../arena.md) on
$(\mathcal A_M,\mathcal E_M)$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Matrix multiplication game arena](../arena.md)

## Proof depends on

None.

## Sources

- E. Asarin, J. Cervelle, A. Degorre, C. Dima, F. Horn and V. Kozyakin, "Entropy Games and Matrix Multiplication Games", arXiv:1506.04885v3 ([arXiv](https://arxiv.org/abs/1506.04885v3)), appendix, the section proving Lemmas 3 and 4, p. 16 (the machines and the encoding). The arXiv listing states the paper was accepted to STACS 2016 (arXiv:1506.04885v3, listing read 2026-12-28); the appendix is not in the published version, *STACS 2016*, Leibniz International Proceedings in Informatics 47, Article 11, doi:[10.4230/LIPIcs.STACS.2016.11](https://doi.org/10.4230/LIPIcs.STACS.2016.11).
