# Collapsing P^#P from the graph of 0-1 permanent

If the graph of 0-1 Permanent, $\{(M, v) \mid M \text{ is a square 0-1 matrix and } v = \mathrm{Perm}(M)\}$, belongs to $\mathsf{NP}$ (respectively, $\mathsf{NSUBEXP}$), then $\mathsf{P}^{\#\mathsf{P}} \subseteq \mathsf{NP}$ (respectively, $\mathsf{P}^{\#\mathsf{P}} \subseteq \mathsf{NSUBEXP}$).

## Depends on

- [Subexponential time classes and infinitely-often classes](subexponential-and-infinitely-often-classes.md)
- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial time with a #P oracle](../../complexity-classes/time-and-space-complexity-classes/pwith-sharp-p.md)
- [Permanent of an encoded 0-1 matrix](../../counting-complexity/complexity-of-the-permanent/perm-fun.md)

## Proof depends on

- [The permanent is #P-complete (Valiant)](../../counting-complexity/complexity-of-the-permanent/permanent-sharp-p-complete.md): reduces any language in $\mathsf{P}^{\#\mathsf{P}}$ to a polynomial-time oracle machine with a 0-1 Permanent oracle, whose queries and answers are guessed and verified via the graph of 0-1 Permanent

## Remarks

The source's claims beyond the statement above. Kabanets and Impagliazzo (§2.1, Remark 2.6, p. 10 of the author's copy) remark that 0-1 Permanent is in functional $\mathsf{NP}$ (some nondeterministic polynomial-time Turing machine has at least one accepting path on every 0-1 matrix $M$, and every accepting path outputs $\mathrm{Perm}(M)$) if and only if the graph of 0-1 Permanent is in $\mathsf{NP}$.

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.1, Definitions 2.1 and 2.4, p. 9; Lemma 2.5 and Remark 2.6, p. 10.
