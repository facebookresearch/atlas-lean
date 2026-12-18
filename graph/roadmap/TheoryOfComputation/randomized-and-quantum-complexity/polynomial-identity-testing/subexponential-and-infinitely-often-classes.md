# Subexponential time classes and infinitely-often classes

Let $\Sigma$ be a finite alphabet (in particular $\{0, 1\}$).

- **Deterministic subexponential time ($\mathsf{SUBEXP}$):**

    $$
    \mathsf{SUBEXP} = \bigcap_{\epsilon > 0} \mathrm{DTIME}\big(\lceil 2^{n^\epsilon} \rceil\big),
    $$

    the intersection over all real $\epsilon > 0$ of the deterministic time classes with time bound $\lceil 2^{n^\epsilon} \rceil$.
- **Nondeterministic subexponential time ($\mathsf{NSUBEXP}$):**

    $$
    \mathsf{NSUBEXP} = \bigcap_{\epsilon > 0} \mathrm{NTIME}\big(\lceil 2^{n^\epsilon} \rceil\big),
    $$

    the intersection over all real $\epsilon > 0$ of the nondeterministic time classes with time bound $\lceil 2^{n^\epsilon} \rceil$.
- **Infinitely-often class ($\mathrm{io}\text{-}\mathcal{C}$):** For a class $\mathcal{C}$ of languages over $\Sigma$, the class $\mathrm{io}\text{-}\mathcal{C}$ consists of all languages $L \subseteq \Sigma^*$ for which there exists a language $M \in \mathcal{C}$ such that $L \cap \Sigma^n = M \cap \Sigma^n$ for infinitely many $n \in \mathbb{N}$.
- **Complementary nondeterministic exponential time ($\mathsf{coNEXP}$):** The class $\mathsf{coNEXP}$ consists of all decision problems $L$ whose complement belongs to $\mathsf{NEXP}$.

## Depends on

- [Deterministic time classes on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Nondeterministic time classes](../../complexity-classes/time-and-space-complexity-classes/ntime.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Subexponential Time](../../hierarchy-theorems-and-barriers/meta-complexity-barriers-and-unprovability/constructive-lower-bounds-and-refuters/subexponential-time.md): the natural-valued bound $\lceil 2^{n^\epsilon} \rceil$

## Proof depends on

None.

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.1, p. 9 (writing $\mathrm{TIME}(2^{n^\epsilon})$ and $\mathrm{NTIME}(2^{n^\epsilon})$ without explicit ceiling notation, here paired with the linked natural-valued time bound); §2.2, p. 11 ($\mathsf{coNEXP}$).
