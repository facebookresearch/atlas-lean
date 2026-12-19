# Interleaved linear codes

For a ring $R$, an $R$-module $M$, a finite coordinate set
$\iota$, a finite row set $\kappa$, and a submodule $C \le M^\iota$, the $\kappa$-fold
interleaving of $C$ is the submodule of words $W : \iota \to (\kappa \to M)$ such that
every row $i \mapsto W(i)(r)$ belongs to $C$. A symbol is a whole column $W(i)$, not a
single entry. With no rows the membership condition is vacuous.

## Remarks

Other pages state these related results. A word belongs to the interleaving exactly when each of its rows belongs to $C$ ([Membership in the interleaved code](mem-interleave.md)). Summing the rows of a word of the interleaving with arbitrary coefficients in $R$ gives a word of $C$ ([Linear combinations of rows](sum-smul-rows-mem.md)). The Hamming distance between two words of the interleaving counts the columns in which at least one row differs, and for a finite coordinate set and a finite nonempty row set the interleaving has the same minimum distance as $C$ ([Interleaving preserves minimum distance](min-dist-interleave.md); over a field, [Minimum distance of an interleaved field code](min-dist-interleave-2.md)).

## Sources

- [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty and S. Saraf, *Proximity Gaps for Reed–Solomon Codes*, Journal of the ACM 70 (5), 2023 (§3.1, before Theorem 3.1) (not read; unverified)](<https://doi.org/10.1145/3614423>), for the interleaved Reed–Solomon code, which this definition generalizes.
- [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (26 August 2025, §1.2, Definition 1.2.1, p. 5, and §2.3, Definition 2.3.1, p. 37)](<https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>), for codes over an alphabet and for linear codes over a finite field. The setting of a module over a ring with an arbitrary finite row set is this definition's convention.
