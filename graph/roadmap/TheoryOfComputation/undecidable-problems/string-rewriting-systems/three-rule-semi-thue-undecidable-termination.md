# A three-rule semi-Thue system has an undecidable termination problem

There is a semi-Thue system with three rules for which no algorithm decides, for an input word, whether the system terminates on it.

**Theorem (Matiyasevich and Sénizergues).** There is a semi-Thue system $T = (\Sigma, R)$ with $|R| = 3$ whose [termination problem](termination-on-a-word.md) is undecidable: with the words over $\Sigma$ identified with natural numbers through a computable coding, the set of words $w \in \Sigma^*$ on which $T$ terminates is not [decidable](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

Halava and Harju (Theorem 1, p. 553) credit Matiyasevich and Sénizergues with two existence results. One concerns termination on a word; the [other concerns the individual word problem](a-three-rule-semi-thue-system-has-undecidable.md). Each uses three rules, not necessarily the same three.

Halava and Harju (§3, pp. 553–554) reduce the alphabet to $\{a,b\}$ by coding each $a_i$ as $ab^ia$ and replacing both sides of every rule by their codes. They use the resulting binary system, with the same rule count and undecidable termination problem, in Lemma 1.

## Depends on

- [Termination of a semi-Thue system on a word](termination-on-a-word.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The proof is in the paper of Matiyasevich and Sénizergues and is not reproduced in the source read; a good expansion adds and links pages for that proof.

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Section 1, p. 552, Section 2, Theorem 1, p. 553 (the result of Matiyasevich and Sénizergues), and Section 3, p. 553 (the binary coding). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
- Yu. Matiyasevich and G. Sénizergues, "Decision problems for semi-Thue systems with a few rules", *Theoretical Computer Science* 330(1) (2005), pp. 145–169, doi:10.1016/j.tcs.2004.09.016 (original source, cited beside the source read; not read).
