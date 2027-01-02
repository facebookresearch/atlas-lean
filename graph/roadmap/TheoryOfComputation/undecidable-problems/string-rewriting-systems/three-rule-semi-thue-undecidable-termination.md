# A three-rule semi-Thue system has an undecidable termination problem

There is a semi-Thue system with three rules for which no algorithm decides, for an input word, whether the system terminates on it.

**Theorem (Matiyasevich and Sénizergues).** There is a semi-Thue system $T = (\Sigma, R)$ with $|R| = 3$ whose [termination problem](termination-on-a-word.md) is undecidable: with the words over $\Sigma$ identified with natural numbers through a computable coding, the set of words $w \in \Sigma^*$ on which $T$ terminates is not [decidable](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

Halava and Harju (Theorem 1, p. 553) credit Matiyasevich and Sénizergues with two existence results. One concerns termination on a word; the [other concerns the individual word problem](a-three-rule-semi-thue-system-has-undecidable.md). Each uses three rules, not necessarily the same three.

Halava and Harju (§3, pp. 553–554) reduce the alphabet $\{a_1, \ldots, a_k\}$ to $\{a,b\}$ by coding each $a_i$ as $ab^ia$ and replacing both sides of every rule by their codes. One word rewrites to another in one step exactly when its code rewrites to the code of the other in one step. They conclude (p. 553) that the coding preserves undecidability of the termination problem, of the word problem, which asks for two given words whether the first rewrites to the second in finitely many steps, and of the individual word problem, where the second word is fixed.

For the two word problems this needs a condition on the rules, because a derivation between two codes can pass through words that are not codes. If every left side is nonempty, this cannot happen. Since $i \ge 1$, a coded left side that occurs in the code of a word starts where the code of a letter starts and ends where the code of a letter ends, so every step from a code leads to a code. Then termination and both word problems have the same answers for words and for their codes. For the word problems it is also enough that every right side is nonempty, by following a derivation backwards. If empty left sides and empty right sides both occur, the answers can change. With the rules $a_1 \to a_2$, $\varepsilon \to a_4$ and $a_4 \to \varepsilon$, the word $a_2$ does not rewrite to $a_3$, but the code of $a_2$ rewrites to the code of $a_3$: $abba \to ab\,abbbba\,ba \to abb\,abbbba\,ba \to abbba$.

A system with an empty left side terminates on no word, so its termination problem is decidable. So the system $T$ of the theorem has only nonempty left sides and can be taken over $\{a,b\}$. Halava and Harju use the resulting binary system, with the same rule count and undecidable termination problem, in Lemma 1. Their statement for the individual word problem also gives a binary form of the other three-rule system. The argument above covers it if its left sides are all nonempty, or its right sides are.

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
