# A three-rule semi-Thue system has an undecidable termination problem

There is a semi-Thue system with three rules for which no algorithm decides, given an input word, whether every
derivation from that word is finite.

**Theorem (Matiyasevich and Sénizergues).** There exists a semi-Thue system with three rules whose termination
problem is undecidable: for that fixed system $T$, no algorithm decides, for an input word $w_0$, whether $T$
[terminates on](termination-of-a-semi-thue-system.md) $w_0$.

The alphabet may be taken to be binary, without changing the number of rules. For $\Sigma = \{a_1, \dots, a_k\}$
let $\varphi : \Sigma^* \to \{a, b\}^*$ be the coding with $\varphi(a_i) = a b^i a$, and let
$R' = \{(\varphi(x), \varphi(y)) \mid (x, y) \in R\}$ and $T' = (\{a, b\}, R')$. Then $w \to_T w'$ holds if and only
if $\varphi(w) \to_{T'} \varphi(w')$, so $T'$ again has an undecidable termination problem, and both sides of each
of its rules lie in $(abb^*a)^*$.

The same theorem of the source gives a three-rule semi-Thue system with an undecidable individual word problem
([A three-rule semi-Thue system has an undecidable individual word problem](a-three-rule-semi-thue-system-has-undecidable.md)).

## Depends on

- [Termination of a semi-Thue system on a word](termination-of-a-semi-thue-system.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

This node is still to be broken down. The proof of the three-rule theorem is in the paper of Matiyasevich and
Sénizergues and is not reproduced in the source read here, which states it and uses it; a good expansion states and
links a page for that proof, as the page for the individual word problem of the same theorem asks for its own.

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Theorem 1 (the two three-rule systems, credited to Matiyasevich and Sénizergues) and Section 3 (the coding $\varphi$ and the transfer of both problems to a binary system). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
- Yu. Matiyasevich and G. Sénizergues, "Decision problems for semi-Thue systems with a few rules", *Theoretical Computer Science* 330(1) (2005), pp. 145–169, doi:10.1016/j.tcs.2004.09.016 (original source, cited beside the paper read).
