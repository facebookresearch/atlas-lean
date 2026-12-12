# A three-rule semi-Thue system has an undecidable termination problem

There is a semi-Thue system with three rules for which no algorithm decides, given an input word, whether every
derivation from that word is finite.

**Theorem (Matiyasevich and Sénizergues).** There exists a semi-Thue system with three rules whose termination
problem is undecidable: for that fixed system $T$, no algorithm decides, for an input word $w_0$, whether $T$
[terminates on](termination-of-a-semi-thue-system.md) $w_0$.

The alphabet may be taken to be binary, without changing the number of rules
([Binary coding of a semi-Thue system preserves termination](binary-coding-preserves-termination.md)).

The same theorem of Matiyasevich and Sénizergues gives a three-rule semi-Thue system with an undecidable
individual word problem
([A three-rule semi-Thue system has an undecidable individual word problem](a-three-rule-semi-thue-system-has-undecidable.md)).
Neither source read here says whether the rules of the system with an undecidable termination problem have
[nonempty sides](nonempty-rules.md).

## Depends on

- [Termination of a semi-Thue system on a word](termination-of-a-semi-thue-system.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

This node is still to be broken down. The proof of the three-rule theorem is in the paper of Matiyasevich and
Sénizergues, which neither source read here reproduces; a good expansion states and links a page for that proof,
and records whether the rules of its system have nonempty sides, which the reductions from the termination
problem need.

## Sources

- Yu. Matiyasevich and G. Sénizergues, "Decision problems for semi-Thue systems with a few rules", *Theoretical Computer Science* 330(1) (2005), pp. 145–169, doi:10.1016/j.tcs.2004.09.016, the original source; the journal version could not be read here. Its conference version, "Decision Problems for Semi-Thue Systems with a Few Rules", *Proceedings of the 11th Annual IEEE Symposium on Logic in Computer Science* (LICS 1996), pp. 523–531, doi:10.1109/LICS.1996.561469, states in its abstract, read on the LFCS listing <http://www.lfcs.inf.ed.ac.uk/events/lics/1996/MatiyasevichSenizer-DecisionProblemsfor.html>: "the Termination Problem, the U-Termination Problem, the Accessibility Problem and the Common-Descendant Problem are undecidable for 3 rules semi-Thue systems."
- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Theorem 1, which states both three-rule results and credits them to the paper above, and Section 3 for the coding. Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
