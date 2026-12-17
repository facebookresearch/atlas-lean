# Hemaspaandra–Hemaspaandra–Rothe: Dodgson winner and ranking problems are complete for parallel access to NP

Deciding whether a candidate is a Dodgson winner, and whether one candidate's Dodgson score is at most another's in the same election, are both $\Theta_2^p$-complete under polynomial-time many-one reductions, so neither problem is NP-complete unless the polynomial hierarchy collapses to NP.

**Theorem (Hemaspaandra, Hemaspaandra and Rothe, 1997).** An election is a finite set $C$ of candidates and a nonempty finite list $V$ of voters, each a strict linear order on $C$; inputs are encoded as explicit lists, so the input size counts every voter. A candidate is a *Condorcet winner* if it is preferred to each other candidate by strictly more than half of the voters. A *switch* exchanges two adjacent candidates in one voter's order, and the *Dodgson score* $\mathrm{Score}(C, c, V)$ is the least number of sequential switches after which $c$ is a Condorcet winner; it is finite, at most $|V| \, (|C| - 1)$, because moving $c$ to the top of every order suffices. A candidate $c$ *ties-or-defeats* $d$ if $\mathrm{Score}(C, c, V) \le \mathrm{Score}(C, d, V)$, and $c$ is a *Dodgson winner* if it ties-or-defeats every other candidate, so several candidates may win. Consider the decision problems

- DodgsonScore: given $(C, c, V)$ and a positive integer $k$, is $\mathrm{Score}(C, c, V) \le k$? (NP-complete, by Bartholdi, Tovey and Trick);
- DodgsonRanking: given $C$, two candidates $c, d \in C$ and $V$, does $c$ tie-or-defeat $d$ in this one election?
- DodgsonWinner: given $(C, c, V)$, is $c$ a Dodgson winner?

Then DodgsonRanking and DodgsonWinner are both complete for $\Theta_2^p = \mathrm{P}^{\mathrm{NP}[O(\log N)]}$, where $N$ is the input length, under polynomial-time many-one reductions. Consequently, if either problem is NP-complete then $\mathrm{PH} = \mathrm{NP}$.

For every fixed number of candidates, and for every fixed number of voters, all Dodgson scores and winners can be computed in polynomial time, so the hardness requires both numbers to grow.

## Expansion

Membership uses that scores are polynomially bounded: all plausible DodgsonScore queries for the relevant candidates can be asked in parallel, which is a polynomial-time truth-table reduction to NP, and such reductions characterize $\Theta_2^p$. For hardness, Wagner's lemma reduces the task to computing, for strings $x_1, \dots, x_{2k}$ with $\chi_A(x_1) \ge \dots \ge \chi_A(x_{2k})$ for an NP-complete $A$, whether the number of $x_i \in A$ is odd. The authors give a reduction from three-dimensional matching to DodgsonScore whose instance has an odd number of voters and score exactly $k$ or $k + 1$ according to membership, a function DodgsonSum that adds the scores of several elections with odd electorates in a single election, and hence the $\Theta_2^p$-hardness of the *two-election* problem TwoElectionRanking: given elections $(C, c, V)$ and $(D, d, W)$ with odd numbers of voters and $c \ne d$, is $\mathrm{Score}(C, c, V) \le \mathrm{Score}(D, d, W)$? Merging constructions then turn the two elections into one election $(\widehat C, \widehat V)$ containing both $c$ and $d$ in which each has score one more than in its own election; this reduces TwoElectionRanking to DodgsonRanking, and the variant used for DodgsonWinner also makes every candidate other than $c$ and $d$ score strictly more than $c$.

Key unstated prerequisites needed before this node is ready for formalization:

- Dodgson scores via sequential adjacent switches, Condorcet winners with strict majorities, and the co-winner convention for Dodgson winners.
- The class $\Theta_2^p$, its characterization by polynomial-time truth-table reductions to NP, and Wagner's sufficient condition for $\Theta_2^p$-hardness.
- NP-completeness of DodgsonScore and the parity-controlling reduction from three-dimensional matching.
- The DodgsonSum and Merge constructions with their exact score identities.

## Depends on

- [DODGSON SCORE is NP-complete](../../../TheoryOfComputation/np-completeness/set-systems-and-location/dodgson-score/dodgson-score-np-complete.md)

## Proof depends on

- [DODGSON SCORE is NP-complete](../../../TheoryOfComputation/np-completeness/set-systems-and-location/dodgson-score/dodgson-score-np-complete.md)

## Sources

- Edith Hemaspaandra, Lane A. Hemaspaandra and Jörg Rothe, "Exact analysis of Dodgson elections: Lewis Carroll's 1876 voting system is complete for parallel access to NP", Journal of the ACM 44(6) (1997), 806–825, [https://doi.org/10.1145/268999.269002](https://doi.org/10.1145/268999.269002) (main results; numbered locators on the next bullet).
- Edith Hemaspaandra, Lane A. Hemaspaandra and Jörg Rothe, "Exact analysis of Dodgson elections: Lewis Carroll's 1876 voting system is complete for parallel access to NP", arXiv version, [https://arxiv.org/abs/cs/9907036v1](https://arxiv.org/abs/cs/9907036v1) (problem definitions in Section 3; Theorem 3.1 and Corollary 3.2 for DodgsonRanking; Lemmas 3.3–3.7, including TwoElectionRanking in Lemma 3.6 and Merge in Lemma 3.7; Theorem 3.8 and Corollary 3.9 for DodgsonWinner; Proposition 3.10 and the following remark for fixed numbers of candidates or voters).
