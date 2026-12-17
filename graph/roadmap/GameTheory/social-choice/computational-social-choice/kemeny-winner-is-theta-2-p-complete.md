# Hemaspaandra–Spakowski–Vogel: Kemeny winner determination is complete for parallel access to NP

Deciding whether a given candidate wins a Kemeny election, and whether one candidate ties or defeats another, is complete for polynomial time with parallel access to an NP oracle, so neither problem is NP-complete unless NP equals coNP.

**Theorem (Hemaspaandra, Spakowski and Vogel, 2005).** An election is a finite set $C$ of candidates and a finite multiset $V$ of voters' preference rankings of $C$, encoded explicitly; rankings may contain ties, and all results below hold unchanged when every ranking is required to be strict. For rankings $P, Q$ let $\mathrm{dist}(P, Q) = \sum_{\{c, d\}} d_{P,Q}(c, d)$, summed over unordered pairs of distinct candidates, where $d_{P,Q}(c, d)$ is $0$ if $P$ and $Q$ agree on $c, d$, is $1$ if exactly one of them is indifferent between $c$ and $d$, and is $2$ if they strictly disagree (for strict rankings this is twice the Kendall tau distance). The *Kemeny score* of a ranking $P$ is $\sum_{Q \in V} \mathrm{dist}(P, Q)$, and a *Kemeny consensus* is a ranking of minimum Kemeny score. For a candidate $c$, $\mathrm{KemenyScore}(C, c, V)$ is the minimum Kemeny score of a ranking in which no candidate is strictly preferred to $c$. Consider the problems:

- *Kemeny Winner*: given $(C, V)$ and $c \in C$, is there a Kemeny consensus in which no candidate is strictly preferred to $c$; equivalently, is $\mathrm{KemenyScore}(C, c, V) \le \mathrm{KemenyScore}(C, d, V)$ for every $d \in C$? (Several candidates may win.)
- *Kemeny Ranking*: given $(C, V)$ and $c, d \in C$, does $c$ tie or defeat $d$, that is, is $\mathrm{KemenyScore}(C, c, V) \le \mathrm{KemenyScore}(C, d, V)$, where both scores are computed in the same election?

Both problems are complete for $\mathrm{P}^{\mathrm{NP}}_{\|}$, the class of problems solvable in polynomial time with one round of parallel queries to an NP oracle (which equals $\Theta_2^p = \mathrm{P}^{\mathrm{NP}[O(\log N)]}$ for input length $N$), under polynomial-time many-one reductions. The related problems Kemeny Score (is the minimum Kemeny score at most $k$?) and Candidate Kemeny Score (is $\mathrm{KemenyScore}(C, c, V) \le k$?) are in NP, and Kemeny Score is NP-complete (Bartholdi, Tovey and Trick). Since $\mathrm{coNP} \subseteq \mathrm{P}^{\mathrm{NP}}_{\|}$, Kemeny Winner is NP-complete only if $\mathrm{NP} = \mathrm{coNP}$.

## Expansion

Membership: every candidate score $\mathrm{KemenyScore}(C, c, V)$ is an integer at most $|V| \cdot |C|^2$, so all queries "is $\mathrm{KemenyScore}(C, c, V) \le k$?" to the NP problem Candidate Kemeny Score, for all candidates $c$ and all such $k$, can be asked in one parallel round; the answers determine every candidate's score, from which both questions are read off.

Hardness reduces from Feedback Arc Set Member: given an irreflexive antisymmetric digraph $G$ and a vertex $v$, does some minimum-size feedback arc set of $G$ contain all arcs entering $v$? This problem is shown $\mathrm{P}^{\mathrm{NP}}_{\|}$-complete with Wagner's sufficient condition for hardness. The reduction refines the Bartholdi–Tovey–Trick reduction from Feedback Arc Set to Kemeny Score: by McGarvey's construction, $G$ is realized as an election with an even number of strict rankings in which each arc $c \to d$ corresponds to a majority of exactly $|V|/2 + 1$ voters preferring $c$ to $d$ and unconnected pairs to exact ties; a minimum feedback arc set then corresponds to a Kemeny consensus, and the membership condition at $v$ to $v$ being a Kemeny winner (Lemma 5.3.2), with a further reduction to Kemeny Ranking.

Key unstated prerequisites needed before this node is ready for formalization:

- Preference rankings with ties, the distance $\mathrm{dist}$, Kemeny scores, candidate scores and the co-winner convention.
- The class $\mathrm{P}^{\mathrm{NP}}_{\|}$, its equality with $\Theta_2^p$, and Wagner's sufficient condition for hardness.
- The $\mathrm{P}^{\mathrm{NP}}_{\|}$-completeness of Feedback Arc Set Member.
- McGarvey's realization of a digraph as the strict-majority relation of an election with prescribed margins, and the Bartholdi–Tovey–Trick correspondence between feedback arc sets and Kemeny consensus rankings.

## Depends on

- [Kemeny rankings maximize agreement](../voting-rules-and-majority-relations/kemeny-agreement-and-reinforcement/is-kemeny-ranking-iff-forall-kemeny-agre.md)

## Proof depends on

- [Kemeny rankings maximize agreement](../voting-rules-and-majority-relations/kemeny-agreement-and-reinforcement/is-kemeny-ranking-iff-forall-kemeny-agre.md)
- [KEMENY SCORE is NP-complete](../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/kemeny-score/kemeny-score-np-complete.md)

## Sources

- Edith Hemaspaandra, Holger Spakowski and Jörg Vogel, "The complexity of Kemeny elections", *Theoretical Computer Science* 349(3), 2005, 382–391, [https://doi.org/10.1016/j.tcs.2005.08.031](https://doi.org/10.1016/j.tcs.2005.08.031) (main theorem, stated in the abstract).
- Holger Spakowski, *Completeness for Parallel Access to NP and Counting Class Separations*, doctoral dissertation, Heinrich-Heine-Universität Düsseldorf, 2005, [http://ccc.cs.uni-duesseldorf.de/~rothe/DISSERTATION/DissSpakowski.pdf](http://ccc.cs.uni-duesseldorf.de/~rothe/DISSERTATION/DissSpakowski.pdf) (Chapter 5, which presents the joint result: Section 5.2 and Definition 5.2.1 for the model and the four problems; Theorem 5.2.2; Section 5.3, Definition 5.3.1 and Lemma 5.3.2).
