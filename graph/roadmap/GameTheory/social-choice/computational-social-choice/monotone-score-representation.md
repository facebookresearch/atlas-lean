# Monotone score representation of a voting rule

A monotone score representation of a ranked-ballot voting rule assigns a real score to every candidate at each profile, with the winner set equal to the set of candidates attaining the largest score. Fix any voter and the ballots of all other voters, and write $S(P,i)$ for the score of candidate $i$ when the selected voter casts ballot $P$. For every such choice of voter and fixed ballots, all ballots $P,P'$ on the candidate set $C$, and every $i\in C$, require that $S(P',i)\le S(P,i)$ whenever $\{j\in C:i\succ_{P'}j\}\subseteq\{j\in C:i\succ_P j\}$. Here $i\succ_P j$ means that ballot $P$ ranks $i$ above $j$.

## Depends on

- [Ranked-ballot voting rule](ranked-ballot-voting-rule.md)

## Proof depends on

None.

## Sources

- J. J. Bartholdi III, C. A. Tovey, and M. A. Trick, The Computational Difficulty of Manipulating an Election, Social Choice and Welfare 6 (1989), 227–241, published version, Section 3, Theorem 1, pp. 229–230. http://www.cs.cmu.edu/~arielpro/15896s15/docs/BTT89.pdf
