# Arrow's theorem with unanimity on identical ballots, for any type of alternatives

Let $A$
be any type of alternatives (not necessarily finite) containing three distinct elements, and let
$V$ be a finite type of voters. Let $F$ assign a strict total order $F(p)$ on $A$ to
every profile $p$ of strict total orders on $A$, one per voter. Suppose $F$ satisfies unanimity
($F$ returns $r$ whenever every voter submits the same order $r$) and independence of irrelevant
alternatives (the social comparison of $a$ and $b$ depends only on the voters' comparisons of
$a$ and $b$). Then $F$ is a dictatorship: some voter $v$ has $F(p) = p_v$ for every profile $p$.
Unlike `ArrowWanted.exists_eq_ballot_of_unanimous_of_isIIA`, this result does not require
finitely many alternatives or a nonempty electorate. The empty-electorate case is this module's
extension: no social welfare function can then return every identical ballot unchanged.

Primary source: K. J. Arrow, *Social Choice and Individual Values*, Wiley (1951; 2nd ed. 1963),
General Possibility Theorem. For the strict-ranking formulation with whole-ballot unanimity and
dictatorship, see N. Nisan, "Introduction to mechanism design (for computer scientists)", in
*Algorithmic Game Theory*, Cambridge University Press (2007), §9.2.3, Definition 9.2 and
Theorem 9.3.
