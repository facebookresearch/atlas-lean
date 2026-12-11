# Thiele methods for approval committee elections

Given finite sets of voters and
candidates $C$, approval ballots $A_i$, and $1\le k\le |C|$, the winning committees are all
size-$k$ maximizers of the Thiele score. For nonnegative real marginal weights normalized by
$w_0=1$, this set is nonempty, satisfaction is nondecreasing, its increment from $j$ to $j+1$
is $w_j$, and its increments are nonincreasing if the weights are. The weights
$(1,1,\ldots)$ give approval voting; $(1,0,0,\ldots)$ maximizes the number of voters with an
approved representative (Chamberlin–Courant); and $w_j=1/(j+1)$ gives proportional approval
voting. Positive committee size and first-weight normalization are kept as election conventions;
the existence argument uses only $k\le |C|$.

## Expansion

Statement prerequisites:

- [Approval-based committee elections](../../computational-social-choice/approval-based-committee-elections.md)

## Sources

- M. Lackner, P. Skowron, "Multi-Winner Voting with Approval Preferences", SpringerBriefs in Intelligent Systems (2023), arXiv:2007.01795, §2.2, Rules 3–4.
- H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman, T. Walsh, "Justified Representation in Approval-Based Committee Voting", Social Choice and Welfare 48(2) (2017), arXiv:1407.8269, §2–2.1.
