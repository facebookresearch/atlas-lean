# The Wang tile-pair substitution

Let $A_0$ be a finite nonempty alphabet, and let $\tau_0:A_0\to\mathcal P(A_0^2)$ assign to each letter a set of allowed ordered pairs of letters, where $\mathcal P$ denotes the power set. Let $B$ be a finite Wang tileset and put $A=A_0\times B^2$. Define the tile-pair substitution $\tau:A\to\mathcal P(A^2)$ by

$$
\tau\bigl(a,(u,w)\bigr)=\bigl\{\bigl((a_1,(u,t)),(a_2,(t,w))\bigr):(a_1,a_2)\in\tau_0(a),\ t\in B\bigr\}.
$$

If $\tau_0(a)$ is a singleton, the only choice in the output is the intermediate tile $t$. The tiles $u,t,w$ need not be distinct. The rule shares $t$ between the two output letters but does not itself impose any equalities between edge colors.

## Depends on

- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md)

## Proof depends on

None.

## Sources

- Laurent Bartholdi and Ville Salo, "Shifts on the lamplighter group", Transactions of the American Mathematical Society (2026), doi:10.1090/tran/9765; arXiv:2402.14508v1, Section 5.1, first displayed substitution on p. 17.
