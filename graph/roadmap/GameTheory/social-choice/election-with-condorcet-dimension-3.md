# An election with fifteen voters and fifteen candidates has Condorcet dimension 3

Index the candidates, and also the voters, by the pairs $(i,j)$ with $i \in \{0,1,2\}$ and $j \in \{0,1,2,3,4\}$. Voter $(s,t)$ places candidate $(i,j)$ at position

$$
p_{s,t}(i,j) = 5\,\bigl((i-s) \bmod 3\bigr) + \bigl((j-t) \bmod 5\bigr),
$$

with the residues taken in $\{0,1,2\}$ and in $\{0,1,2,3,4\}$, and prefers $(i,j)$ to $(i',j')$ exactly when $p_{s,t}(i,j) < p_{s,t}(i',j')$. Each $p_{s,t}$ is a bijection onto $\{0,1,\ldots,14\}$, so every voter's preference is a strict linear order, with position $0$ at the top. This is the election that Elkind, Lang and Saffidine obtain from the cyclic elections on three and on five candidates by their Kronecker product construction; their table numbers candidate $(i,j)$ as $5i+j+1$ and lists voter $(s,t)$ in column $5s+t+1$.

In this election no set of at most two candidates is a [Condorcet winning set](condorcet-winning-sets-and-condorcet-dimension.md), while $\{(0,0),(0,2),(1,0)\}$ is one. Its Condorcet dimension is therefore $3$, so no bound smaller than $3$ holds for the Condorcet dimension of every election.

## Depends on

- [Condorcet winning sets and the Condorcet dimension](condorcet-winning-sets-and-condorcet-dimension.md)

## Proof depends on

None.

## Sources

- Edith Elkind, Jérôme Lang and Abdallah Saffidine, *Choosing collectively optimal sets of alternatives based on the Condorcet criterion*, Proceedings of the Twenty-Second International Joint Conference on Artificial Intelligence (IJCAI 2011), pp. 186–191: §4, the Kronecker product of two profiles and the table of the fifteen-voter profile, p. 188, and Proposition 6 with its proof, pp. 188–189, which ends by naming the winning set $\{(0,0),(0,2),(1,0)\}$. <https://www.ijcai.org/Proceedings/11/Papers/042.pdf>
