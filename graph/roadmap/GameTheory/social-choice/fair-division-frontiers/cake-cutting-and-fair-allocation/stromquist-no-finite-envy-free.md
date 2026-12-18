# Stromquist: no finite envy-free connected protocol

For three or more players, no finite protocol always produces an envy-free division of an interval cake in which every player receives a single interval, even though such divisions always exist.

**Setting.** The cake is $[0,1]$; each of $n\ge 3$ players has a probability measure on $[0,1]$ with a strictly positive density. A protocol obtains information only through Robertson-Webb queries (evaluating an interval, or cutting a piece of prescribed value), may choose each query adaptively from earlier answers, and halts after finitely many queries on every profile, outputting $n-1$ cut points and an assignment of the $n$ resulting intervals, one to each player.

**Theorem (Stromquist 2008).** For every $n\ge 3$, no such finite protocol outputs, on every valuation profile, a division that is envy-free: each player values his own interval at least as highly as every other player's interval.

**Conventions.** The number of queries may depend on the profile and need not be uniformly bounded; only termination is required. The impossibility concerns computation, not existence: envy-free connected divisions exist for every $n$.

## Expansion

- View the protocol as a finite decision tree whose internal nodes are queries and whose leaves output cuts and an assignment.
- An adversary answers each query consistently with a family of profiles that remain free to differ on small subintervals away from all points named so far.
- At every leaf, some consistent profile shifts one player's value between two adjacent output intervals so that he envies a neighbor.
- Hence no finite tree is correct on all profiles.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. Stromquist, Envy-Free Cake Divisions Cannot be Found by Finite Protocols, The Electronic Journal of Combinatorics 15 (2008): [doi:10.37236/735](https://doi.org/10.37236/735).
