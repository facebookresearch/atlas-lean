# The next player can win an active feedback position

Given finitely many remaining undirected edge labels $F$, their endpoints $p$, start $s$ and
token $v$, choose a surviving incident edge, cross to its other endpoint, and erase that edge.
The mover wins on return or isolation, or by leaving a nonwinning active position. No legal
move loses. In particular the initial token at $s$ has not yet made a winning return.

## Sources

- Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §1, Definition 1; finite winning recursion and no-move convention used here.
