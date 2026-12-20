# Return or isolation ends a traversal immediately

On a finite set of surviving undirected edge labels with endpoint map $p$, a move landing at
$v$ ends the game if $v$ is the distinguished start $s$ or no remaining edge leaves $v$.
This test is for a landing, not for the initial placement.

## Sources

- Matsumoto and Nagao, [*Feedback game on Eulerian graphs*](https://arxiv.org/abs/2002.09570v1), February 21, 2020, §1, Definition 1 (both winning conditions).
