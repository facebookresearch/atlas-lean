# Law from an absorbing state

Let the set $S$ of states be finite, and let $s$ be
absorbing ($P(s', s) = 1$ for $s' = s$ and $0$ otherwise) and pay nothing ($q(s, s)$ is the
point mass at $0$). Then for every horizon $n$, `pathLaw P q n s` is the point mass at the path
that stays at $s$ with rewards $0$.

## Sources

- derived here, by induction on $n$.
