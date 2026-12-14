# Perfect recall

Let $t$ be a [finite extensive-form game with information sets](finite-extensive-form-game-with-information-sets.md), with chance and decision nodes. For a terminal history $\ell$ and a player $i$, the *personal trace* $\sigma_i(\ell)$ is the list of pairs (information set of $i$, action chosen there) on the path from the root to $\ell$, in order from the root. An *occurrence* of an information set $h \in H_i$ is a position of $h$ in the personal trace of some terminal history, and its *own past* is the part of the trace before it. Player $i$ has *perfect recall* if all occurrences of each information set $h \in H_i$ have the same own past: whenever $\sigma_i(\ell) = p \, (h, a) \, q$ and $\sigma_i(\ell') = p' \, (h, a') \, q'$, then $p = p'$.

## Sources

- Bernhard von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive Form", Algorithmic Game Theory, Cambridge University Press, 2007.
