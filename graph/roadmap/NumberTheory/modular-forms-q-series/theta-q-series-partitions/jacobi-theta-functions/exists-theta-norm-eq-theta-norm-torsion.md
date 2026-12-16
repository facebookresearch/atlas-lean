# The points $e(a, b)$ represent $(1/r)(\mathbb Z^g + \tau \mathbb Z^g)$ for the theta norm

For $\tau \in \mathfrak S_g$, $r > 0$ and $a, b \in \mathbb Z^g$, the point $(1/r)(\tau a + b)$ has
the same theta norm as $e(a', b') = (1/r)(\tau a' + b')$ (`Siegel.torsionPoint`) for some
$a', b' \in \{0, \dots, r-1\}^g$, namely the residues of $a, b$ modulo $r$: the two points differ by
an element of $\mathbb Z^g + \tau\mathbb Z^g$ (`Siegel.thetaNorm_add_lattice`). So the maximum of
the theta norm over $(1/r)(\mathbb Z^g + \tau\mathbb Z^g)$ is its maximum over the points $e(a, b)$.
This does not say that distinct $a', b'$ give distinct classes of
$Z_r(\tau) = (1/r)(\mathbb Z^g + \tau\mathbb Z^g) / (\mathbb Z^g + \tau\mathbb Z^g)$; that
identification, which would make a sum over $Z_r(\tau)$ the sum over the points $e(a, b)$, is not
proved here.
