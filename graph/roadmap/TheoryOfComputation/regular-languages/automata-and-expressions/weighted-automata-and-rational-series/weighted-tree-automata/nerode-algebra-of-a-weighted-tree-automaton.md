# The Nerode algebra of a weighted tree automaton

Let $\Sigma$ be a finite ranked alphabet with a nullary symbol, $B=(B,\oplus,\otimes,0,1)$ a strong
bimonoid, and $A=(Q,\delta,F)$ a weighted tree automaton over $\Sigma$ and $B$. Its Nerode algebra
$N(A)=(Q_N,\theta_N,F_N)$ has as underlying $\Sigma$-algebra the smallest subalgebra of the vector
algebra $V(A)$ on $B^Q$. Thus $\theta_N$ restricts the vector-algebra operations to $Q_N$. The root
weight assigned to a vector $v\in Q_N$ is

$$
F_N(v)=\bigoplus_{q\in Q}v_q\otimes F(q).
$$

## Depends on

- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

None.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §§2.2–2.3 and §6.1, definition preceding Proposition 6.1, p. 21.
