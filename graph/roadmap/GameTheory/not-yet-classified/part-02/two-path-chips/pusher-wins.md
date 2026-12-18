# Pusher wins the unrestricted two-path chip game

For every positive natural $k$, start with $N=k2^{k-1}$ chips at distance $k$ on each path.
Each round Pusher advances a nonempty selection by one on its own paths and Remover deletes
all selected chips on one path of Remover's choice. Pusher can force a surviving chip to
reach distance zero within $2Nk$ rounds. The exponent $k-1$ is nonnegative since $k\ge1$.
This is a sufficient count, not an exact minimum and not a per-path cap on the selection.

## Sources

- Duraj, Gutowski and Kozik, [arXiv:1506.01148v2](https://arxiv.org/abs/1506.01148v2), 4 June 2015, §3.1, Proposition 5, pp. 5–6. The explicit bound on rounds is proved here.
