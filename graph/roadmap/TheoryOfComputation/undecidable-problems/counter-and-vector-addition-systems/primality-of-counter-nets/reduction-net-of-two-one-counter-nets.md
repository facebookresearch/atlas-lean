# The reduction net of two one-counter nets

Let $\mathcal A$ and $\mathcal B$ be $1$-dimensional [counter nets](counter-nets.md) over an
alphabet $\Sigma$, let $\mathcal P$ be the [two-counter net](prime-two-counter-net.md) over
$\Lambda=\{a,b,c,\#\}$, and let $\triangleright$ be a separator letter outside
$\Sigma\cup\Lambda$ (the source writes it as a dollar sign). Let $\mathcal A'$ and $\mathcal B'$ be
the $2$-dimensional counter nets that extend $\mathcal A$ and $\mathcal B$ with a second counter
left unchanged by every transition, so that a transition $(p,\sigma,e,q)$ becomes
$(p,\sigma,(e,0),q)$.

The *reduction net* $\mathcal C$ of $\mathcal A$ and $\mathcal B$ is the $2$-dimensional counter
net over $\Sigma\cup\Lambda\cup\{\triangleright\}$ made of disjoint copies of $\mathcal A'$,
$\mathcal B'$ and $\mathcal P$ and a new state $q_\top$, with the following extra transitions,
all of effect $(0,0)$:

- from each accepting state of $\mathcal A'$ to each initial state of $\mathcal P$ on
  $\triangleright$;
- from each accepting state of $\mathcal B'$ to $q_\top$ on $\triangleright$;
- a loop at $q_\top$ on each letter of $\Lambda$.

It starts in the initial states of $\mathcal A'$ and $\mathcal B'$, and it accepts exactly in the
accepting states $t$ and $u$ of $\mathcal P$ and in $q_\top$.

## Depends on

- [Counter nets](counter-nets.md)
- [A two-counter net that assigns each block of a's to one counter](prime-two-counter-net.md)

## Proof depends on

None.

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, "Dimension-Minimality and Primality of Counter Nets", in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in Computer Science, Springer, 2024, pp. 229–249, doi:[10.1007/978-3-031-57231-9_11](https://doi.org/10.1007/978-3-031-57231-9_11) (not read; unverified); read in arXiv:2307.14492v2 ([arXiv](https://arxiv.org/abs/2307.14492v2)), whose numbering and pages are used: the construction before Theorem 2 and Fig. 3, Section 5, pp. 14–15.
