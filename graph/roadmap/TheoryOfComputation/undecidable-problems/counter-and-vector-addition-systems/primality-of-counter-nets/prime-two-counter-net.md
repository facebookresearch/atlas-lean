# A two-counter net that assigns each block of a's to one counter

Let $\Lambda=\{a,b,c,\#\}$. The $2$-dimensional [counter net](counter-nets.md)
$\mathcal P=(\Lambda,Q,Q_0,\delta,F)$ has states $Q=\{s_1,s_2,t,u\}$, initial states
$Q_0=\{s_1,s_2\}$, accepting states $F=\{t,u\}$ and the following transitions:

- for $i\in\{1,2\}$: a loop at $s_i$ on $a$ that adds $1$ to counter $i$, a loop at $s_i$ on
  $\#$, a transition on $\#$ from $s_i$ to the other state $s_{3-i}$, and a transition on $\#$
  from $s_i$ to $t$, the last three with effect $(0,0)$;
- a loop at $t$ on $b$ with effect $(-1,0)$;
- a transition on $c$ from $t$ to $u$ and a loop at $u$ on $c$, both with effect $(0,-1)$.

While it reads blocks $a^m\#$, the net chooses for each block the counter that receives its
length; afterwards it pays for each $b$ from the first counter and for each $c$ from the second.

## Depends on

- [Counter nets](counter-nets.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above.

The language of $\mathcal P$ consists of the words $a^{m_1}\#a^{m_2}\#\cdots\#a^{m_r}\#b^{m_b}c^{m_c}$
with $r\ge1$ for which some $I\subseteq\{1,\ldots,r\}$ satisfies $\sum_{i\in I}m_i\ge m_b$ and
$\sum_{i\notin I}m_i\ge m_c$ (Example 2, p. 6).

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, "Dimension-Minimality and Primality of Counter Nets", in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in Computer Science, Springer, 2024, pp. 229–249, doi:[10.1007/978-3-031-57231-9_11](https://doi.org/10.1007/978-3-031-57231-9_11) (not read; unverified); read in arXiv:2307.14492v2 ([arXiv](https://arxiv.org/abs/2307.14492v2)), whose numbering and pages are used: Example 2 and Fig. 2, Section 4, p. 6.
