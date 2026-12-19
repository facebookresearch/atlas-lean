# The n-round game between two pointed epistemic models

Let $M$ and $N$ be [epistemic models](../../model.md) over the same atoms and the same agents, with accessibility relations $R^M_i$ and $R^N_i$ for each agent $i$. For a set $G$ of agents, a world $w'$ of $M$ is *$G$-reachable* from a world $w$ when some finite chain of [steps by members of $G$](../../group-rel.md), $u \mathrel{R^M_i} u'$ with $i \in G$, leads from $w$ to $w'$, the chain with no steps included; likewise in $N$. For a world $w$ of $M$, a world $v$ of $N$ and a natural number $n$, the game $\mathcal G_n((M, w), (N, v))$ between two players, I and II, is defined by recursion on $n$.

- In $\mathcal G_0((M, w), (N, v))$, II wins if $w$ and $v$ satisfy the same atoms, and I wins otherwise.
- In $\mathcal G_{n+1}((M, w), (N, v))$, I wins at once if $w$ and $v$ differ on some atom. Otherwise I makes one of two kinds of move.
  - A *knowledge move*: I chooses one of the two models and an agent $i$. If I chooses $M$, I picks a world $w'$ with $w \mathrel{R^M_i} w'$ and II replies with a world $v'$ with $v \mathrel{R^N_i} v'$; if I chooses $N$, I picks a world $v'$ with $v \mathrel{R^N_i} v'$ and II replies with a world $w'$ with $w \mathrel{R^M_i} w'$.
  - A *common-knowledge move*: I chooses one of the two models and a set $G$ of agents. If I chooses $M$, I picks a world $w'$ that is $G$-reachable from $w$ and II replies with a world $v'$ that is $G$-reachable from $v$; if I chooses $N$, I picks a world $v'$ that is $G$-reachable from $v$ and II replies with a world $w'$ that is $G$-reachable from $w$.

  After either kind of move the players play $\mathcal G_n((M, w'), (N, v'))$.

Write $(M, w) \sim_n (N, v)$ when II has a winning strategy in $\mathcal G_n((M, w), (N, v))$. The page assumes that II loses a play in which II has no reply, and that the players play $\mathcal G_n$ from the new worlds after a common-knowledge move as after a knowledge move.

## Remarks

The source's claims beyond the statement above. The source does not say what happens when *II* has no reply, nor how play continues after the reply to a $\Diamond^*_{\mathcal B}$-move, for which it says only how the two points are chosen (pp. 139–140); the page adds both assumptions.

## Depends on

- [Epistemic models](../../model.md)
- [One accessibility step by a group member](../../group-rel.md)

## Proof depends on

None.

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 2.1, pp. 100–101, the reachability relation; Section 6.2.1, pp. 139–140, the games.
