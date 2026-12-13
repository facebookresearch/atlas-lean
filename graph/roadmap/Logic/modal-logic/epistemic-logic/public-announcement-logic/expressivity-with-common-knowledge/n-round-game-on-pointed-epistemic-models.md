# The n-round game between two pointed epistemic models

Let $M$ and $N$ be [epistemic models](../../model.md) over the same atoms and the same agents, with accessibility relations $R^M_i$ and $R^N_i$ for each agent $i$. For a set $G$ of agents, a world $w'$ of $M$ is *$G$-reachable* from a world $w$ when some finite chain of [steps by members of $G$](../../group-rel.md), $u \mathrel{R^M_i} u'$ with $i \in G$, leads from $w$ to $w'$, the chain with no steps included; likewise in $N$. For a world $w$ of $M$, a world $v$ of $N$ and a natural number $n$, the game $\mathcal G_n((M, w), (N, v))$ between two players, I and II, is defined by recursion on $n$.

- In $\mathcal G_0((M, w), (N, v))$, II wins if $w$ and $v$ satisfy the same atoms, and I wins otherwise.
- In $\mathcal G_{n+1}((M, w), (N, v))$, I wins at once if $w$ and $v$ differ on some atom. Otherwise I makes one of two kinds of move.
  - A *knowledge move*: I chooses one of the two models and an agent $i$. If I chooses $M$, I picks a world $w'$ with $w \mathrel{R^M_i} w'$ and II replies with a world $v'$ with $v \mathrel{R^N_i} v'$; if I chooses $N$, I picks a world $v'$ with $v \mathrel{R^N_i} v'$ and II replies with a world $w'$ with $w \mathrel{R^M_i} w'$.
  - A *common-knowledge move*: I chooses one of the two models and a set $G$ of agents. If I chooses $M$, I picks a world $w'$ that is $G$-reachable from $w$ and II replies with a world $v'$ that is $G$-reachable from $v$; if I chooses $N$, I picks a world $v'$ that is $G$-reachable from $v$ and II replies with a world $w'$ that is $G$-reachable from $w$.

  After either kind of move the players play $\mathcal G_n((M, w'), (N, v'))$.

Write $(M, w) \sim_n (N, v)$ when II has a winning strategy in $\mathcal G_n((M, w), (N, v))$. The page assumes that II loses a play in which II has no reply, and that the players play $\mathcal G_n$ from the new worlds after a common-knowledge move as after a knowledge move.

## Remarks

The source states: "By recursion on the natural number $n$, we define a game $G_n((\mathbf S, s), (\mathbf T, t))$. For $n = 0$, *II* immediately wins if the following holds: for all $p \in \mathsf{AtSen}$, $(\mathbf S, s) \models p$ if $(\mathbf T, t) \models p$. And if $s$ and $t$ differ on some atomic sentence, *I* immediately wins." (p. 139), then "As in the case of the $G_0$ games, we first check if $s$ and $t$ differ on some atomic sentence. If they do, then *I* immediately wins. Otherwise, the play continues. Now *I* can make two types of moves." (pp. 139–140), the $\Diamond_A$-move, ending "Either way, points $s'$ and $t'$ are determined, and the two players then play $G_n((\mathbf S, s'), (\mathbf T, t'))$.", and the $\Diamond^*_{\mathcal B}$-move: "*I* plays by selecting $\mathbf S$ (or $\mathbf T$, but we ignore this symmetric case below), and some set $\mathcal B$ of agents, and then *I* continues by playing some $s'$ (say) reachable from $s$ in the reflexive-transitive closure $\xrightarrow{\mathcal B^*}$ of $\xrightarrow{\mathcal B}$; *II* responds with a point $t'$ in the other model, $\mathbf T$, which is similarly related to $t$." (p. 140). It writes "We write $(\mathbf S, s) \sim_n (\mathbf T, t)$ if *II* has a winning strategy in the game $G_n((\mathbf S, s), (\mathbf T, t))$." (p. 140), and defines $s \xrightarrow{\mathcal B^*} t$ by a sequence of arrows "labelled with agents from the set $\mathcal B$ taking $s$ to $t$. We allow $n = 0$ here" (p. 101).

The source says nothing of a play in which *II* has no reply, nor what follows the reply to a $\Diamond^*_{\mathcal B}$-move; the page adds both assumptions.

## Depends on

- [Epistemic models](../../model.md)
- [One accessibility step by a group member](../../group-rel.md)

## Proof depends on

None.

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 2.1, pp. 100–101, the reachability relation; Section 6.2.1, pp. 139–140, the games.
