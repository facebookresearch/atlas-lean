# Repeated game with imperfect public monitoring

A finite stage game with public signals consists of a finite player set $N=\lbrace 1,\dots,n\rbrace$, nonempty finite action sets $A_i$ with $A=\prod_i A_i$, a finite set $Y$ of public signals, for each action profile $a\in A$ a probability distribution $\pi(\cdot\mid a)$ on $Y$, and for each player $i$ an ex post payoff function $r_i\colon A_i\times Y\to\mathbb{R}$. The expected stage payoff of player $i$ is $u_i(a)=\sum_{y\in Y}\pi(y\mid a)r_i(a_i,y)$; $u_i$ and $\pi(\cdot\mid\cdot)$ extend multilinearly to profiles $\alpha=(\alpha_1,\dots,\alpha_n)$ of independent mixed actions $\alpha_i\in\Delta(A_i)$.

In the repeated game with discount factor $\delta\in(0,1)$, the stage game is played in periods $t=0,1,2,\dots$. In each period the players choose actions simultaneously, a signal $y^t$ is drawn from $\pi(\cdot\mid a^t)$, and only $y^t$ becomes public. A public history of length $t$ is a sequence $(y^0,\dots,y^{t-1})\in Y^t$. A public strategy of player $i$ maps every public history to a mixed action in $\Delta(A_i)$. A profile $\sigma$ of public strategies gives player $i$ the expected average discounted payoff $(1-\delta)\sum_{t\ge 0}\delta^t\,\mathbb{E}_{\sigma}[u_i(a^t)]$, and after every public history $h$ it induces a continuation profile in the repeated game that starts after $h$.

## Sources

- Drew Fudenberg, David Levine, and Eric Maskin, "The Folk Theorem with Imperfect Public Information", *Econometrica* 62(5):997–1039, 1994, [doi:10.2307/2951505](https://doi.org/10.2307/2951505).
- George J. Mailath and Larry Samuelson, *Repeated Games and Reputations: Long-Run Relationships*, Oxford University Press, 2006, Chapter 9.
