# Two-way tapes and head moves

A *direction* is one of $L$, $N$, $R$, with displacement $\delta(L)=-1$, $\delta(N)=0$ and $\delta(R)=1$.

A *two-way tape* over a set $A$ is a pair $w=(\mathrm{pos},\mathrm{sym})$ of a head position $\mathrm{pos}\in\mathbb Z$ and a contents map $\mathrm{sym}:\mathbb Z\to A$. Every cell of $\mathbb Z$ holds a symbol of $A$, so the tape is two-way infinite and carries no distinguished empty cells. The *scanned symbol* of $w$ is $\mathrm{see}(w)=\mathrm{sym}(\mathrm{pos})$, and for $a\in A$ the *constant tape* $\mathrm{init}(a)$ is the tape with $\mathrm{pos}=0$ and $\mathrm{sym}(i)=a$ for every $i\in\mathbb Z$.

A *write-move* over $A$ is a pair $m=(a,d)$ of a symbol $a\in A$ and a direction $d$. *Performing* $m$ on $w$ first writes $a$ in the scanned cell and then moves the head: the result is the tape whose position is $\mathrm{pos}+\delta(d)$ and whose contents send $\mathrm{pos}$ to $a$ and every other $i$ to $\mathrm{sym}(i)$. The cell written is the one scanned before the move, so a write-move with direction $N$ changes the scanned cell and nothing else.

## Depends on

None.

## Proof depends on

None.

## Sources

- OpenAI, [directions and their displacements](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L11-L22) and [two-way tapes and write-moves](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L76-L90), in `lean/ComparatorChallenges/OneTapeSpace.lean` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
