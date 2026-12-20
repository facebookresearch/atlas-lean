# Timed automata with reset-point semantics

Fix a finite alphabet $\Sigma$. A timed word is a finite sequence $(a_1,t_1)\cdots(a_n,t_n)$ with $a_i\in\Sigma$ and real timestamps $0\le t_1\le\cdots\le t_n$. The empty word is included; events may occur at time zero or share a timestamp. Write $T(\Sigma)$ for these words.

A nondeterministic timed automaton has finite sets $X$ of clocks and $P$ of locations, sets $I,F\subseteq P$ of initial and final locations, and finitely many rules $(p,a,\varphi,Y,q)$. Here $p,q\in P$, $a\in\Sigma$, and $Y\subseteq X$. The guard $\varphi$ is a Boolean combination (including true and false) of comparisons $x\sim z$ and $x-y\sim z$, with $x,y\in X$, $z\in\mathbb Z$ and $\sim$ one of $=,<,\le,>,\ge$. Every rule consumes a letter; there are no silent transitions.

A configuration $(p,r,s)$ stores the current time $s\ge0$ and the last reset time $0\le r(x)\le s$ of each clock. Initially $p\in I$, $s=0$ and all reset times are zero. On input $(a,t)$ with $t\ge s$, the rule above may be taken when the valuation $x\mapsto t-r(x)$ satisfies $\varphi$. The new location is $q$, the new time is $t$, and precisely the clocks in $Y$ have their reset times set to $t$; the others retain theirs. The language $L(A)\subseteq T(\Sigma)$ of an automaton $A$ consists of the words admitting a run from an initial configuration to a location in $F$.

## Depends on

- [Clock valuation](../../clock-valuation.md)

## Proof depends on

None.

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, [“Determinisability of register and timed automata”](https://arxiv.org/pdf/2104.03690v4), *Logical Methods in Computer Science* 18(2), article 9 (2022), §5, pp. 9:16–9:17, (5.1)–(5.2) and “Reset-point semantics.”
