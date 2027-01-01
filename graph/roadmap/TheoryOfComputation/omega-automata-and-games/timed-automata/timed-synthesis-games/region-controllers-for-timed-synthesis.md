# Region controllers for timed synthesis

Let $A$ and $B$ be finite action alphabets. In round $i\ge 1$ Player I chooses $a_i\in A$ and a real timestamp $t_i\ge t_{i-1}$, with $t_0=0$. Player II immediately chooses $b_i\in B$. Player I wins precisely when the infinite sequence of triples $(a_i,b_i,t_i)$ belongs to a given timed language $W$. Timestamps need not tend to infinity.

The input specifying $W$ is a nondeterministic timed Büchi automaton over $A\times B$, possibly with silent transitions. Clocks start at zero, advance with time and can be reset to zero. Guards are Boolean combinations of comparisons of a clock or a difference of clocks with an integer. An accepting run visits final locations infinitely often. Erasing silent events must leave the infinite play, with visible timestamps unchanged.

Fix nonnegative integers $k,m$ and a set $X$ of $k$ clocks. Two valuations belong to the same region in $\operatorname{Reg}(X,m)$ if they satisfy the same guards with constants of absolute value at most $m$. Write $[v]$ for the region of $v$.

A $(k,m)$-controller for Player II is a deterministic timed automaton with outputs, in region form. It has a finite memory set $L$, initial memory $\ell_0$, zero initial valuation $v_0$ and a total update function

$$
D:L\times A\times\operatorname{Reg}(X,m)\longrightarrow L\times B\times 2^X.
$$

Set $u_i=v_{i-1}+(t_i-t_{i-1})$ by advancing every clock. If $D(\ell_{i-1},a_i,[u_i])=(\ell_i,b_i,Y_i)$, the reply is $b_i$ and $v_i$ is $u_i$ with the clocks in $Y_i$ reset to zero.

A controller wins if every play following its updates lies outside $W$. Given $A,B,W$, the synthesis question asks whether Player II has a winning controller. The $(k,m)$ problem fixes both bounds. The $k$ problem fixes the clock bound but allows any finite $m$. Unrestricted synthesis allows any finite $k$ and $m$.

## Depends on

- [Clock Valuation](../clock-valuation.md)
- [Shift](../shift.md)
- [Reset](../reset.md)
- [Timed Büchi automata and timed regular languages](../timed-buchi-automata.md): the acceptance condition; the timestamp, guard and silent-transition conventions here are as specified above.

## Proof depends on

None.

## Sources

- L. Clemente, S. Lasota and R. Piórkowski, [*Timed Games and Deterministic Separability*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol168-icalp2020/LIPIcs.ICALP.2020.121/LIPIcs.ICALP.2020.121.pdf), ICALP 2020, LIPIcs 168, §2, pp. 121:4–5 (timed words, guards, regions and automata), §3, p. 121:6, (1)–(2) and the controller update and synthesis problems.
