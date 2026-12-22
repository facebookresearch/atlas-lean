# Term encoding of a sequence of machine moves

Let $A$ be a finite alphabet, whose letters are regarded as constants, with a distinguished blank symbol $\square$. Let $\mathcal M\subseteq A^*\times A^*$ be a specified set of move pairs, where $A^*$ is the set of finite strings over $A$ and each $(u,v)\in\mathcal M$ satisfies $\bigl||u|-|v|\bigr|\le 1$, with $|u|$ denoting string length. In the machine encoding, $A$ contains the states, input letters, and blank, and $\mathcal M$ is the set of configuration–successor pairs. The first string describes a configuration by inserting the state before the scanned position in the tape word, and the second describes its successor. The final move pairs the single-letter final state with the empty string.

Introduce a distinct constant $c_{ab}$ for each ordered pair $(a,b)\in A^2$, two distinct constants $c_w,c_t$, and two distinct binary symbols $f_w,f_t$, all fresh over $A$. Let $\Sigma_{\mathrm{mv}}$ consist of the pair constants and these four list symbols. To encode a move pair, append a blank to the shorter string if the lengths differ, then replace each aligned pair of letters $(a,b)$ by $c_{ab}$, in order. For any finite string of constants other than $c_w$, define its word term recursively by $[\varepsilon]_w=c_w$ and $[a u]_w=f_w(a,[u]_w)$, where $\varepsilon$ is the empty string and $a u$ is concatenation. For a sequence of $k\ge 0$ moves from $\mathcal M$ with encoded strings $w_1,\ldots,w_k$ in that order, put $T_{k+1}=c_t$ and $T_i=f_t([w_i]_w,T_{i+1})$ for $1\le i\le k$, working backward from $k$ to $1$. An $\mathcal M$-move-train is a ground term $T_1$ obtained in this way. The empty sequence gives $c_t$; consecutive moves need not share a configuration.

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)

## Proof depends on

None.

## Sources

- J. Levy and M. Veanes, "On the undecidability of second-order unification", Information and Computation 159(1–2):125–150 (2000), doi:10.1006/inco.2000.2877, Section 6 and Section 6.2, move, word, and move-train definitions (authors' copy, pp. 17–18).
