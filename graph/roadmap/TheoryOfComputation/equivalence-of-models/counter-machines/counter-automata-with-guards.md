# Counter automata with guards and their reachability problem

For a natural number $n$, an *$n$-counter automaton* is a triple $\Gamma = (L, \delta, l_0)$ of a finite set $L$ of locations, a finite set $\delta$ of transitions and an initial location $l_0 \in L$. A transition $(l, \vec w, \vec g, l')$ leads from the location $l$ to the location $l'$; its weights $\vec w = (w_1, \dots, w_n) \in \mathbb Z^n$ change the counters, and its guards $\vec g = (g_1, \dots, g_n)$ give, for each counter $i$, a lower bound $g_i[lo] \in \mathbb N$ and an upper bound $g_i[up] \in \mathbb N \cup \{\omega\}$, where $\omega$ stands for no upper bound.

A *finite run* of $\Gamma$ is a triple $(k, \mu_1, \mu_2)$ of a natural number $k$ and maps $\mu_1 : \{0, \dots, k\} \to L$ and $\mu_2 : \{0, \dots, k\} \to \mathbb Z^n$ such that $\mu_1(0) = l_0$, $\mu_2(0) = (0, \dots, 0)$, and for every $j < k$, writing $\mu_2(j) = (c_1, \dots, c_n)$ and $\mu_2(j + 1) = (c'_1, \dots, c'_n)$, some transition $(\mu_1(j), \vec w, \vec g, \mu_1(j + 1)) \in \delta$ satisfies $g_i[lo] \le c_i \le g_i[up]$ and $c'_i = c_i + w_i$ for every counter $i$, where $c_i \le \omega$ always holds. The run with $k = 0$ stays at $l_0$ with all counters $0$.

The *reachability problem* for $n$-counter automata asks, given an $n$-counter automaton $\Gamma = (L, \delta, l_0)$ and a location $t \in L$, whether some finite run $(k, \mu_1, \mu_2)$ of $\Gamma$ ends in $t$ with all counters $0$, that is, $\mu_1(k) = t$ and $\mu_2(k) = (0, \dots, 0)$.

The source does not say that $\delta$ is finite; the page requires it, since an automaton is an input of the reachability problem.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, "Careful autonomous agents in environments with multiple common resources", in *Proceedings of the Second Workshop on Agents and Robots for reliable Engineered Autonomy (AREA 2022)*, Electronic Proceedings in Theoretical Computer Science 362, pp. 3–14, 2022, doi:10.4204/EPTCS.362.3; read as arXiv:2207.09707v1, the proceedings' typeset version with its page numbers: Section 3.1, multi-counter automata, finite runs and the reachability problem (p. 8).
