# Turing machines with a left-end marker and their computation from the empty tape

A *Turing machine with a left-end marker* is a tuple $\mathcal A = (Q, \Sigma, q_0, q_f, \delta_{\mathcal A})$, where the set $Q$ of *states* is finite, with an *initial state* $q_0 \in Q$ and a *halt state* $q_f \in Q$, $\Sigma$ is a finite *tape alphabet* with a *blank* $\sqcup \in \Sigma$, and

$$
\delta_{\mathcal A} : (Q \setminus \{q_f\}) \times (\Sigma \cup \{\triangleright\}) \to Q \times (\Sigma \cup \{\mathsf l, \mathsf r\})
$$

is the *transition function*. Here $\triangleright \notin \Sigma$ is the *marker* of the leftmost cell, and $\mathsf l, \mathsf r \notin \Sigma$ are two further symbols. In a state $q \ne q_f$, reading a symbol $s$, the value $\delta_{\mathcal A}(q, s)$ is a pair $(q', s')$ with $s' \in \Sigma$, which tells the machine to replace the scanned symbol by $s'$, or a pair $(q', \mathsf l)$ or $(q', \mathsf r)$, which tells it to shift the head by one cell to the left or to the right; in each case the machine then passes to the state $q'$. It is required that $\delta_{\mathcal A}(q, \triangleright) = (q', \mathsf r)$ for some $q' \in Q$, for every $q \ne q_f$: at the leftmost cell the machine moves right.

A *configuration* is a sequence $C = (C(0), C(1), C(2), \dots)$ of cell contents, all but finitely many of them equal to $\sqcup$, such that either

- $C(0) = \triangleright$, exactly one cell $C(i)$ with $i \ge 1$ holds a pair $(q, s) \in Q \times \Sigma$, and every other cell $C(j)$ with $j \ge 1$ holds a symbol of $\Sigma$; or
- $C(0) = (q, \triangleright)$ for some $q \in Q$, and every cell $C(j)$ with $j \ge 1$ holds a symbol of $\Sigma$.

The cell holding a pair is the *active cell*, and the state in that pair is the *current state*. If the active cell is cell $i$, holding $(q, s)$ with $q \ne q_f$, the *successor* of $C$ agrees with $C$ except at the following cells:

- if $\delta_{\mathcal A}(q, s) = (q', s')$ with $s' \in \Sigma$, cell $i$ holds $(q', s')$;
- if $\delta_{\mathcal A}(q, s) = (q', \mathsf l)$, cell $i$ holds $s$ and cell $i - 1$ holds $(q', C(i - 1))$;
- if $\delta_{\mathcal A}(q, s) = (q', \mathsf r)$, cell $i$ holds $s$ and cell $i + 1$ holds $(q', C(i + 1))$.

A left move never starts at cell $0$, since there $s = \triangleright$.

The *computation of $\mathcal A$ with empty input* is the sequence $(C_n \mid n < H)$ of configurations with $C_0 = ((q_0, \triangleright), \sqcup, \sqcup, \dots)$ and $C_{n+1}$ the successor of $C_n$, where $H = n + 1$ for the least $n$ such that some cell of $C_n$ holds a pair $(q_f, s)$, and $H = \omega$ if there is no such $n$. Write $C_n(m)$ for cell $m$ of $C_n$. The machine $\mathcal A$ *halts with empty input* if $H < \omega$, and *diverges with empty input* if $H = \omega$.

The source writes £ for the marker. It describes the three kinds of transitions without spelling out the successor configuration, which the page spells out as above.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909; read as arXiv:1604.03515v5, <https://arxiv.org/abs/1604.03515v5>, whose page numbers are used: §4.2, the Turing machines, their configurations and their computation with empty input, pp. 14–15.
