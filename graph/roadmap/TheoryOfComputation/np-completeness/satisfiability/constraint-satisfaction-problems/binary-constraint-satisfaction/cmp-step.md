# Comparing the endpoints

Let $u$ and $w$ be natural numbers, $v$ a Boolean state and $S$
stack contents in which $U$ and $V$ hold exactly $u$ and $w$ copies of the counter unit and
$H_c$ and $S_c$ are empty. Then for some state $v'$, exactly $3 \min(u, w) + 3 + [u \ne w]$ steps
of the BINARY CSP emitter lead from label $\mathrm{cmp}$ with state $v$ and stacks $S$ to label
$\mathrm{rel}(e)$ with state $v'$ and the same stacks $S$, where $e$ is true exactly when $u = w$,
and $[u \ne w]$ is $1$ if $u \ne w$ and $0$ otherwise.
