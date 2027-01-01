# Reset vector addition systems with final-state acceptance

A **reset vector addition system with states** (reset VASS) consists of a finite state set $Q$, a finite alphabet $\Sigma$, a number of counters $d\in\mathbb N$, an initial state $q_0\in Q$, a set of final states $F\subseteq Q$, and a finite set of edges of the form $(q,w,i,o,q')$. Here $q,q'\in Q$, $w\in\Sigma^*$, $1\leq i\leq d$, and $o\in\{-1,0,1,\mathsf r\}$. The natural numbers include $0$; if $d=0$, no edge of this form is available.

A configuration is $(q,x)$ with $q\in Q$ and $x\in\mathbb N^d$. An edge from $q$ to $q'$ reads $w$ and leaves all coordinates other than $i$ unchanged. If $o\in\{-1,0,1\}$ it replaces $x_i$ by $x_i+o$, and is enabled only when that quantity is nonnegative. If $o=\mathsf r$, it sets $x_i$ to $0$ regardless of its old value.

The language consists of the concatenations of the labels of all finite runs from $(q_0,0^d)$ to a configuration $(q,x)$ with $q\in F$, where $0^d$ denotes the zero vector. Edges may have the empty word as label, and a run with no edges accepts the empty word if $q_0\in F$. The final counter vector is unrestricted. Write $\mathcal R$ for the class of languages presented by such systems.

## Sources

- R. S. Thinniyam and G. Zetzsche, [Regular Separability and Intersection Emptiness are Independent Problems](https://arxiv.org/html/1908.04038v1), FSTTCS 2019, [published proceedings version](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51). ArXiv:1908.04038v1, Section 4, “Reset Vector Addition Systems” before Theorem 4.1.
