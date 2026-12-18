# Languages of reset vector addition systems with states

A reset vector addition system with states (reset VASS) has a finite state set $Q$, a finite input
alphabet $\Sigma$, $n\in\mathbb N$ counters, an initial state $q_0$, a set $F\subseteq Q$ of final
states and finitely many edges. An edge $(p,w,i,x,q)$ reads $w\in\Sigma^*$, moves from $p$ to $q$,
and acts on counter $i\in\{1,\ldots,n\}$. The action $x$ is one of $-1,0,+1$ or reset: add the
indicated number, provided the result is nonnegative, or set the counter to zero. All other counters
keep their values.

The system starts in $q_0$ with all counters zero. The language consists of the concatenated labels
of finite paths ending in $F$, with no test on the final counter values. An edge may read the empty
word. Write $\mathcal R$ for the class of languages so presented.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, §4, “Reset Vector Addition Systems”, p. 51:5.
