# END-OF-METERED-LINE: an END-OF-THE-LINE instance with a meter whose miscounts are solutions

**END-OF-METERED-LINE (EOML).** Let $n \ge 0$, let $S, P : \{0,1\}^n \to \{0,1\}^n$ be maps and let $V : \{0,1\}^n \to \{0,1,\dots,2^n\}$ be a meter, with $P(0^n)=0^n\ne S(0^n)$ and $V(0^n)=1$ (an [END-OF-METERED-LINE instance](instance.md)). A string $x \in \{0,1\}^n$ is a solution when one of the following holds:

1. in the [END-OF-THE-LINE graph](../../../computational-complexity/reductions-and-completeness/completeness-other-classes/ppad-and-the-end-of-the-line-problem/adj.md) of $S$ and $P$, $x$ has no outgoing edge (equivalently $P(S(x))\ne x$), or $x\ne0^n$ and $x$ has no incoming edge (equivalently $S(P(x))\ne x$);
2. $x\ne0^n$ and $V(x)=1$ (a second vertex claiming to be the start);
3. $V(x)>0$ and $V(S(x))-V(x)\ne1$, or $V(x)>1$ and $V(x)-V(P(x))\ne1$, with differences taken in the integers (a miscount).

The intended meter is an odometer for the line from $0^n$ ($V(x)=i$ exactly when $x=S^{i-1}(0^n)$); this is not a hypothesis, and every witnessed deviation is a solution.

In the source, $S$, $P$ and $V$ are given as Boolean circuits; their evaluations are maps as above. Every instance has a solution ([END-OF-METERED-LINE is total](exists-is-solution.md)).

## Sources

- Pavel Hubáček and Eylon Yogev, "Hardness of Continuous Local Search: Query Complexity and Cryptographic Lower Bounds", SODA (2017) and SIAM Journal on Computing (2020), ECCC TR16-063, Definition 4.1.
