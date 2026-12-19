# The curve in a discrete subinterval model

**Definition (The curve).** Let $(D, \le)$ be a discrete linear order and let $M = (I(D), \gamma)$ be a model of the [logic of subintervals](logic-of-subintervals.md) whose initial interval satisfies the [discrete-infinity orientation formula](subinterval-length-orientation-formulas.md) $\Phi_{\mathrm{orient}}^d$. Identify the initial locally finite fragment starting at the endpoint labeled $L$ with the positive integers $\mathbb{N}_{>0} = \{1, 2, 3, \dots\}$ (as established by [forcing infinite discrete models and orienting the initial natural-number fragment](subinterval-orientation-infinite-discrete.md)) so that $L$ holds at $[1, 1]$. Let $p, p_E, x, x'$ be four propositional variables. The quadruple $(p, p_E, x, x')$ is *the curve* in $M$ if all nine of the following conditions hold:

1. only point intervals are labeled with $x$ or $x'$, and the point interval $[3, 3]$ is labeled with $x$;
2. the interval $[1, 4]$ is labeled with $p$;
3. for all $i, j \in \mathbb{N}_{>0}$ with $i \le j$, if $[i, j]$ is labeled with $p$ and $[i, i]$ is labeled with neither $x$ nor $x'$, then $[i + 1, j + 1]$ is labeled with $p$;
4. every interval labeled with $p$ contains a subinterval labeled with $x$ or $x'$, and no interval labeled with $p$ marks its right endpoint with $x$ or $x'$;
5. every interval labeled with $p_E$ marks its right endpoint with $x$ or $x'$;
6. no subinterval of an interval labeled with $p$ contains both a subinterval labeled with $x$ and a subinterval labeled with $x'$;
7. for all $i, j \in \mathbb{N}_{>0}$ with $i \le j$, if $[i, j]$ is labeled with $p$ and $x$ (respectively, $x'$) marks the left endpoint of $[i, j]$, then $[i + 1, j + 1]$ is labeled with $p_E$;
8. for all $i, j \in \mathbb{N}_{>0}$ with $i \le j$, if $[i, j]$ is labeled with $p_E$, then $[i, j + 1]$ is labeled with $p$;
9. no other interval whose left endpoint lies in $\mathbb{N}_{>0}$ is labeled with $p$.

## Depends on

- [Logic of subintervals](logic-of-subintervals.md)
- [Length and orientation formulas in the logic of subintervals](subinterval-length-orientation-formulas.md)
- [Forcing infinite discrete models and orienting the initial natural-number fragment](subinterval-orientation-infinite-discrete.md)

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose printed page numbers are used: Section 4.2, Definition 4.4, pp. 16–17, and Figure 5, p. 17. The source writes $\mathbb{N}$ with 1-based indexing ($L$ at $[1, 1]$, p. 18 item (ii)), written $\mathbb{N}_{>0}$ here to avoid ambiguity with $0 \in \mathbb{N}$.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the unnumbered 10-page authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>): Section IV-B, Definition 4 and Figure 4 (an earlier variant called the *parabola* without $p_E$, starting at $[6, 6]$ and $[1, 10]$).
