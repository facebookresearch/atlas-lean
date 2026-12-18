# Trevisan–Sorkin–Sudan–Williamson: gadgets and linear programming

Trevisan, Sorkin, Sudan and Williamson showed that optimal gadgets between constraint families are found by linear programming, and combined optimal gadgets with Håstad's 3-bit PCP to obtain the inapproximability thresholds 16/17 for Max-Cut and 21/22 for Max-2SAT.

**Theorem (Trevisan–Sorkin–Sudan–Williamson, 2000).** Let $f$ be a nonconstant Boolean constraint on primary variables $x = (x_1, \ldots, x_k)$ and $\mathcal{G}$ a finite family of constraints. For $\alpha \ge 1$, an $\alpha$-gadget reducing $f$ to $\mathcal{G}$ is a finite collection of constraints $C_1, \ldots, C_r$ from $\mathcal{G}$, each applied to primary variables and auxiliary variables $y$, with nonnegative real weights $w_1, \ldots, w_r$, such that for every $x \in \{0,1\}^k$, writing $W(x, y) = \sum_j w_j C_j(x, y)$:

$$
f(x) = 1 \Rightarrow \max_{y} W(x, y) = \alpha, \qquad f(x) = 0 \Rightarrow \max_{y} W(x, y) \le \alpha - 1 ;
$$

it is strict if moreover $\max_y W(x, y) = \alpha - 1$ whenever $f(x) = 0$. Such gadgets need not exist (for example when every constraint of $\mathcal{G}$ is identically true, $W$ does not depend on $x$). For fixed finite $f$ and $\mathcal{G}$, with constraints applicable to arbitrary tuples of variables, a finite linear program decides whether an $\alpha$-gadget (respectively a strict one) exists for some $\alpha$, and if so computes one with the minimum possible $\alpha$, which is attained.

Using optimal gadgets from $\mathrm{E3LIN2}$ and Håstad's theorem that $\mathrm{E3LIN2}$ is $\mathrm{NP}$-hard to approximate beyond $1/2$, for every $\varepsilon > 0$ it is $\mathrm{NP}$-hard to approximate Max-Cut within a factor $16/17 + \varepsilon$ and Max-2SAT within a factor $21/22 + \varepsilon$, where an algorithm approximates a maximization problem within $\rho \le 1$ if it always outputs a solution of value at least $\rho$ times the optimum.

## Expansion

Following Section 3 of the source, fix a witness set $S \subseteq \{0,1\}^k$: $S = \{x : f(x) = 1\}$ for ordinary gadgets ($S \ne \varnothing$ since $f$ is nonconstant) and $S = \{0,1\}^k$ for strict gadgets. By Proposition 3.4 of the source, without loss of generality the auxiliary variables are indexed by the $2^{|S|}$ functions $g : S \to \{0,1\}$ (those $g$ that are coordinate projections coincide with the primary variables), and for each $a \in S$ the canonical witness is $y^{(a)}_g = g(a)$: any gadget can be converted into one of this form with the same $\alpha$, because for each $a \in S$ an optimal witness for $a$ assigns to every original auxiliary variable a value, and original auxiliary variables with the same values on all of $S$ can be identified. For strict gadgets, $S$ must contain the unsatisfying inputs too: identifying variables that agree only on witnesses of the satisfying inputs can lower $\max_y W(x, y)$ at an unsatisfying $x$. For example, with $f(x) = x$, the constraints $x$ and $C(x, y, z)$ (true iff $x = 1$ and $y = z$, or $x = 0$ and $y \ne z$) of unit weight form a strict $2$-gadget, but merging $y$ and $z$, which agree on the satisfying witness, leaves maximum $0$ instead of $1$ at $x = 0$. With $S$ fixed, the possible constraint applications form a finite list, and the gadget conditions become the linear program in the weights $w \ge 0$ and $\alpha$: minimize $\alpha$ subject to $W(a, y^{(a)}) = \alpha$ for every satisfying $a$; $W(x, y) \le \alpha$ for every satisfying $x$ and every auxiliary assignment $y$; $W(x, y) \le \alpha - 1$ for every unsatisfying $x$ and every $y$; and, for strict gadgets, $W(a, y^{(a)}) = \alpha - 1$ for every unsatisfying $a$. The program is infeasible exactly when no gadget of the given kind exists, and otherwise its optimum is attained because the feasible region is a polyhedron and $\alpha$ is bounded below (Corollaries 3.8 and 3.9 of the source).

Composition: apply strict gadgets to every equation of an $\mathrm{E3LIN2}$ instance with $m$ equations, the $i$-th equation receiving a strict $\alpha_i$-gadget according to its parity, on which Håstad's gap is at least $(1 - \delta)m$ versus at most $(1/2 + \delta)m$ satisfiable equations. For strict gadgets, if an assignment to the primary variables satisfies $t$ equations, the best auxiliary assignment gives total weight exactly $\sum_i(\alpha_i - 1) + t$. So the new optimum is at least $\sum_i(\alpha_i - 1) + (1 - \delta)m$ in the yes case and at most $\sum_i(\alpha_i - 1) + (1/2 + \delta)m$ in the no case. With the strict gadgets of the source (value $11$ for both parities for Max-2SAT, and values averaging $17/2$ over the two parities for Max-Cut, the two parities occurring equally often in the hard instances as in the source), the ratio $\bigl(\bar\alpha - 1/2\bigr)/\bar\alpha$ for the average gadget value $\bar\alpha$ gives $21/22$ and $16/17$ as $\delta \to 0$.

Key unstated prerequisites needed before this node is ready for formalization:

- Weighted constraint satisfaction problems and gap-preserving reductions.
- The normal form of gadgets with auxiliary variables indexed by functions on the witness set $S$ (Proposition 3.4), and the resulting linear program, including infeasibility (Corollaries 3.8–3.9).
- Håstad's $1/2 + \varepsilon$ inapproximability for $\mathrm{E3LIN2}$.

## Depends on

None.

## Proof depends on

- [MAX-3SAT is MAXSNP-complete](max-three-sat-maxsnp-complete.md)
- [Håstad: MAX-E3LIN-2 is NP-hard to approximate beyond 1/2](../long-code-and-hastad-tests/hastad-max-e3lin2-inapproximability.md)

## Sources

- L. Trevisan, G. B. Sorkin, M. Sudan and D. P. Williamson, "Gadgets, approximation, and linear programming", SIAM Journal on Computing 29(6) (2000), 2074–2097, [doi:10.1137/S0097539797328847](https://doi.org/10.1137/S0097539797328847) (definitions of $\alpha$-gadgets and strict gadgets, the linear-programming characterization of optimal gadgets (Section 3, Proposition 3.4 and Corollaries 3.8–3.9), and the inapproximability results for Max-Cut and Max-2SAT, with the gadget values used for them).
