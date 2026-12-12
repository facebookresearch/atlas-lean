# Correa–Schulz–Stier-Moses: price of anarchy of nonatomic congestion games with nonseparable cost maps

For nonatomic congestion games whose resource costs form a continuous monotone, possibly nonseparable, cost map, a single parameter β of the class of cost maps bounds the price of anarchy by 1/(1 − β) and gives a matching pseudo-approximation; symmetric positive semidefinite affine maps have β ≤ 1/4.

**Theorem (Correa, Schulz and Stier-Moses, 2008).** A nonatomic congestion game has a finite set $A$ of resources and $k$ player types; type $i$ is a continuum of mass $n_i > 0$ choosing among strategies $S \in \mathcal S_i$, each a set of resources consuming resource $a \in S$ at rate $r_{a,S} > 0$. A strategy distribution $x = (x_S)$ with $x_S \ge 0$ and $\sum_{S \in \mathcal S_i} x_S = n_i$ induces utilization rates $x_a = \sum_i \sum_{S \in \mathcal S_i : a \in S} r_{a,S} x_S$, and the resource costs are given by a cost map $c : \mathbb R^A_{\ge 0} \to \mathbb R^A_{\ge 0}$ that is continuous and monotone, $\langle c(x) - c(y), x - y \rangle \ge 0$, but need not be separable. A player using $S$ pays $c_S(x) = \sum_{a \in S} r_{a,S} c_a(x)$; an equilibrium $x^{\mathrm{eq}}$ is a strategy distribution in which every used strategy of a type has minimum cost among that type's strategies, and the social cost is $C(x) = \langle c(x), x \rangle$. For a cost map $c$ and $v \in \mathbb R^A_{\ge 0}$ put

$$
\beta(c, v) = \sup_{x \in \mathbb R^A_{\ge 0}} \frac{\langle c(v) - c(x), x \rangle}{\langle c(v), v \rangle}, \qquad \beta(\mathcal C) = \sup_{c \in \mathcal C,\, v \ge 0} \beta(c, v),
$$

with the convention $0/0 = 0$, for a class $\mathcal C$ of continuous monotone cost maps; monotonicity gives $\beta(\mathcal C) \le 1$. Let $x^{\mathrm{eq}}$ be an equilibrium of a game whose cost map lies in $\mathcal C$.

1. If $\beta(\mathcal C) < 1$ and $x^{\mathrm{opt}}$ minimizes $C$ over all strategy distributions, then $C(x^{\mathrm{eq}}) \le (1 - \beta(\mathcal C))^{-1} C(x^{\mathrm{opt}})$.
2. If $y^{\mathrm{opt}}$ minimizes the social cost of the same game with every mass $n_i$ multiplied by $1 + \beta(\mathcal C)$, then $C(x^{\mathrm{eq}}) \le C(y^{\mathrm{opt}})$.
3. For affine cost maps $c(x) = Mx + b$ with $b \ge 0$ and $M$ symmetric positive semidefinite, $\beta(c, v) \le 1/4$, so every equilibrium costs at most $4/3$ times the optimum.
4. If $\mathcal C$ is closed under $c \mapsto c - c(0)$ and the cost map satisfies $c(0) \ge \eta\, c(x^{\mathrm{eq}})$ coordinatewise for some $0 \le \eta < 1$, then 1 and 2 hold with $\beta(\mathcal C)$ replaced by $(1 - \eta)\beta(\mathcal C)$.

## Expansion

Monotonicity and continuity give existence of equilibria, and every equilibrium satisfies the variational inequality $\langle c(x^{\mathrm{eq}}), x^{\mathrm{eq}} - x \rangle \le 0$ for every feasible utilization vector $x$. The definition of $\beta$ gives, for every nonnegative $x$, the key inequality $\langle c(x^{\mathrm{eq}}), x \rangle = \langle c(x), x \rangle + \langle c(x^{\mathrm{eq}}) - c(x), x \rangle \le C(x) + \beta(\mathcal C)\, C(x^{\mathrm{eq}})$. For 1, combine it with the variational inequality at $x = x^{\mathrm{opt}}$. For 2, the scaled vector $y^{\mathrm{opt}}/(1 + \beta(\mathcal C))$ is feasible for the original game, so $C(x^{\mathrm{eq}}) = (1 + \beta)\langle c(x^{\mathrm{eq}}), x^{\mathrm{eq}} \rangle - \beta C(x^{\mathrm{eq}}) \le \langle c(x^{\mathrm{eq}}), y^{\mathrm{opt}} \rangle - \beta C(x^{\mathrm{eq}}) \le C(y^{\mathrm{opt}})$. For 3, the numerator is $\langle M(v - x), x \rangle$, a concave quadratic in $x$ maximized at $x = v/2$ with value $\frac14 \langle Mv, v \rangle \le \frac14 \langle c(v), v \rangle$. For 4, write $c = m + c(0)$ with $m \in \mathcal C$; the hypothesis gives $\langle c(x^{\mathrm{eq}}), x^{\mathrm{eq}} \rangle \ge \langle m(x^{\mathrm{eq}}), x^{\mathrm{eq}} \rangle / (1 - \eta)$, so $\beta(c, x^{\mathrm{eq}}) \le (1 - \eta)\beta(\mathcal C)$.

For separable costs $c_a(x) = c_a(x_a)$ the parameter reduces to the per-resource quantity $\beta(c_a, v_a)$, and $(1 - \beta)^{-1}$ is the Pigou bound of the class of latency functions; that separable case is the content of the linked bound for nonatomic routing. The bounds of item 4, and hence of items 1 and 2, are tight for separable costs: the source exhibits a two-link instance carrying $v$ units, with one constant cost $c(v)$ and one cost $\eta c(v) + (1 - \eta) c(x)$, where $(c, v)$ attains the supremum defining $\beta(\mathcal C)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Nonatomic congestion games with consumption rates, continuous monotone nonseparable cost maps, and the variational inequality satisfied by their equilibria.
- Existence of equilibria for continuous monotone cost maps on the compact convex set of feasible strategy distributions.
- The parameter $\beta(c, v)$ for nonseparable cost maps and its reduction to the per-resource Pigou parameter for separable costs.

## Depends on

- [The Pigou bound bounds the price of anarchy of nonatomic routing](selfish-routing-bounds-and-pricing/the-pigou-bound-bounds-the-price-of-anarchy-of-nonatomic-routing.md)
- [Variational inequality for Wardrop equilibria](cost-le-sum-latency-mul-edge-flow.md)
- [Existence of Wardrop equilibria](exists-is-wardrop.md)

## Proof depends on

- [The Pigou bound bounds the price of anarchy of nonatomic routing](selfish-routing-bounds-and-pricing/the-pigou-bound-bounds-the-price-of-anarchy-of-nonatomic-routing.md)
- [Variational inequality for Wardrop equilibria](cost-le-sum-latency-mul-edge-flow.md)
- [Existence of Wardrop equilibria](exists-is-wardrop.md)

## Sources

- José R. Correa, Andreas S. Schulz and Nicolás E. Stier-Moses, "A geometric approach to the price of anarchy in nonatomic congestion games", *Games and Economic Behavior* 64(2), 2008, 457–469, [https://doi.org/10.1016/j.geb.2008.01.001](https://doi.org/10.1016/j.geb.2008.01.001) (main theorems on nonseparable cost functions, stated in the abstract).
- José R. Correa, Andreas S. Schulz and Nicolás E. Stier-Moses, "A geometric approach to the price of anarchy in nonatomic congestion games", authors' version, Columbia Business School, [https://business.columbia.edu/sites/default/files-efs/pubfiles/1568/cong.pdf](https://business.columbia.edu/sites/default/files-efs/pubfiles/1568/cong.pdf) (Section 2 for the model and the variational inequality (1); Section 4 for the definition of $\beta(c, v)$, Lemma 4.1, Theorem 4.2 and the symmetric affine example; Section 4.1 for separable costs; Section 4.2, Theorem 4.5 and Figure 5 for limited congestion and tightness).
