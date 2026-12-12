# Accelerating a 1-variable-reducing cycle

The effect of any number of traversals of a 1-variable-reducing cycle, followed by part of one traversal, is described by an existential formula of Presburger arithmetic with divisibility that can be computed in polynomial time.

There is a polynomial-time algorithm that, given a [1-variable-reducing cycle](flat-counter-systems-with-one-variable-reducing-cycles.md) $\mathcal C = (X, Q, \Delta)$ and two of its control states $p$ and $q$, computes an [existential PAD formula](existential-presburger-arithmetic-with-divisibility.md) $\varphi_{p,q}(\bar x, \bar x')$ such that, for all $\mathbf v, \mathbf w \in \mathbb N^X$, $(p, \mathbf v) \to^*_{\mathcal C} (q, \mathbf w)$ holds if and only if $\varphi_{p,q}(\mathbf v, \mathbf w)$ is true.

## Depends on

- [Flat counter systems with 1-variable-reducing cycles](flat-counter-systems-with-one-variable-reducing-cycles.md)
- [Counter systems with Presburger transitions](counter-systems-with-presburger-transitions.md)
- [Existential Presburger arithmetic with divisibility](existential-presburger-arithmetic-with-divisibility.md)

## Proof depends on

None.

## Expansion

Let $y$ be the counter that the cycle lowers, and list the cycle as $q_0 = p, q_1, \dots, q_{n-1}$ with $q = q_i$. A run from $p$ to $q$ consists of some number of full traversals from $p$ back to $p$ followed by the simple path $q_0 \to \cdots \to q_i$. The reachability relation is therefore $\exists \bar z\, \bigl(\varphi_{p,p}(\bar x, \bar z) \wedge \psi(\bar z, \bar x')\bigr)$, where $\psi$ composes the $i$ transition formulas of that path, each with its own guard. One traversal leaves every counter other than $y$ unchanged and lowers $y$ by $M = a_0 + \sum_{z \ne y} a_z z$. Here $a_0$ is the number of $\mathrm{DEC}_y$ transitions in the cycle and $a_z$ the number of $\mathrm{SUB}_{y,z}$ transitions.

The full-cycle formula displayed in the source's proof, $M \mid (y - y') \wedge y' \le y \wedge \bigwedge_{x \ne y} x' = x$, omits the guards $z > 0$ of the $\mathrm{SUB}$ steps. For example, the regular-ordered equation $xay = yz$ has the control cycle $xay = yz \to axy = yz \to xay = yz$: subtract $x$ from $y$, then decrement $y$. At $x = 0$, $y = 1$ the displayed formula allows $y' = 0$ at the same state, although the first step is disabled. A correct formula separates zero traversals, $\bar x' = \bar x$, from positive ones. A positive traversal needs every subtracted counter $z$ to be positive, together with $y' < y$, $M \mid (y - y')$ and $x' = x$ for $x \ne y$. Once every subtracted counter is positive, each step lowers $y$, so $y' \ge 0$ already implies the guards $y > 0$ and $z \le y$ of all intermediate steps. This needs only polynomially many guard literals, so the formula is still computed in polynomial time. The source notes that the lemma is a special case of the acceleration of flat parametric counter automata by Bozga, Iosif and Lakhnech, with the counters other than $y$ as parameters.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 5.1 with Lemma 5.1 and its proof.
