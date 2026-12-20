# Kumar: every homogeneous polynomial lies in the border of top-fan-in d+1 depth-three circuits

Over $\mathbb{C}$, every homogeneous polynomial $P$ of degree $d$ in $n$ variables is a limit of polynomials computed by $\Sigma\Pi\Sigma$ circuits of top fan-in at most $d + 1$: there are $\Sigma\Pi\Sigma$ circuits $C_\varepsilon$ of top fan-in $d+1$, whose coefficients are rational functions of $\varepsilon$, with $C_\varepsilon \to P$ as $\varepsilon \to 0$. Moreover, fix $k$: if $P$ has an arithmetic circuit of size $s$ with $d \le s^k$, then for every $t \le d$, $P$ lies in the border of $\Sigma\Pi\Sigma$ circuits of top fan-in $s^{O(t)}$ and formal degree $s^{O(d/t)}$, where the constants in the $O$ depend only on $k$. By contrast, some homogeneous quadratics require top fan-in $\Omega(n)$ in exact depth-three circuits.

## Proof sketch

If $P = \sum_{i=1}^{r} \ell_i^d$ is a sum of powers of linear forms, then $\prod_{i=1}^{r}(1 + \varepsilon \ell_i^d) = 1 + \varepsilon P + O(\varepsilon^2)$, and each factor $1 + \varepsilon\ell_i^d$ factors into $d$ affine linear forms over $\mathbb{C}$ using roots of $-1/\varepsilon$; so $P = \lim \bigl(\prod - 1\bigr)/\varepsilon$ is a border sum of two products, after grouping, with top fan-in $2$ but large formal degree. Applying this to the Waring decomposition of the homogeneous components gives the first statement. For the tradeoff (Kumar's first proof of Theorem 1.5), drop the variables that do not occur, so that $s \ge n$, homogenise (Tavenas, Proposition 2: a homogeneous circuit of size $s(d+1)^2$, which is $s^{O(1)}$ since $d \le s^k$), and run the homogeneous depth-four reduction of the linked page with bottom degree $a = \lceil d/t \rceil$ in place of $\sqrt{d}$ (the same top-down cutting; Tavenas's Lemma 3 gives homogeneous $\Sigma\Pi^{[15b]}\Sigma\Pi^{[d/b]}$ circuits for every $b < d$): $P$ becomes a homogeneous $\Sigma^{[T]}\Pi^{[O(d/a)]}\Sigma\Pi^{[a]}$ circuit with $T = s^{O(d/a)}$ and each bottom polynomial a sum of $n^{O(a)}$ monomials. The first statement approximates each bottom $\Sigma\Pi^{[a]}$ subcircuit by a $\Sigma\Pi\Sigma$ circuit of top fan-in $a + 1$ and formal degree $n^{O(a)}$, and expanding the products at the second level gives a border $\Sigma\Pi\Sigma$ circuit of top fan-in $T\,(a+1)^{O(d/a)}$ and formal degree $O(d/a)\,n^{O(a)}$, which are the stated $s^{O(t)}$ and $s^{O(d/t)}$. The depth-four reduction and Fischer's identity hold over every field of characteristic $0$, $\mathbb{C}$ included.

## Remarks

Kumar prints Theorem 1.5 with no relation between $s$ and $d$: "Let $P \in \mathbb{C}[x]$ be a homogeneous polynomial of degree $d$ which is computable by an arithmetic circuit of size $s$. Then, for every $t \in [d]$, there is a $\Sigma\Pi\Sigma$ circuit $C_t \in \mathbb{C}(\varepsilon)[x]$ of top fan-in at most $s^{O(t)}$ and formal degree $s^{O(d/t)}$ such that $C_t \equiv P + \varepsilon Q$, where $Q \in \mathbb{C}[\varepsilon, x]$ and every monomial with a non-zero coefficient in $Q$ has degree strictly greater than $d$." As printed it fails (see the Expansion); both of Kumar's proofs give it when $d \le s^{O(1)}$, the form stated above.

## Expansion

Derived here, not stated by the source: the printed form of Theorem 1.5 fails without a bound on $d$. The polynomial $x^{2^{s-1}}$ has a circuit of size $s$ with $n = 1$ ($s - 1$ repeated squarings), so $d = 2^{s-1}$; at $t = d$ the printed bound asks for formal degree $s^{O(1)}$, but any $C_t = P + \varepsilon Q$ has formal degree at least $d = 2^{s-1}$.

## Depends on

- [Arithmetic circuit](../arithmetic-circuits/arithmetic-circuit.md)
- [Depth-four circuit presentation](homogeneous-depth-four.md)
- [Polynomial of a depth-four circuit](polynomial-of-a-depth-four-circuit.md)
- [Depth-four circuits with bounded factor degree](depth-four-circuits-with-bounded-factor-degree.md)
- [Formal degree of a depth-three presentation](depth-three-formal-degree.md)

## Proof depends on

- [Agrawal–Vinay–Koiran–Tavenas reduction to depth four](agrawal-vinay-tavenas.md)
- [Fischer's identity: products of variables as sums of powers of linear forms](fischer-identity.md)

## Sources

- M. Kumar, "On the power of border of depth-3 arithmetic circuits", ACM Transactions on Computation Theory 12 (2020), arXiv:1804.03303 (Theorems 1.2 and 1.5; first proof of Theorem 1.5).
- S. Tavenas, "Improved bounds for reduction to depth 4 and depth 3", MFCS (2013); Information and Computation 240 (2015) 2-11; arXiv:1304.5777 (Proposition 2, Lemma 3 and the proof of Theorem 1).
