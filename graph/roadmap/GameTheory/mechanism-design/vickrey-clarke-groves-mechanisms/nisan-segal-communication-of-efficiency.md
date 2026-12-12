# Nisan–Segal: efficient allocation requires revealing supporting prices

Every communication protocol that finds an efficient allocation must reveal supporting personalized prices; hence allocating L items needs at least 2^L − 1 real numbers for general valuations, beating the bundled auction needs exponentially many bits, and submodular valuations still need exponential communication.

**Theorem (Nisan and Segal, 2006).** In an allocation problem, $N$ agents with private utilities $u_i : K \to \mathbb R$ over a set $K$ of allocations communicate so as to verify an allocation in a set $F(u)$. A *nondeterministic protocol* $\langle M, \mu, h\rangle$ consists of a message set $M$, a message correspondence $\mu$ with $\mu(u) = \bigcap_i \mu_i(u_i)$ nonempty for every state $u$ (each agent accepts or rejects a message using only its own type), and an outcome map $h : M \to K$; it *realizes* $F$ if $h(m) \in F(u)$ whenever $m \in \mu(u)$. Every deterministic protocol is a nondeterministic protocol whose messages are its transcripts, so every lower bound below applies to deterministic protocols; the communication burden is $\log_2 |M|$ bits (worst case) for discrete messages and the metric dimension of $M$ for real-valued messages. A pair $(p, k)$ of personalized prices $p \in \mathbb R^{N \times K}$ and an allocation $k$ is a *price equilibrium* in state $u$ if $u_{ik} - p_{ik} \ge u_{ik'} - p_{ik'}$ for all $i, k'$ and $\sum_i p_{ik} \ge \sum_i p_{ik'}$ for all $k'$. In the *combinatorial allocation problem*, $L$ items are allocated among $N$ agents, $u_{ik} = v_i(k^{-1}(i))$, and $V_{\mathrm{gen}}$ is the class of valuations $v : 2^L \to \mathbb R$ with $v(\emptyset) = 0$, $v$ monotone, and $v(L) = 0$ or $v(L) \in [\delta, 1]$ for a fixed $\delta > 0$; an allocation rule realizes approximation ratio $r$ if it always selects an allocation of surplus at least $r$ times the maximum surplus. Then:

1. a protocol realizes the efficient allocation rule if and only if there is an assignment $p : M \to \mathbb R^{N \times K}$ of prices to messages such that, for every state $u$ and every $m \in \mu(u)$, $(p(m), h(m))$ is a price equilibrium in $u$; in this sense every efficient protocol *reveals* supporting prices, without having to announce them;
2. with general valuations, every efficient protocol has a message space of dimension at least $2^L - 1$;
3. with general valuations and two agents (or $N \ge 2$ agents, the others having zero valuations), every protocol realizing an approximation ratio higher than $\frac12$ communicates at least $\binom{L}{\lfloor L/2 \rfloor}$ bits;
4. with general valuations, realizing an approximation ratio higher than $\frac1N$ requires at least $\ln 2 \cdot \exp\big(L/(2N^2) - 2\ln N\big)$ bits, while selling all items as one bundle to the highest bidder realizes ratio $\frac1N$;
5. with submodular valuations (two agents), every efficient protocol has a message space of dimension at least $\binom{L}{L/2} - 1$, and realizing an approximation ratio higher than $1 - \frac{1}{2L}$ requires at least $\binom{L}{L/2} - 1$ bits ($L$ even), so no fully polynomial approximation scheme in $L$ exists.

Randomized protocols are not considered, apart from an average-case statement: for suitable distributions over valuations, achieving a $\frac1N + \varepsilon$ fraction of the maximum expected surplus requires an expected number of bits at least $c \exp\big(L/(2N^2) - 5\ln N\big)$ for a fixed $c > 0$.

## Expansion

Item 1's "if" direction is the first welfare theorem: summing the agents' inequalities and the seller's inequality shows that $h(m)$ maximizes surplus. For "only if", given a message $m$ with $\hat k = h(m)$, set $p_{ik}(m) = \sup_{u_i \in \mu_i^{-1}(m)} (u_{ik} - u_{i\hat k})$; privacy preservation makes $\mu^{-1}(m)$ a product set, and efficiency of $\hat k$ on that rectangle gives the seller's inequality. For a fooling set of states in which the two agents' valuations are dual, $\tilde v(S) = v(L) - v(L \setminus S)$, every allocation is efficient and the supporting prices determine the state, so efficient protocols need distinct messages on distinct states (Proposition 2, Corollary 1). Items 2 and 3 apply this to all general valuations and to the $0$–$1$ valuations that vanish below $L/2$ and equal $1$ above it, whose number is at least $\binom{L}{L/2}$; approximation is reduced to exact efficiency on a discretized problem (Proposition 3).

Item 4 instead reduces from a set-packing problem in which each agent holds a collection of subsets of the items, proved in the appendix of the source. For submodular valuations duals are not submodular, so item 5 uses a restricted class of valuations on which every efficient allocation splits the items evenly and a quasi-dual valuation stays in the class.

Key unstated prerequisites needed before this node is ready for formalization:

- Nondeterministic protocols, privacy preservation, realization of allocation rules, and the reduction of deterministic protocols to them.
- Personalized price equilibria and the first welfare theorem for them.
- Fooling sets of dual valuations, the metric dimension of message spaces, and discretized problems for approximation.
- The set-packing communication lower bound behind the $\frac1N$ result, and the even-split construction for submodular valuations.

## Depends on

- [Deterministic `n`-approximation](../combinatorial-auctions/welfare-le-card-mul-grand-bundle-welfare.md)

## Proof depends on

- [Deterministic `n`-approximation](../combinatorial-auctions/welfare-le-card-mul-grand-bundle-welfare.md)

## Sources

- Noam Nisan and Ilya Segal, "The communication requirements of efficient allocations and supporting prices", *Journal of Economic Theory* 129(1), 2006, 192–224, [https://doi.org/10.1016/j.jet.2004.10.007](https://doi.org/10.1016/j.jet.2004.10.007) (Definitions 1–2 and Proposition 1 in Sections 2–3; Proposition 3 in Section 5; Propositions 5–7 in Section 6; Propositions 8–9 and Corollary 2 in Section 7.1; Proposition 13 in Section 8; read in the published version, [https://web.stanford.edu/~isegal/prices.pdf](https://web.stanford.edu/~isegal/prices.pdf)).
