# Models of the two-counter formula follow the machine's computation

Let $M$ be a two-counter machine with instructions $I_1, \ldots, I_n$ and let $\Phi_M$ be its [counting CTL formula](two-counter-machine-cctl-formula.md). The computation of $M$ is the sequence of configurations $(i_0, c_0, d_0), (i_1, c_1, d_1), \ldots$, each made of an instruction index and the values of $C$ and $D$, that starts at $(i_0, c_0, d_0) = (1, 0, 0)$, in which each later configuration comes from the one before it by executing that one's instruction, and that ends at the first configuration whose instruction $I_{i_m}$ is a halt instruction, if there is one.

Let $S$ be a [Kripke structure](counting-ctl.md), $q$ a state of $S$ with $q \models_S \Phi_M$, and $\rho$ a run of $S$ from $q$. For $m \ge 0$ let $\sigma_m = \rho(0) \cdots \rho(m-1)$, the empty prefix when $m = 0$, and for a proposition $P$ let $|\sigma_m|_P$ be the number of positions of $\sigma_m$ labeled by $P$. Then for every $m$ such that the configuration $(i_m, c_m, d_m)$ exists:

- $\rho(m)$ is labeled by $q_{i_m}$;
- $|\sigma_m|_{C^{\oplus}} - |\sigma_m|_{C^{\ominus}} = c_m$ and $|\sigma_m|_{D^{\oplus}} - |\sigma_m|_{D^{\ominus}} = d_m$, the differences taken in the integers;
- $\rho(m)$ is labeled by $\mathit{halt}$ if and only if $I_{i_m}$ is a halt instruction.

## Depends on

- [Counting CTL formula of a two-counter machine](two-counter-machine-cctl-formula.md)
- [Counting CTL](counting-ctl.md)
- [Prefix Count](prefix-count.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page for the base case at the first position and a page for the step from one position to the next, one case for each kind of instruction.

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, *Counting CTL*, Logical Methods in Computer Science 9(1), 2013, paper 3, <https://doi.org/10.2168/LMCS-9(1:3)2013>; numbers from arXiv:1211.4651v4, <https://arxiv.org/abs/1211.4651v4>: Section 5, proof of Theorem 5.1, p. 20, which builds a formula describing a linear Kripke structure following $M$, with the operation propositions marking increments, decrements and successful zero tests, and states that it is satisfiable only if $M$ halts, for its formulas (1) to (5) without the conjunct $q_1$ added here; Section 2.2, Definition 2.3, pp. 4–5, for the counts $|\sigma|_\varphi$. The source supplies the base construction; the modification is derived here.
