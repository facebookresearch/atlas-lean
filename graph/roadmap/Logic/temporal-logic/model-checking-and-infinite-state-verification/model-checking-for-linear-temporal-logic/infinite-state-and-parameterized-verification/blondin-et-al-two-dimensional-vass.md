# Reachability in two-dimensional vector addition systems with states is PSPACE-complete

Reachability in two-dimensional vector addition systems with states, numbers in binary, is PSPACE-complete. Every reachability relation is a finite union of linear path schemes of length polynomial in the number of states and the largest update and with quadratically many cycles; witnessing runs then have exponential length.

**Theorem (Blondin, Finkel, Göller, Haase and McKenzie, 2015).** A *$2$-VASS* is a finite $\mathbb Z^2$-labelled directed graph $V = (Q, T)$: $Q$ is a finite set of states and $T \subseteq Q \times \mathbb Z^2 \times Q$ a finite set of transitions. Configurations are pairs $q(\mathbf v)$ with $q \in Q$ and $\mathbf v \in \mathbb N^2$; a transition $(p, \mathbf z, q)$ leads from $p(\mathbf u)$ to $q(\mathbf u + \mathbf z)$ provided $\mathbf u + \mathbf z \in \mathbb N^2$, and a *run* is a sequence of such steps. Write $\|\mathbf z\| = \max_i |z_i|$, $\|T\| = \max\{\|\mathbf z\| : (p, \mathbf z, q) \in T\}$ (with $\|T\| = 0$ if $T = \emptyset$), and let the binary size of $V$ be $|V| = |Q| + 2\,|T|\,\lceil \log_2(\|T\| + 1) \rceil$, the bit length of the numeric labels plus $|Q|$; a literal encoding also spends $O(|T| \log_2(|Q| + 1))$ bits on the source and target states of the transitions, which changes none of the polynomial bounds below. A *linear path scheme* from $p$ to $q$ is a regular expression $\rho = \alpha_0 \beta_1^\ast \alpha_1 \cdots \beta_k^\ast \alpha_k$ over $T$ such that $\alpha_0 \beta_1 \alpha_1 \cdots \beta_k \alpha_k$ is a path from $p$ to $q$ and each $\beta_i$ is a cycle; its *length* is $|\rho| = |\alpha_0 \beta_1 \alpha_1 \cdots \beta_k \alpha_k|$, and $\beta_1, \dots, \beta_k$ are its cycles. Then the following hold, for absolute constants $c_1, c_2, c_3$.

(1) *Scheme size and number of cycles.* For every $2$-VASS $V = (Q, T)$ there is a finite set $S$ of linear path schemes such that for all configurations $p(\mathbf u)$, $q(\mathbf v)$, there is a run from $p(\mathbf u)$ to $q(\mathbf v)$ if and only if there is one whose transition sequence belongs to some $\rho \in S$; every $\rho \in S$ has length $|\rho| \le (|Q| + \|T\|)^{c_1}$ and at most $c_2 |Q|^2$ cycles. These bounds do not depend on the endpoint configurations.

(2) *Repetition exponents and witness length.* If $p(\mathbf u)$ reaches $q(\mathbf v)$, then it does so by a run along $\pi = \alpha_0 \beta_1^{e_1} \alpha_1 \cdots \beta_k^{e_k} \alpha_k$ for some $\rho \in S$ with every $e_i \le e$, where

$$
e \le 2^{\,(|V| + \log_2(\|\mathbf u\| + 1) + \log_2(\|\mathbf v\| + 1))^{c_3}},
$$

so the run has length $|\pi| \le |\rho| \cdot (e + 1)$, at most exponential in the binary size of the input. The exponents, unlike the schemes, depend on the endpoint magnitudes.

(3) *Complexity.* The *2-VASS reachability problem*, given $V$ and two configurations $p(\mathbf u)$, $q(\mathbf v)$ with all numbers in binary, whether there is a run from $p(\mathbf u)$ to $q(\mathbf v)$, is $\mathrm{PSPACE}$-complete.

## Expansion

*Scheme size.* Part (1) is the source's flattening theorem. Runs of a $2$-VASS are decomposed according to the behaviour of the two counters, and each piece is captured by a short zigzag-free linear path scheme (all cycle displacements in one quadrant); the analysis builds on the flattening argument of Leroux and Sutre and on bounds for minimal runs of one-counter automata. Since $\|T\|$ appears in part (1) as a number, not through its bit length, the schemes have length polynomial in $|Q| + \|T\|$, which is at most exponential in $|V|$, and there are $O(|Q|^2)$ cycles.

*Exponents.* For a fixed scheme $\rho$ with $k$ cycles and a fixed set of cycles iterated at least once, the exponents $(e_1, \dots, e_k) \in \mathbb N^k$ for which $\alpha_0 \beta_1^{e_1} \cdots \beta_k^{e_k} \alpha_k$ leads from $p(\mathbf u)$ to $q(\mathbf v)$ are the integer solutions of a system of linear inequalities and equations in the $k$ variables $e_i$: the conditions $e_i \ge 1$ for the cycles in the set and $e_i = 0$ for the others, the displacement equation $\mathbf u + \delta(\alpha_0) + \sum_i e_i\, \delta(\beta_i) + \sum_{i \ge 1} \delta(\alpha_i) = \mathbf v$, and, since along the $e_i$ iterations of $\beta_i$ the counter values at a fixed position inside $\beta_i$ change linearly in the iteration index, nonnegativity at every position of every $\alpha_i$ and at every position of the first and the last iteration of every $\beta_i$ in the set (a cycle that is not used imposes no condition). All coefficients and right-hand sides are integers of absolute value at most $\max(1,\ \|\mathbf u\| + \|\mathbf v\| + 2|\rho|\,\|T\|)$, so their bit length is polynomial in the binary input size, while the number of variables is $k \le c_2 |Q|^2$. A system of linear inequalities with integer data that has a nonnegative integer solution has one whose entries are bounded by $2^{\mathrm{poly}(k, \beta)}$, where $\beta$ is the maximal bit length of an entry, independently of the number of inequalities (vertices of the integer hull are bounded through $k \times k$ subdeterminants). Applying this to each of the $2^k$ sets of used cycles yields the bound on $e$ in part (2), as in the source's Corollary 19. (No bound that is linear in the endpoint norms and in $|\rho|\,\|T\|$ holds uniformly for all schemes and all updates: for one state, cycles with effects $(M, M - 1)$ and $(-M - 1, -M)$, the scheme $\beta_1^{\ast} \beta_2^{\ast}$ and endpoints $(0, M)$ and $(0, 0)$, the unique exponents are $e_1 = M(M+1)$ and $e_2 = M^2$, quadratic in $M$, while $\|\mathbf u\| + \|\mathbf v\| + |\rho|\,\|T\| = O(M)$.)

*PSPACE upper bound.* By part (2), a run of length at most $L = (|Q| + \|T\|)^{c_1}(e + 1)$ exists whenever $p(\mathbf u)$ reaches $q(\mathbf v)$. A nondeterministic algorithm guesses such a run transition by transition, storing only the current configuration and a step counter up to $L$; along a run of length at most $L$ every counter value is at most $\|\mathbf u\| + L\|T\|$, so all stored numbers have polynomially many bits. The scheme itself is never stored or guessed. Hence the problem lies in $\mathrm{NPSPACE}$, which equals $\mathrm{PSPACE}$ by Savitch's theorem. *PSPACE-hardness.* The source reduces reachability in bounded one-counter automata with a binary bound $b$: a configuration $q(z)$ with $0 \le z \le b$ is mapped to $q(z, b - z)$, and each transition with update $z$ to one with update $(z, -z)$; nonnegativity of both coordinates enforces $0 \le z \le b$.

Key unstated prerequisites needed before this node is ready for formalization:

- The flattening theorem for $2$-VASS with the stated bounds (part (1)), including the decomposition into zigzag-free linear path schemes and the bounds on minimal runs of one-counter automata it relies on.
- The small-solution bound for integer linear systems in terms of the number of variables and the bit length of the data, independent of the number of inequalities, and the reduction of nonnegativity along iterated cycles to their first and last iterations.
- $\mathrm{PSPACE}$-completeness of reachability in bounded one-counter automata with binary updates and binary bound.

## Depends on

- [Vector addition systems](../../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/vector-addition-systems.md)

## Proof depends on

- [Vector addition systems](../../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/vector-addition-systems.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../../../../TheoryOfComputation/complexity-classes/savitch.md)

## Sources

- M. Blondin, A. Finkel, S. Göller, C. Haase and P. McKenzie, "Reachability in two-dimensional vector addition systems with states is PSPACE-complete", in *Proceedings of the 30th Annual ACM/IEEE Symposium on Logic in Computer Science* (2015), 32–43, [doi:10.1109/LICS.2015.14](https://doi.org/10.1109/LICS.2015.14) (numbered as in the full version, arXiv:1412.4259: Theorem 1 for the schemes, Corollary 19 for the exponent bound, the run length and membership in PSPACE, Lemma 20 for hardness, and Theorem 2 for PSPACE-completeness).
