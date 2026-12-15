# Foster's drift criterion for positive recurrence

Let $(X_n)_{n\geq0}$ be a discrete-time Markov chain on a nonempty countable state space $S$, with transition matrix $P$. Assume $P$ is *irreducible*: for every $i,j\in S$ there is an integer $n\geq0$ with $(P^n)_{ij}>0$. Write $\mathbb E_x$ for expectation when $X_0=x$. The chain is positive recurrent if and only if there are a finite-valued function $V:S\to[0,\infty)$, a finite set $F\subseteq S$, and a finite constant $b\geq0$ such that

$$PV(x)+1\leq V(x)+b\mathbf 1_F(x)\quad\text{for every }x\in S.$$

Under this drift condition, for every fixed state $y$ there is a finite $b_y$ such that

$$\mathbb E_x T_y^+\leq V(x)+b_y\quad\text{for all }x\in S,
\qquad T_y^+=\inf\{n\geq1:X_n=y\}.$$

In particular, the chain has an invariant probability distribution. The drift bound requires no aperiodicity assumption and does not assume $V$ has finite sublevel sets.

## Depends on

- [Markov chain construction](../construction-of-markov-chains/markov-chain-construction.md)
- [Step Mean](step-mean.md)
- [Positive recurrence and invariant laws for countable chains](positive-recurrence-and-invariant-laws-for-countable-chains.md)

## Proof depends on

- [Stopped-cost comparison for Markov-chain drift](stopped-cost-comparison-for-markov-chain-drift.md)
- [Strong Markov property for a.s.-finite stopping times](../markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)
- [Monotone convergence for nonnegative integrals](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md), to extend the conditional excursion estimates from bounded truncations.

## Proof idea

The comparison estimate gives $\mathbb E_x\tau_F^+\leq V(x)+b\mathbf 1_F(x)$, where $\tau_F^+$ is the first positive visit to $F$. In particular, $F$ cannot be empty. At visits to $F$, the strong Markov property gives a chain on $F$ and bounds the conditional expected duration of its next excursion by the finite constant $\max_{z\in F}(V(z)+b)$. The chain of visits is irreducible: a finite positive-probability path between two states of $F$ induces a path of successive visits to $F$. In a finite irreducible chain the number of visits required for a return to a fixed state has finite expectation, by a geometric bound obtained from finitely many finite positive-probability paths. Sum the conditional bounds on excursion lengths up to that return. Some state therefore has finite mean return time in the original chain, so every state does and an invariant probability distribution exists.

With positive recurrence, a target $y$ has finite mean first positive hitting time from each state. Indeed, when starting at $z\ne y$, repeat return cycles at $z$: their mean length is finite, and a positive-probability path from $z$ to $y$ without an intermediate visit to $z$ gives a fixed positive chance to hit $y$ per cycle. Summing the conditional mean cycle lengths bounds the expected time to hit $y$. To get the uniform bound with $V$, first wait until $\tau_F^+$, then until the first positive hit of $y$ measured from that visit. This time is no smaller than the original $T_y^+$, and its mean is at most $V(x)+b+\max_{z\in F}\mathbb E_z T_y^+$.

For the converse, fix a state $y$ and define $V(x)=\mathbb E_x\inf\{n\geq0:X_n=y\}$, allowing a hit at time zero. The same return-cycle argument ensures $V$ is finite everywhere, and $V(y)=0$. The first step gives $PV(x)+1=V(x)$ for $x\ne y$ and $PV(y)+1=\mathbb E_y T_y^+$ at $y$. Take $F=\{y\}$ and $b=\mathbb E_y T_y^+$.

## Example

For a nonnegative integer-valued queue-length recursion $L_{k+1}=L_k-\mathbf 1_{\{L_k>0\}}+A_{k+1}$ with i.i.d. nonnegative integer arrival counts independent of the past and mean $\rho<1$, the function $V(n)=n/(1-\rho)$ has drift $-1$ at $n>0$ and $\rho/(1-\rho)$ at zero. Thus the drift condition holds with $F=\{0\}$ and $b=1/(1-\rho)$. Applying the irreducible-chain conclusion also requires the irreducibility hypothesis.

## Sources

- S. P. Meyn, *Representations and Foster–Lyapunov criteria for stability*, ECE 555, Fall 2008, [§3.1, (V2) and Theorem 3.1, pp. 12–13](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Courses/ECE555-2011/555media/Sept10-Representations.pdf#page=12), and §3.2, Theorem 3.2 for the comparison step. The countable-state proof above uses return cycles; for the general stability results see S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer, 1993, Chapter 11.
- *Markov Chains*, University of Cambridge course notes, [§§2.4–2.6](http://www.statslab.cam.ac.uk/~rrw1/markov/Mdraft1.pdf), for the irreducibility convention.
- F. G. Foster, “On the stochastic matrices associated with certain queuing processes,” *Annals of Mathematical Statistics* 24(3), 355–360 (1953), [DOI:10.1214/aoms/1177728976](https://doi.org/10.1214/aoms/1177728976), original attribution.
