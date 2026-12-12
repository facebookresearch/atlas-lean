# Stationary product form for open, closed, and mixed BCMP networks

Consider finitely many stations and customer classes with Markov routing and independent constant-rate Poisson input to each open chain. Service requirements, routing choices and arrivals are independent apart from the stated dependence on station and class. At each visit use one of the four BCMP station models: common exponential FCFS service (possibly load-dependent), equal processor sharing, service without waiting, or preemptive-resume LCFS. At the last three types use finite Coxian requirements, possibly different for each station and class.

Fix the population $K_E$ of each closed routing chain $E$. Let $\Omega_K$ consist of the tuples of local states $x=(x_1,\ldots,x_N)$ with allowed class and phase labels and with $\sum_{(i,r)\in E} n_{ir}(x_i)=K_E$ for every closed $E$, where $n_{ir}(x_i)$ counts all class-$r$ customers at station $i$. Assume the detailed chain is non-explosive and irreducible on this feasible space. Use absolute open traffic rates and one positive choice of relative rates per closed chain in the four local weights $f_i$. If $0<Z_K<\infty$, the stationary law is

$$
\pi(x)=\frac{1}{Z_K}\prod_{i=1}^N f_i(x_i),\qquad Z_K=\sum_{y\in\Omega_K}\prod_{i=1}^N f_i(y_i),\qquad x\in\Omega_K.
$$

In a wholly open network there are no fixed totals and the normalizer splits over stations. In a wholly closed network every chain has a fixed total; in a mixed network only the closed chains do. The product on a constrained space is a product of weights, not an assertion of independence between stations. Rescaling traffic on a closed chain by $c>0$ multiplies every feasible weight by the same $c^{K_E}$.

## Proof sketch

Baskett et al. balance the flow into each service stage against the flow out of that stage. For the proposed weights the independent balance equations reduce to the traffic equations; summing them gives global balance. Section 3.1 works out a two-class example; §3.2 gives the general reduction without printing each station's verification. Their separate factor for constant external input is absorbed here into the open traffic rates: for an open chain of rate $\lambda_E$, using visits per arrival instead would leave one factor $\lambda_E$ for every customer of that chain present.

## Remarks

Boxma §7.7 states the extensions without proof. A different argument applies to [Kelly's open networks with fixed routes](../../../ComputerScience/computer-systems/queueing-networks/kelly-multiclass-product-form-theorem.md): [quasireversibility gives a product of the isolated node laws](../../../ComputerScience/computer-systems/queueing-networks/kelly-network-of-quasireversible-queues.md). That open-network theorem does not assert the constrained closed or mixed law above.

## Depends on

- [Multiclass traffic equations for BCMP routing](bcmp-multiclass-traffic-equations.md)
- [FCFS station state and weight in a BCMP network](bcmp-fcfs-station.md)
- [Processor-sharing station state and weight in a BCMP network](bcmp-processor-sharing-station.md)
- [Infinite-server station state and weight in a BCMP network](bcmp-infinite-server-station.md)
- [Preemptive-resume LCFS station state and weight in a BCMP network](bcmp-preemptive-resume-station.md)

## Proof depends on

- [Invariant laws and positive recurrence for countable continuous-time chains](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md)

## Expansion

Link the stage-by-stage independent balance identities for the four station weights, including preemption at an LCFS station and the exterior flow for an open chain. Their sum is the global balance identity used here.

## Sources

- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §2.1, p. 250 (allowed states and populations), §§3.1–3.2, pp. 251–254 (independent balance, traffic equations and the product-form theorem), §4.2, pp. 255–256 (constant input), and §5, p. 256 (load dependence).
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology, January 5, 2017, §7.7, pp. 60–61 (qualitative multiclass statement).
