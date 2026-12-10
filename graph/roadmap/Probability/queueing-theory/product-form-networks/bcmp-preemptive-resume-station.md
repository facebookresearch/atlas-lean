# Preemptive-resume LCFS station state and weight in a BCMP network

At a type 4 station $i$ the most recent arrival receives the whole server. A new arrival interrupts it; when the newer customer leaves, the interrupted customer resumes its unfinished service rather than starting the visit again. With Coxian service the state is the stack

$$
x_i=((r_1,h_1),\ldots,(r_n,h_n)),
$$

written from the customer in service to the oldest. Each entry records a class and its current phase. Only the top entry's phase advances. Recording the stack matters even when two states have the same counts by class and phase: after a departure the next entry resumes.

With traffic weights $v_{ir}$ and mean phase contributions $b_{irh}$, the local weight of this particular ordered stack is

$$
f_i(x_i)=\prod_{\ell=1}^{n}v_{i r_\ell}b_{i r_\ell h_\ell},\qquad f_i(\varnothing)=1.
$$

The weight does not count permutations: each different sequence is already a state. For the symmetric discipline viewed in isolation, see [Symmetric queues are quasireversible](../../../ComputerScience/computer-systems/queueing-networks/symmetric-queue-insensitivity.md).

## Depends on

- [Multiclass traffic equations for BCMP routing](bcmp-multiclass-traffic-equations.md)
- [Coxian service phases at a BCMP station](bcmp-coxian-service-phases.md)

## Proof depends on

## Sources

- F. Baskett, K. M. Chandy, R. R. Muntz and F. G. Palacios, [“Open, Closed, and Mixed Networks of Queues with Different Classes of Customers”](https://www.di.ens.fr/~busic/mar/projets/p248-baskett), *Journal of the ACM* 22 (1975), 248–260, §2.1, condition 4, p. 250; §2.3, p. 251; §3.1, p. 252 (stage at preemption), and §3.2, type 4 factor, p. 254.
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology, January 5, 2017, §7.7, item 1, p. 60 (LCFS preemptive resume and the general-service count law, stated without proof).
