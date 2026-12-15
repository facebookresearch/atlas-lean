# Chagrov's transitive configuration frame

Given a [deterministic two-register Minsky program](../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-register-minsky-programs-and-reachability.md) $P$ and starting configuration $\mathfrak a$, let $\mathfrak F(P,\mathfrak a)=(W,R)$ be the following frame. Its distinct worlds are eight seed worlds $a,b,g,g_1,g_2,d,d_1,d_2$, the chain worlds $a_j^i$ for $i\in\{0,1,2\}$ and $j\in\mathbb N$, and the worlds $e(t,k,l)$ for exactly the triples $\langle t,k,l\rangle$ satisfying $P:\mathfrak a\to\langle t,k,l\rangle$.

The relation $R$ consists of the pairs connected by a nonempty finite path of the following directed edges:

- $(a,a),(g,a),(g,b),(d,b),(g_1,g),(g_2,g_1),(d_1,d),(d_2,d_1)$;
- $(a_0^0,g),(a_0^0,d),(a_0^1,g_1),(a_0^1,d_1),(a_0^2,g_2),(a_0^2,d_2)$;
- $(a_{j+1}^i,a_j^i)$ for $i\in\{0,1,2\}$ and $j\in\mathbb N$;
- $(e(t,k,l),a_t^0),(e(t,k,l),a_k^1),(e(t,k,l),a_l^2)$ for each configuration world $e(t,k,l)\in W$.

The three chains encode the instruction label and the two register values. The seed world $a$, which is distinct from the configuration $\mathfrak a$, is the only reflexive point.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Kripke model](../kripke-semantics/kripke-model.md)

## Proof depends on

None.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); read as the [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf). Locators refer to that manuscript: §2, p. 5, Fig. 1 and its accompanying definition, credited there to A. Chagrov.
