# Verification through asymmetric broadcast

The proof of Theorem 3.11 compares two network models: symmetric broadcast with one controller (RBC), and asymmetric broadcast without a controller (RBA). Its starting point, credited to Esparza, Finkel and Mayr, is the contrast between regular finite-word verification and $\omega$-regular verification for asymmetric broadcast.

Trace the two constructions of Theorem 3.10 separately. To simulate the controller in the asymmetric model, an election broadcast makes its sender the controller and its receivers ordinary processes; fresh propositions distinguish the roles. To simulate an asymmetric broadcast in the controlled model, the controller first rendezvouses with the proposed sender and then with receivers. A symmetric broadcast completes the simulated step. Only the ordinary states marked for observation count in its simulated word.

An expansion should match the asymmetric verification instances to the cited broadcast-protocol results, then specify which projected words correspond in each direction. Distinguish a worker's observations from the controller's and account for prefixes before role election, intermediate states and runs with only finitely many marked observations. The verification reduction must give the corresponding specification as well as the transformed templates.

## Depends on

- [Rendezvous networks with asymmetric broadcast](asymmetric-broadcast.md)
- [Rendezvous networks with symmetric broadcast](symmetric-broadcast.md)
- [Parameterized model checking of local executions](local-model-checking.md)

## Proof depends on

- [Specifications on the marked positions of an execution](marker-specifications.md)
- [Broadcast protocols and their networks](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/broadcast-networks/broadcast-protocols-and-their-networks.md)
- [Repeated coverability in broadcast networks is undecidable](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/broadcast-networks/repeated-coverability-in-broadcast-networks.md)

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §3.5, especially Theorems 3.10–3.11 and Figure 3, pp. 27:14–18.
- J. Esparza, A. Finkel and R. Mayr, “On the Verification of Broadcast Protocols”, *LICS 1999*, pp. 352–359, [DOI](https://doi.org/10.1109/LICS.1999.782630); broadcast safety and liveness, as cited in §3.5 of Aminof et al.
