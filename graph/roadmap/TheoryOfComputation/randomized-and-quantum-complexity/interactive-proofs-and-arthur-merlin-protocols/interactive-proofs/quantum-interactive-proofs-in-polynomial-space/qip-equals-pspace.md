# QIP = PSPACE

$\mathrm{QIP} = \mathrm{PSPACE} = \mathrm{IP}$. Consequently quantum interaction gives no additional power beyond classical interaction for single-prover interactive proofs, while three messages suffice for all of $\mathrm{PSPACE}$ with quantum communication.

## Proof sketch

$\mathrm{PSPACE} = \mathrm{IP} \subseteq \mathrm{QIP}$ by Shamir's theorem and the simulation of classical by quantum verifiers, and $\mathrm{QIP} \subseteq \mathrm{PSPACE}$ by the multiplicative weights algorithm. The three-message statement is the Kitaev-Watrous parallelization.

## Depends on

- [QIP for decision problems](../../../quantum-complexity-classes-and-hamiltonians/qip-for-decision-problems.md)
- [The class IP](../../../../complexity-classes/time-and-space-complexity-classes/ip.md)
- [Polynomial space for decision problems](../../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Message-bounded quantum interactive proof classes QIP(m)](message-bounded-quantum-interactive-proof-classes.md)

## Proof depends on

- [IP is contained in QIP](../../../quantum-complexity-classes-and-hamiltonians/ip-subset-qip.md)
- [PSPACE is contained in QIP](../../../quantum-complexity-classes-and-hamiltonians/pspace-subset-qip.md)
- [QIP is contained in PSPACE (Jain-Ji-Upadhyay-Watrous)](qip-is-contained-in-pspace.md)
- [IP = PSPACE (Shamir)](../../ip-eq-pspace.md)
- [Kitaev-Watrous: quantum interactive proofs parallelize to three messages](kitaev-watrous-three-message-parallelization.md)

## Sources

- Rahul Jain, Zhengfeng Ji, Sarvagya Upadhyay, John Watrous, "QIP = PSPACE", Journal of the ACM 58(6) (2011), STOC (2010); arXiv:0907.4737.
