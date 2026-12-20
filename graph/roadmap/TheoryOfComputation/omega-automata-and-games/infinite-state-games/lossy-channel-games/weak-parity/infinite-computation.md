# Infinite lossy computations from some initial channel contents

The input is a finite description of a lossy channel system $L$ and a designated control state $s$. No algorithm decides whether there is a valuation $w$ of its channels by finite words such that an infinite sequence of system steps starts from $(s,w)$. Each step must be an actual transition: stopping in a deadlock does not give such a sequence. The starting control state is given, but the initial words are existentially quantified, not fixed to be empty.

## Depends on

- [Lossy channel systems](../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/lossy-channel-systems.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Mayr’s lower bound for structural termination of lossy channel machines, cited by Bouyer et al. in §2.

## Expansion

Add the source problem and the reduction establishing Mayr’s lower bound as proof prerequisites. The target is structural termination from a prescribed control state for **all** initial channel words, not termination from empty channels.

## Sources

- P. A. Abdulla, A. Bouajjani and J. d’Orso, [“Monotonic and Downward Closed Games”](https://user.it.uu.se/~parosha/publications/papers/jlc08.pdf), *Journal of Logic and Computation* 18 (2008), §8, pp. 165–166, the infinite computation problem used in Theorem 8.1.
- P. Bouyer, N. Markey, J. Ouaknine, Ph. Schnoebelen and J. Worrell, [“On Termination for Faulty Channel Machines”](https://arxiv.org/pdf/0802.2839v1), *STACS* 2008, §2, p. 123, structural termination for lossy channel machines, distinguished from termination with empty initial channels.
