# Perfect-information channel games with one-sided losses

Let a finite set of control states be partitioned into $S_A$ and $S_B$. A configuration consists of a control state $s$ and one finite word per channel, over a finite alphabet and a finite set of channels. Both players see the entire configuration. The owner of $s$ chooses a successor; each of the finitely many rules goes to the other player's control set. A rule leaves all channels unchanged, sends one letter to one FIFO channel, or receives one specified letter from the receiving end of one channel. All other channels stay unchanged.

Designate one player as the player allowed to lose messages. On that player's turn, before applying a rule, each channel word may be replaced by any subsequence of itself. The other player's moves apply a rule without any deletions. The resulting games are called *A-LCS* or *B-LCS* according as $A$ or $B$ is the designated player. As in the source's game model, every configuration has a successor. A strategy chooses a legal successor as a function of the current configuration at that player's turns.

## Depends on

- [Lossy channel systems](../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/lossy-channel-systems.md)
- [Arenas, strategies and memory structures](../../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, A. Bouajjani and J. d’Orso, [“Monotonic and Downward Closed Games”](https://user.it.uu.se/~parosha/publications/papers/jlc08.pdf), *Journal of Logic and Computation* 18 (2008), §2 (games and strategies), §5 (B-LCS and deadlocks), and §6 (A-LCS).
