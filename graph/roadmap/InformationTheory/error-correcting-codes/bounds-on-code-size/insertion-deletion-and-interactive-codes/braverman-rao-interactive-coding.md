# Braverman–Rao interactive coding tolerating 1/4 adversarial errors

Interactive protocols can be simulated with constant overhead against an adversary corrupting up to a quarter minus epsilon of the symbols over a constant-size alphabet, which is optimal for protocols with a fixed speaking order.

**Theorem (Braverman–Rao, 2014).** For every $\epsilon > 0$ there is a constant-size alphabet $\Sigma_\epsilon$ such that every two-party protocol $\pi$ with $T$ rounds of communication over a noiseless channel can be simulated by a protocol $\Pi$ with $O_\epsilon(T)$ rounds over $\Sigma_\epsilon$ with a fixed order of speaking, so that both parties learn the transcript of $\pi$ whenever an adversary corrupts at most a $(\tfrac14 - \epsilon)$ fraction of all transmitted symbols. Over a binary alphabet the same holds for a $(\tfrac18 - \epsilon)$ fraction. Conversely, for protocols with a fixed speaking order, no simulation tolerates a $\tfrac14$ fraction of adversarial symbol corruptions.

## Expansion

Each party maintains a set of edges of the protocol tree it believes are correct and sends a tree-code encoding of these edges; on receiving, it decodes by minimum distance and extends the path consistent with both parties' edge sets. A careful potential argument based on the tree-code distance shows that as long as fewer than a quarter of the symbols are corrupted, the correct path grows at a constant rate. The impossibility for $\tfrac14$ is an adversary that makes one party's half of the conversation consistent with two different inputs.

Key unstated prerequisites needed before this node is ready for formalization:

- Tree codes with relative distance close to $1$ over constant alphabets.
- Protocol trees and simulation with a fixed speaking order.

## Depends on

- [Deterministic two-party protocol](../../../../TheoryOfComputation/communication-complexity/deterministic-communication-protocols/protocol.md)

## Proof depends on

- [Deterministic two-party protocol](../../../../TheoryOfComputation/communication-complexity/deterministic-communication-protocols/protocol.md)
- [Schulman interactive coding theorem](schulman-interactive-coding-theorem.md)

## Sources

- M. Braverman and A. Rao, "Toward coding for maximum errors in interactive communication", *IEEE Transactions on Information Theory* 60(11) (2014), 7248–7255, [doi:10.1109/TIT.2014.2353994](https://doi.org/10.1109/TIT.2014.2353994) (main theorems).
