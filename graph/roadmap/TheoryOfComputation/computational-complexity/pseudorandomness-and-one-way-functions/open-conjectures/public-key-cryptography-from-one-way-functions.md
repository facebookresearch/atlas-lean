# Public-key encryption and key agreement from one-way functions

One-way functions are necessary for public-key encryption, but no construction of public-key encryption, or even of two-party key agreement, from an arbitrary one-way function is known. The open question asks whether the existence of one-way functions implies the existence of public-key encryption or of key agreement.

Use the notions of the linked pages: *one-way functions exist* and *public-key encryption exists*, both with security against families of polynomial-size circuits. A *key-agreement protocol* is a pair of probabilistic polynomial-time interactive algorithms $(A, B)$ that on input $1^n$ exchange messages and output bits $k_A$ and $k_B$ such that $\Pr[k_A = k_B] \ge 1 - \nu(n)$ for a negligible $\nu$, and such that for every family of polynomial-size circuits $E_n$ the probability that $E_n$, given the transcript, outputs $k_A$ is at most $1/2 + \nu'(n)$ for a negligible $\nu'$.

**Questions.** (1) If one-way functions exist, does public-key encryption exist? (2) If one-way functions exist, does a key-agreement protocol exist?

A positive answer to (1) gives a positive answer to (2): Bob encrypts a random bit under Alice's public key, and the bit is the shared key. Both questions ask for any proof, black-box or not.

## Depends on

- [One-way functions exist](../impagliazzo-s-five-worlds/owfexists.md)
- [Public-key encryption exists](../impagliazzo-s-five-worlds/pkexists.md)

## Proof depends on

None.

## What would settle it

A construction of key agreement (or public-key encryption) from an arbitrary one-way function, with a security reduction, answers (2) (or (1)) positively; by the barrier below it cannot treat the one-way function as a black box. A proof that one-way functions exist while key agreement does not, which would in particular separate $\mathsf{P}$ from $\mathsf{NP}$, answers it negatively; a weaker form of evidence would be a nonrelativizing obstacle.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Impagliazzo and Rudich proved that no relativizing (black-box) construction of key agreement from one-way permutations exists. Barak and Mahmoody-Ghidary showed that Merkle's puzzles are optimal: every key-agreement protocol in the random oracle model is broken by an eavesdropper making $O(n^2)$ oracle queries, where the honest parties make $n$. Impagliazzo's survey names the corresponding worlds Minicrypt and Cryptomania.

## Sources

- R. Impagliazzo and S. Rudich, "Limits on the provable consequences of one-way permutations", Proceedings of the 21st ACM Symposium on Theory of Computing (1989).
- R. Impagliazzo, "A personal view of average-case complexity", Proceedings of the 10th IEEE Structure in Complexity Theory Conference (1995).
- B. Barak and M. Mahmoody-Ghidary, "Merkle puzzles are optimal: an $O(n^2)$-query attack on any key exchange from a random oracle", CRYPTO 2009; [arXiv:0801.3669v1](https://arxiv.org/abs/0801.3669v1).
