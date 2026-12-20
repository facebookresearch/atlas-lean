# Operational capacity of the binary deletion channel

For $d\in[0,1]$, the **operational capacity** of the binary deletion channel is the real number

$$
C(d)=\sup\{R\in\mathbb R : R\ge 0\text{ and }R\text{ is achievable at }d\}.
$$

Here each input bit is independently deleted with probability $d$. Achievability uses
vanishing maximal error over the codewords at all sufficiently large block lengths, and
counts bits of information per transmitted bit. The definition uses a supremum, not a
requirement that a code attain the endpoint.

## Depends on

- [Achievable rates for independent binary deletions](binary-deletion-achievable-rate.md)

## Proof depends on

None. This is a definition.

## Sources

- M. Cheraghchi and J. Ribeiro, [*An Overview of Capacity Results for Synchronization Channels*](https://arxiv.org/pdf/1910.07199v2), §1.1, p. 2 (channel), §1.3, p. 4 (units) and §2, Definition 1, p. 5 (capacity).
