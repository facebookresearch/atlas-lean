# Open question: exact rates for the binary deletion channel

What is the exact value of $C(d)$ for each $0<d<1$? Here $C(d)$ is the supremum of
rates achievable with vanishing maximal error over a binary channel that independently
deletes each bit with probability $d$. The receiver observes one ordered subsequence, not
the indices of the surviving bits. Unlike an erasure symbol, a missing bit leaves no marker.

## What would settle it

Give a rate formula and prove both that all nonnegative rates below it are achievable and
that no larger rate is achievable. A narrower rigorous interval at a specified $d$ would be
partial progress. A numerical optimization at a single block length needs a justification
relating it to the asymptotic rate; see the [finite-block bounds](binary-deletion-finite-block-bounds.md).

## Status

Cheraghchi and Ribeiro (8 November 2019, §1, p. 1) and Papailiopoulos (16 September 2026,
abstract, p. 1) describe the exact value as unknown. This records their question, not a
certification of its present status.

## Remarks

The source's claims beyond the statement above. Papailiopoulos (arXiv:2609.19412v1,
§§2.1–2.2, pp. 7–9, Theorem 2.1, equation (4)) reports a computer-assisted estimate with
absolute error below $0.0095$ bits per transmitted bit throughout $[0,1]$, under the
arithmetic model specified there. The preprint uses equiprobable messages and an error
probability averaged over them, with a lower limit on code rates. The estimate is the
midpoint of two bounds, not a claim that the midpoint itself is achievable (p. 9, after
Corollary 2.2). The source is an unrefereed preprint.

## Depends on

- [Operational capacity of the binary deletion channel](binary-deletion-operational-capacity.md)

## Proof depends on

No proof is asserted.

## Expansion

Separate a proposed achievable rate from its converse. For a partial bound, specify the
deletion probabilities, error convention, and rigorous passage from any finite calculations
to the operational rate. Keep the exact-value question distinct from approximation results.

## Sources

- M. Cheraghchi and J. Ribeiro, [*An Overview of Capacity Results for Synchronization Channels*](https://arxiv.org/pdf/1910.07199v2), §1, p. 1, Figure 1, p. 2, and §2, Definition 1, p. 5.
- D. Papailiopoulos, [*Binary Deletion Channel Capacity to Within One Hundredth of a Bit*](https://arxiv.org/pdf/2609.19412v1), abstract, p. 1; §1, p. 3; §§2.1–2.2, pp. 7–9, including Theorem 2.1 and Corollary 2.2.
