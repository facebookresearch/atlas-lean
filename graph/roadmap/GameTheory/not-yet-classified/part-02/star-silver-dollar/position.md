# Arm coordinates for a star of strips

With $m$ arms identified at cell zero, a head
specifies the nearest coin's coordinate on every arm and optionally its next coin. Each further
constructor appends two coins to the outside of its specified arm, inner coordinate first.
This groups all but the innermost one or two coins into pairs. Legality is imposed by `Valid`.

## Sources

- Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1), 23 February 2017, §1.2 and §2, Definition 1, pp. 3–4, 6.
