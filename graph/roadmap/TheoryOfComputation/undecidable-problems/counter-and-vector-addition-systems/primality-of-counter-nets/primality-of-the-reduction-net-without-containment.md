# Primality of the reduction net without containment

Let $\mathcal C$ be the two-dimensional reduction net of one-counter nets $\mathcal A$ and $\mathcal B$ over the same finite alphabet. If $L(\mathcal A)\not\subseteq L(\mathcal B)$, then $\mathcal C$ is prime: its language cannot be written as a finite intersection of languages of nets of a common dimension below two.

## Depends on

- [Counter nets](counter-nets.md)
- [The reduction net of two one-counter nets](reduction-net-of-two-one-counter-nets.md)
- [Prime and dimension-minimal counter nets](prime-and-dimension-minimal-counter-nets.md)

## Proof depends on

- [One-counter preimages with a fixed prefix](one-counter-preimages-with-a-fixed-prefix.md)
- [Recovering the block net by stretching letters](recovering-the-block-net-by-stretching-letters.md)
- [The two-counter net $\mathcal P$ is prime](two-counter-net-p-is-prime.md).
- Preimages under a fixed function commute with intersections, including the empty intersection. A zero-counter net can be viewed as a one-counter net by assigning effect zero to every transition.

## Expansion

Check the dimension convention in the source. Fix one witness to failed containment and one stretch factor for all factors of the putative intersection. No algorithm for finding the witness is needed.

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, *Dimension-Minimality and Primality of Counter Nets*, DOI 10.1007/978-3-031-57231-9_11, for the noncontainment direction of the undecidability reduction. The preimage argument is separate.
