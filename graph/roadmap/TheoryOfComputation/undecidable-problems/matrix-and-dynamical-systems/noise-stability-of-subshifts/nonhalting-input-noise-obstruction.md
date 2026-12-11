# A single nonhalting input obstructs stability

Let $u\in\Sigma^*$ be a finite input on which a Turing machine $M$ never halts. Put $F=P_2(M)$, the planar Toeplitz-input presentation, and take a translation-invariant clean law $\mu_u\in\mathcal M_F$ whose generic configurations encode $u$ followed by blanks on the red scales. Color flips above the initial decoding scales give noisy laws $\mu_u^\epsilon\in\mathcal M_F^{\mathcal B}(\epsilon)$ with

$$
\inf_{0<\epsilon\leq1}d_B(\mu_u^\epsilon,\mathcal M_F)>0.
$$

The comparison is with **all** clean laws, not just those encoding $u$.

## Proof idea

After decoding $u$, the blue–green bit ignites and never freezes. Against a clean tiling encoding the same input, the source uses the discrepancy on the colored squares. Against one encoding another input, one of the first $|u|+1$ red-channel symbols differs.

## Depends on

- [The Toeplitz input channel in the totality construction](robinson-input-channel.md)
- [Invariant measures with Bernoulli noise](bernoulli-noise-model/bernoulli-noisy-measures.md)
- [Besicovitch distance between invariant measures](bernoulli-noise-model/besicovitch-distance-of-measures.md)

## Proof depends on

- [The read-only tape at a finite simulation scale](toeplitz-read-only-tape.md)
- [Color flips at obscured Robinson crosses](color-flips-on-obscured-macrotiles.md)

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, Lemma 5.9 and its proof.
