# The read-only tape at a finite simulation scale

Consider the planar presentation $P_2(M)$ for a machine with input alphabet $\Sigma$. Let $u$ be the sequence encoded on its red scales: either a finite word followed by infinitely many blanks, or a sequence in $\Sigma^{\mathbb N_{>0}}$. Write $w_0$ for the empty word and set $w_n=w_{n-1}u_n w_{n-1}$ for $n\geq1$. Then $w_n$ is a prefix of the Toeplitz encoding of $u$, obtained by filling alternate remaining positions with each successive $u_i$. At simulation scale $n$ the read-only tape is

$$
w_{n-1}\,m_1\,m_2\,w_{n-1}\,u_n,
$$

where $m_1,m_2$ denote the two central occurrences of black-channel markers (not necessarily distinct). The last symbol is read from the right border of the red square.

## Depends on

- [The Toeplitz input channel in the totality construction](robinson-input-channel.md)

## Proof depends on

None.

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, Lemma 5.8 and Figure 7.
