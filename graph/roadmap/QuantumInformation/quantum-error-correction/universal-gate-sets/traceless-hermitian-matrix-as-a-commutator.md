# A traceless Hermitian matrix is a commutator of small Hermitian matrices

Let $d \ge 2$ and let $H$ be a traceless Hermitian $d \times d$ matrix. Then there are traceless Hermitian $d \times d$ matrices
$F$ and $G$ with

$$[F, G] = i H \qquad\text{and}\qquad \| F \|, \| G \| \le d^{1/4} \Big( \frac{d - 1}{2} \Big)^{1/2} \sqrt{\| H \|} .$$

## Remarks

The source's claims beyond the statement above. C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm*, arXiv:quant-ph/0505030, §5.2, proof of Lemma 2, p. 12, eqs. (26)–(28) and the two paragraphs after (28) (not read; unverified): conjugating by the Fourier matrix a unitary that diagonalizes $H$ gives a basis in which every diagonal entry of $H$ is $\operatorname{tr}(H)/d = 0$; in that basis, the diagonal matrix $G$ with entries $-(d-1)/2, -(d-1)/2 + 1, \dots, (d-1)/2$ and the matrix $F$ with $F_{jk} = i H_{jk} / (G_{kk} - G_{jj})$ for $j \ne k$ and $F_{jj} = 0$ are Hermitian, satisfy $[F, G] = iH$ and $|F_{jk}| \le |H_{jk}|$ for all $j, k$, and $\| G \| = (d - 1)/2$.

## Sources

- C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm*, Quantum Inf. Comput. 6 (2006), 81–95, arXiv:quant-ph/0505030, Section 5.2, Lemma 2 and its proof, equations (24)–(31).
