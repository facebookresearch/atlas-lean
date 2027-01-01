# Local moves and penalties of the three-symbol marker walk

Take an open chain of $N\ge3$ sites with orthonormal symbols $M,F,O$ for a marker, a filled arrow and an open arrow. For a word $u$ let $P_u=|u\rangle\langle u|$ and for equal-length words $u,v$ put $D(u,v)=(|u\rangle-|v\rangle)(\langle u|-\langle v|)$.

The walk $W$ is the sum over consecutive triples of

$$
D(FOO,FFO)+D(FOM,FFM).
$$

The invalid-pair penalty $P$ is the sum over consecutive pairs of $2(P_{MM}+P_{OF}+P_{MO})$. The boundary term $B$ adds $-4P_M$ on each site and $2(P_M\otimes I+I\otimes P_M)$ on each bond, with $I$ the local identity. Each term acts as the identity off its indicated sites. Write $H=W+P+B$.

## Depends on

- [Marker signatures and bounded tape segments](marker-signature-sectors.md)
- [On Site](on-site.md)
- [On Bond](on-bond.md)
- [Kronecker product of matrices](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker.md)

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §IV.C, Lemma 2 and Remark 3, (5), p. 8.
